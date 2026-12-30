/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section12Holo
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Volterra equations along rays in the complex plane

Groundwork for DLMF 2.7.14–2.7.16 (Olver 1997b, Ch. 7, §2). For a unit direction `e`, a constant
`κ ≠ 0` with `ℜ(κe) ≤ 0`, and a *ray region* `R` (open, swept forward by the rays `z + τe`,
`τ ≥ 0`, on which `|z + τe|² ≥ |z|² + τ²`), we solve

`δ″ + κ δ′ = −ρ − P δ′ − Q δ`,  `|P(z)|, |Q(z)| ≤ β/|z|`,  `|ρ(z)| ≤ M |z|^{−q−1}`,

by the Volterra integral equation

`δ(z) = −e ∫₀^∞ K(τ) G(z + τe) dτ`,  `K(τ) = (1 − e^{κτe})/κ`,  `G = −ρ − Pδ′ − Qδ`,

whose kernel depends on `τ` only (`rayV`, `rayV1`). Holomorphy comes from Cauchy's estimate
(`hasDerivAt_integral_of_holo`), the derivative formulas from integration by parts along the ray
(`hasDerivAt_rayV`, `hasDerivAt_rayV1`), and convergence of the Picard iterates from the smallness
of `c_q = ∫₀^∞ (1 + s²)^{−q/2} ds` for large `q` (`tendsto_rayC`), as in Olver's (2.13)–(2.14).
The solution satisfies `|δ(z)|, |δ′(z)| ≤ C |z|^{−q}` (`ray_volterra`).

A second ingredient is uniqueness (`eqOn_of_ray`): two solutions of
`v″ + (κ + P) v′ + Q v = 0` that tend to `1` with bounded Wronskian on a ray along which
`e^{−κτe}` grows have zero Wronskian there.
-/

open Complex Filter Topology Set MeasureTheory Metric

namespace Azurite.DLMF

/-! ### Ray regions -/

/-- A *ray region* for the direction `e`: open, swept forward by the rays `z + τe` (`τ ≥ 0`),
not containing `0`, and *receding*: `ℜ(z̄e) ≥ 0`, so that `|z + τe|² ≥ |z|² + τ²`. -/
structure RayRegion (R : Set ℂ) (e : ℂ) : Prop where
  isOpen : IsOpen R
  add_mem : ∀ z ∈ R, ∀ τ : ℝ, 0 ≤ τ → z + τ * e ∈ R
  recede : ∀ z ∈ R, 0 ≤ (starRingEnd ℂ z * e).re
  ne_zero : ∀ z ∈ R, z ≠ 0

theorem norm_add_ofReal_mul_sq (z e : ℂ) (τ : ℝ) (he : ‖e‖ = 1) :
    ‖z + τ * e‖ ^ 2 = ‖z‖ ^ 2 + 2 * τ * (starRingEnd ℂ z * e).re + τ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_add, normSq_mul, normSq_ofReal,
    ← Complex.sq_norm e, he]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

namespace RayRegion

variable {R : Set ℂ} {e : ℂ} (hR : RayRegion R e) (he : ‖e‖ = 1)
include hR he

theorem sq_le {z : ℂ} (hz : z ∈ R) {τ : ℝ} (hτ : 0 ≤ τ) : ‖z‖ ^ 2 + τ ^ 2 ≤ ‖z + τ * e‖ ^ 2 := by
  rw [norm_add_ofReal_mul_sq z e τ he]
  nlinarith [hR.recede z hz]

theorem norm_le {z : ℂ} (hz : z ∈ R) {τ : ℝ} (hτ : 0 ≤ τ) : ‖z‖ ≤ ‖z + τ * e‖ := by
  have := hR.sq_le he hz hτ
  nlinarith [norm_nonneg z, norm_nonneg (z + τ * e), sq_nonneg τ]

theorem le_norm {z : ℂ} (hz : z ∈ R) {τ : ℝ} (hτ : 0 ≤ τ) : τ ≤ ‖z + τ * e‖ := by
  have := hR.sq_le he hz hτ
  nlinarith [norm_nonneg z, norm_nonneg (z + τ * e), sq_nonneg τ]

/-- `|z + τe|^{−q} ≤ (|z|² + τ²)^{−q/2}` on a ray region. -/
theorem rpow_le {z : ℂ} (hz : z ∈ R) {τ : ℝ} (hτ : 0 ≤ τ) {q : ℝ} (hq : 0 ≤ q) :
    ‖z + τ * e‖ ^ (-q) ≤ (‖z‖ ^ 2 + τ ^ 2) ^ (-(q / 2)) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (hR.ne_zero z hz)
  have hpos : 0 < ‖z‖ ^ 2 + τ ^ 2 := by positivity
  have h1 : ‖z + τ * e‖ ^ (-q) = (‖z + τ * e‖ ^ 2) ^ (-(q / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h1]
  exact Real.rpow_le_rpow_of_nonpos hpos (hR.sq_le he hz hτ) (by linarith)

end RayRegion

/-! ### The constant `c_q = ∫₀^∞ (1 + s²)^{−q/2} ds` -/

/-- `c_q = ∫₀^∞ (1 + s²)^{−q/2} ds`. -/
noncomputable def rayC (q : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), (1 + s ^ 2) ^ (-(q / 2))

theorem contRpow (q : ℝ) : Continuous fun s : ℝ => (1 + s ^ 2) ^ (-(q / 2)) :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun s => Or.inl (ne_of_gt (by simp only [Pi.add_apply]; positivity))

theorem one_add_sq_rpow_le_inv {q : ℝ} (hq : 2 ≤ q) (s : ℝ) :
    (1 + s ^ 2) ^ (-(q / 2)) ≤ (1 + s ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem rayIntegrable_one_add_sq_rpow {q : ℝ} (hq : 2 ≤ q) :
    Integrable (fun s : ℝ => (1 + s ^ 2) ^ (-(q / 2))) := by
  refine integrable_inv_one_add_sq.mono' (contRpow q).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_add_sq_rpow_le_inv hq s

theorem rayC_nonneg (q : ℝ) : 0 ≤ rayC q :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity

/-- `c_n → 0` (dominated convergence): the source of Olver's condition (2.14). -/
theorem tendsto_rayC : Tendsto (fun n : ℕ => rayC n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => rayC (n + 2)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun (n : ℕ) (s : ℝ) => (1 + s ^ 2) ^ (-(((n : ℝ) + 2) / 2)))
      (f := fun _ => (0 : ℝ)) (fun s => (1 + s ^ 2)⁻¹)
      (fun n => (contRpow ((n : ℝ) + 2)).aestronglyMeasurable)
      integrable_inv_one_add_sq.integrableOn
      (fun n => Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact one_add_sq_rpow_le_inv (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) s) ?_
    · simpa [rayC] using this
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s (hs : 0 < s) => ?_
      have h1 : 1 < 1 + s ^ 2 := by nlinarith
      have h2 : Tendsto (fun n : ℕ => -(((n : ℝ) + 2) / 2)) atTop atBot := by
        refine tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const two_pos ?_)
        exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atBot_of_base_gt_one _ h1).comp h2
  have := hlim.comp (tendsto_sub_atTop_nat 2)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply]
  congr 1
  push_cast [Nat.cast_sub hn]
  ring

/-- `∫₀^∞ (r² + τ²)^{−q/2} dτ = r^{1−q} c_q` and the integrand is integrable. -/
theorem rayIntegral_sq_add_sq_rpow {r : ℝ} (hr : 0 < r) {q : ℝ} (hq : 2 ≤ q) :
    IntegrableOn (fun τ : ℝ => (r ^ 2 + τ ^ 2) ^ (-(q / 2))) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), (r ^ 2 + τ ^ 2) ^ (-(q / 2)) = r ^ (1 - q) * rayC q := by
  have hfun : (fun τ : ℝ => (r ^ 2 + τ ^ 2) ^ (-(q / 2))) =
      fun τ => r ^ (-q) * (1 + (r⁻¹ * τ) ^ 2) ^ (-(q / 2)) := by
    funext τ
    have h1 : r ^ 2 + τ ^ 2 = r ^ 2 * (1 + (r⁻¹ * τ) ^ 2) := by field_simp
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le]
    congr 2
    push_cast
    ring
  rw [hfun]
  refine ⟨((rayIntegrable_one_add_sq_rpow hq).comp_mul_left' (inv_ne_zero hr.ne')).integrableOn
    |>.const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun s => (1 + s ^ 2) ^ (-(q / 2))) 0
    (inv_pos.mpr hr), mul_zero, smul_eq_mul, inv_inv, rayC, ← mul_assoc]
  congr 1
  rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hr.le]
  ring

/-! ### Integrals along rays -/

namespace RayRegion

variable {R : Set ℂ} {e : ℂ} (hR : RayRegion R e) (he : ‖e‖ = 1)
include hR he

omit he in
theorem continuousOn_comp {z : ℂ} (hz : z ∈ R) {φ : ℂ → ℂ} (hφ : ContinuousOn φ R) :
    ContinuousOn (fun τ : ℝ => φ (z + τ * e)) (Ici 0) :=
  hφ.comp (by fun_prop) fun τ hτ => hR.add_mem z hz τ hτ

/-- Integrability and an `L¹` bound for `k(τ) φ(z + τe)` when `|k| ≤ K` and
`|φ(z + τe)| ≤ A |z + τe|^{−q}` (`q ≥ 2`). -/
theorem integrableOn_kernel {z : ℂ} (hz : z ∈ R) {φ : ℂ → ℂ} (hφ : ContinuousOn φ R)
    {A q : ℝ} (hq : 2 ≤ q) (hb : ∀ τ : ℝ, 0 ≤ τ → ‖φ (z + τ * e)‖ ≤ A * ‖z + τ * e‖ ^ (-q))
    {k : ℝ → ℂ} (hk : Continuous k) {K : ℝ} (hkb : ∀ τ : ℝ, 0 ≤ τ → ‖k τ‖ ≤ K) :
    IntegrableOn (fun τ : ℝ => k τ * φ (z + τ * e)) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), ‖k τ * φ (z + τ * e)‖ ≤ K * A * (‖z‖ ^ (1 - q) * rayC q) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (hR.ne_zero z hz)
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hb 0 le_rfl)
    have hp : 0 < ‖z + ((0 : ℝ) : ℂ) * e‖ ^ (-q) := by
      simp only [ofReal_zero, zero_mul, add_zero]; positivity
    exact nonneg_of_mul_nonneg_left h hp
  have hK : 0 ≤ K := (norm_nonneg _).trans (hkb 0 le_rfl)
  obtain ⟨hi, hI⟩ := rayIntegral_sq_add_sq_rpow hz0 hq
  have hbd : ∀ τ ∈ Ioi (0 : ℝ), ‖k τ * φ (z + τ * e)‖ ≤
      K * A * (‖z‖ ^ 2 + τ ^ 2) ^ (-(q / 2)) := fun τ hτ => by
    have hτ : (0 : ℝ) ≤ τ := le_of_lt hτ
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hkb τ hτ) ?_ (norm_nonneg _) hK
    exact (hb τ hτ).trans (mul_le_mul_of_nonneg_left (hR.rpow_le he hz hτ (by linarith)) hA)
  have hint : IntegrableOn (fun τ : ℝ => k τ * φ (z + τ * e)) (Ioi 0) := by
    refine Integrable.mono' (hi.const_mul (K * A)) ?_ ?_
    · exact ((hk.continuousOn.mul (hR.continuousOn_comp hz hφ)).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall hbd
  refine ⟨hint, ?_⟩
  calc ∫ τ in Ioi (0 : ℝ), ‖k τ * φ (z + τ * e)‖
      ≤ ∫ τ in Ioi (0 : ℝ), K * A * (‖z‖ ^ 2 + τ ^ 2) ^ (-(q / 2)) :=
        setIntegral_mono_on hint.norm (hi.const_mul _) measurableSet_Ioi hbd
    _ = K * A * (‖z‖ ^ (1 - q) * rayC q) := by rw [integral_const_mul, hI]

/-- Cauchy's estimate along a ray: `|G′(z + τe)| ≤ (2^q B / r) |z + τe|^{−q}`. -/
theorem norm_deriv_le {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G R) {B q : ℝ} (hq : 0 ≤ q)
    (hGb : ∀ t ∈ R, ‖G t‖ ≤ B * ‖t‖ ^ (-q)) {z : ℂ} (hz : z ∈ R) {r : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ R) (hrz : 2 * r ≤ ‖z‖) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖deriv G (z + τ * e)‖ ≤ 2 ^ q * B / r * ‖z + τ * e‖ ^ (-q) := by
  set t := z + τ * e with ht
  have hzt : ‖z‖ ≤ ‖t‖ := hR.norm_le he hz hτ
  have hsub : closedBall t r ⊆ R := by
    intro s hs
    have : s - τ * e ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm] at hs ⊢
      rwa [show s - τ * e - z = s - t by rw [ht]; ring]
    simpa using hR.add_mem _ (hball this) τ hτ
  have hdc : DiffContOnCl ℂ G (ball t r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball t hr.ne']
    exact hG.mono hsub
  have hB : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hGb z hz)
    have hp : 0 < ‖z‖ ^ (-q) := by
      have := norm_pos_iff.mpr (hR.ne_zero z hz); positivity
    exact nonneg_of_mul_nonneg_left h hp
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
    (C := 2 ^ q * B * ‖t‖ ^ (-q)) fun s hs => by
      have hst : ‖t‖ / 2 ≤ ‖s‖ := by
        have h1 := norm_sub_norm_le t s
        rw [mem_sphere, dist_eq_norm] at hs
        rw [norm_sub_rev] at h1
        linarith
      have ht0 : 0 < ‖t‖ / 2 := by linarith
      calc ‖G s‖ ≤ B * ‖s‖ ^ (-q) := hGb s (hsub (sphere_subset_closedBall hs))
        _ ≤ B * (‖t‖ / 2) ^ (-q) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0 hst (by linarith)) hB
        _ = 2 ^ q * B * ‖t‖ ^ (-q) := by
          rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
  calc ‖deriv G t‖ ≤ 2 ^ q * B * ‖t‖ ^ (-q) / r := key
    _ = 2 ^ q * B / r * ‖t‖ ^ (-q) := by ring

/-- **Holomorphy of ray integrals**: `z ↦ ∫₀^∞ k(τ) G(z + τe) dτ` has derivative
`∫₀^∞ k(τ) G′(z + τe) dτ`. -/
theorem hasDerivAt_integral {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G R) {B q : ℝ} (hq : 2 ≤ q)
    (hGb : ∀ t ∈ R, ‖G t‖ ≤ B * ‖t‖ ^ (-q)) {k : ℝ → ℂ} (hk : Continuous k) {K : ℝ}
    (hkb : ∀ τ : ℝ, 0 ≤ τ → ‖k τ‖ ≤ K) {z : ℂ} (hz : z ∈ R) :
    HasDerivAt (fun z => ∫ τ in Ioi (0 : ℝ), k τ * G (z + τ * e))
      (∫ τ in Ioi (0 : ℝ), k τ * deriv G (z + τ * e)) z := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (hR.ne_zero z hz)
  obtain ⟨ε, hε, hεR⟩ := Metric.isOpen_iff.mp hR.isOpen z hz
  set r := min (ε / 3) (‖z‖ / 4) with hr_def
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ ε / 3 := min_le_left _ _
  have hr2 : r ≤ ‖z‖ / 4 := min_le_right _ _
  have hcb : closedBall z (2 * r) ⊆ R := fun w hw =>
    hεR (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith)))
  have hK : 0 ≤ K := (norm_nonneg _).trans (hkb 0 le_rfl)
  have hB : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hGb z hz)
    have hp : 0 < ‖z‖ ^ (-q) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  have hGc : ContinuousOn G R := hG.continuousOn
  have hG'c : ContinuousOn (deriv G) R := (hG.deriv hR.isOpen).continuousOn
  have hz2 : 0 < ‖z‖ / 2 := by linarith
  obtain ⟨hi, -⟩ := rayIntegral_sq_add_sq_rpow hz2 hq
  refine hasDerivAt_integral_of_holo (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w τ => k τ * G (w + τ * e)) (F' := fun w τ => k τ * deriv G (w + τ * e))
    (g := fun τ => K * B * ((‖z‖ / 2) ^ 2 + τ ^ 2) ^ (-(q / 2))) hr (hi.const_mul _)
    (fun w hw => ?_) ?_ ?_ ?_
  · exact ((hk.continuousOn.mul (hR.continuousOn_comp (hcb (ball_subset_closedBall
      (ball_subset_ball (by linarith) hw))) hGc)).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  · exact ((hk.continuousOn.mul (hR.continuousOn_comp hz hG'c)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun τ (hτ : 0 < τ) w hw => ?_
    have hwR := hR.add_mem w (hcb hw) τ hτ.le
    exact ((hG.differentiableAt (hR.isOpen.mem_nhds hwR)).hasDerivAt.comp_add_const w
      (τ * e)).const_mul (k τ)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun τ (hτ : 0 < τ) w hw => ?_
    have hwz : ‖z‖ / 2 ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le z w
      have h2 : ‖z - w‖ ≤ 2 * r := by rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hw
      linarith
    have hwR := hcb hw
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hkb τ hτ.le) ?_ (norm_nonneg _) hK
    refine (hGb _ (hR.add_mem w hwR τ hτ.le)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    refine (hR.rpow_le he hwR hτ.le (by linarith)).trans ?_
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    gcongr

end RayRegion

/-! ### The kernels and the Volterra operators -/

/-- `K(τ) = (1 − e^{κτe})/κ`, the kernel of `δ″ + κδ′ = G` along the ray `z + τe`. -/
noncomputable def rayKer (κ e : ℂ) (τ : ℝ) : ℂ := (1 - cexp (τ * (κ * e))) / κ

/-- `K₁(τ) = e^{κτe}` (the `z`-derivative of the kernel). -/
noncomputable def rayKer1 (κ e : ℂ) (τ : ℝ) : ℂ := cexp (τ * (κ * e))

/-- `δ = V[G]`: `V[G](z) = −e ∫₀^∞ K(τ) G(z + τe) dτ`. -/
noncomputable def rayV (κ e : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  -e * ∫ τ in Ioi (0 : ℝ), rayKer κ e τ * G (z + τ * e)

/-- `δ′ = V₁[G]`: `V₁[G](z) = −e ∫₀^∞ e^{κτe} G(z + τe) dτ`. -/
noncomputable def rayV1 (κ e : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  -e * ∫ τ in Ioi (0 : ℝ), rayKer1 κ e τ * G (z + τ * e)

section Kernel

variable {κ e : ℂ}

theorem hasDerivAt_rayK1 (τ : ℝ) : HasDerivAt (rayKer1 κ e) (κ * e * rayKer1 κ e τ) τ := by
  have h : HasDerivAt (fun x : ℝ => cexp (x * (κ * e))) (cexp (τ * (κ * e)) * (κ * e)) τ := by
    simpa using ((hasDerivAt_id' τ).ofReal_comp.mul_const (κ * e)).cexp
  exact h.congr_deriv (mul_comm _ _)

theorem hasDerivAt_rayKer (hκ : κ ≠ 0) (τ : ℝ) : HasDerivAt (rayKer κ e) (-e * rayKer1 κ e τ) τ := by
  have := ((hasDerivAt_rayK1 (κ := κ) (e := e) τ).const_sub 1).div_const κ
  refine this.congr_deriv ?_
  field_simp

theorem continuous_rayK1 : Continuous (rayKer1 κ e) := by unfold rayKer1; fun_prop

theorem continuous_rayK : Continuous (rayKer κ e) := by unfold rayKer; fun_prop

theorem norm_rayK1_le (hκe : (κ * e).re ≤ 0) {τ : ℝ} (hτ : 0 ≤ τ) : ‖rayKer1 κ e τ‖ ≤ 1 := by
  rw [rayKer1, Complex.norm_exp, Real.exp_le_one_iff, Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hτ hκe

theorem norm_rayK_le (hκe : (κ * e).re ≤ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖rayKer κ e τ‖ ≤ 2 / ‖κ‖ := by
  rw [rayKer, norm_div]
  gcongr
  calc ‖1 - cexp (τ * (κ * e))‖ ≤ ‖(1 : ℂ)‖ + ‖rayKer1 κ e τ‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith [norm_rayK1_le hκe hτ]

theorem rayK_zero : rayKer κ e 0 = 0 := by simp [rayKer]

theorem rayK1_zero : rayKer1 κ e 0 = 1 := by simp [rayKer1]

end Kernel

namespace RayRegion

variable {R : Set ℂ} {e : ℂ} (hR : RayRegion R e) (he : ‖e‖ = 1)
include hR he

/-- Integration by parts along the ray:
`∫₀^∞ u G′(z + τe) dτ = −(u(0) G(z) + ∫₀^∞ u′ G(z + τe) dτ)/e`. -/
theorem integral_mul_deriv {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G R) {B q : ℝ} (hq : 2 ≤ q)
    (hGb : ∀ t ∈ R, ‖G t‖ ≤ B * ‖t‖ ^ (-q)) {u u' : ℝ → ℂ} (hu : ∀ τ, HasDerivAt u (u' τ) τ)
    (hu' : Continuous u') {K : ℝ} (hub : ∀ τ : ℝ, 0 ≤ τ → ‖u τ‖ ≤ K)
    (hu'b : ∀ τ : ℝ, 0 ≤ τ → ‖u' τ‖ ≤ K) {z : ℂ} (hz : z ∈ R) :
    ∫ τ in Ioi (0 : ℝ), u τ * deriv G (z + τ * e) =
      -(u 0 * G z + ∫ τ in Ioi (0 : ℝ), u' τ * G (z + τ * e)) / e := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (hR.ne_zero z hz)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hub 0 le_rfl)
  have hB : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hGb z hz)
    have hp : 0 < ‖z‖ ^ (-q) := by positivity
    exact nonneg_of_mul_nonneg_left h hp
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun τ => (hu τ).continuousAt
  obtain ⟨ε, hε, hεR⟩ := Metric.isOpen_iff.mp hR.isOpen z hz
  set r := min (ε / 2) (‖z‖ / 2) with hr_def
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hcb : closedBall z r ⊆ R := fun w hw =>
    hεR (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw) (by
      have := min_le_left (ε / 2) (‖z‖ / 2); linarith)))
  have hrz : 2 * r ≤ ‖z‖ := by have := min_le_right (ε / 2) (‖z‖ / 2); linarith
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => z + τ * e) e τ := fun τ => by
    simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const e).const_add z
  have hv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (fun τ : ℝ => G (z + τ * e))
      (deriv G (z + τ * e) * e) τ := fun τ hτ => by
    have hm := hR.add_mem z hz τ (le_of_lt hτ)
    exact ((hG.differentiableAt (hR.isOpen.mem_nhds hm)).hasDerivAt).comp τ (hline τ)
  have hG'c : ContinuousOn (fun t => deriv G t * e) R :=
    (hG.deriv hR.isOpen).continuousOn.mul continuousOn_const
  have hdb : ∀ τ : ℝ, 0 ≤ τ → ‖deriv G (z + τ * e) * e‖ ≤ 2 ^ q * B / r * ‖z + τ * e‖ ^ (-q) :=
    fun τ hτ => by
      rw [norm_mul, he, mul_one]
      exact hR.norm_deriv_le he hG (by linarith) hGb hz hr hcb hrz hτ
  obtain ⟨h1, -⟩ := hR.integrableOn_kernel he hz hG'c hq hdb (k := u) huc hub
  obtain ⟨h2, -⟩ := hR.integrableOn_kernel he hz hG.continuousOn hq (fun τ _ => hGb _
    (hR.add_mem z hz τ ‹_›)) (k := u') hu' hu'b
  have hlim0 : Tendsto (fun τ : ℝ => u τ * G (z + τ * e)) (𝓝[>] 0) (𝓝 (u 0 * G z)) := by
    have hc : ContinuousAt (fun τ : ℝ => u τ * G (z + τ * e)) 0 := by
      refine huc.continuousAt.mul ?_
      have : ContinuousAt G (z + ((0 : ℝ) : ℂ) * e) := by
        simpa using hG.continuousOn.continuousAt (hR.isOpen.mem_nhds hz)
      exact ContinuousAt.comp (g := G) this
        (by fun_prop : ContinuousAt (fun τ : ℝ => z + τ * e) 0)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hliminf : Tendsto (fun τ : ℝ => u τ * G (z + τ * e)) atTop (𝓝 0) := by
    have ht : Tendsto (fun τ : ℝ => K * B * τ ^ (-q)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < q)).const_mul (K * B)
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hub τ hτ.le) ?_ (norm_nonneg _) hK
    refine (hGb _ (hR.add_mem z hz τ hτ.le)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact Real.rpow_le_rpow_of_nonpos hτ (hR.le_norm he hz hτ.le) (by linarith)
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := u) (u' := u')
    (v := fun τ : ℝ => G (z + τ * e)) (v' := fun τ => deriv G (z + τ * e) * e)
    (fun τ _ => hu τ) hv h1 h2 hlim0 hliminf
  have hmul : ∫ τ in Ioi (0 : ℝ), u τ * (deriv G (z + τ * e) * e) =
      (∫ τ in Ioi (0 : ℝ), u τ * deriv G (z + τ * e)) * e := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
  rw [hmul] at key
  rw [eq_div_iff he0]
  linear_combination key

variable {κ : ℂ} (hκ : κ ≠ 0) (hκe : (κ * e).re ≤ 0)
include hκ hκe

/-- `V[G]′ = V₁[G]`. -/
theorem hasDerivAt_rayV {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G R) {B q : ℝ} (hq : 2 ≤ q)
    (hGb : ∀ t ∈ R, ‖G t‖ ≤ B * ‖t‖ ^ (-q)) {z : ℂ} (hz : z ∈ R) :
    HasDerivAt (rayV κ e G) (rayV1 κ e G z) z := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h := (hR.hasDerivAt_integral he hG hq hGb continuous_rayK
    (fun τ hτ => norm_rayK_le (κ := κ) hκe hτ) hz).const_mul (-e)
  refine h.congr_deriv ?_
  rw [hR.integral_mul_deriv he hG hq hGb (u := rayKer κ e) (u' := fun τ => -e * rayKer1 κ e τ)
    (K := max (2 / ‖κ‖) 1) (hasDerivAt_rayKer hκ) (continuous_const.mul continuous_rayK1)
    (fun τ hτ => (norm_rayK_le hκe hτ).trans (le_max_left _ _))
    (fun τ hτ => by
      rw [norm_mul, norm_neg, he, one_mul]
      exact (norm_rayK1_le hκe hτ).trans (le_max_right _ _)) hz, rayK_zero, rayV1]
  have : ∫ τ in Ioi (0 : ℝ), -e * rayKer1 κ e τ * G (z + τ * e) =
      -e * ∫ τ in Ioi (0 : ℝ), rayKer1 κ e τ * G (z + τ * e) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
  rw [this]
  field_simp
  ring

omit hκ in
/-- `V₁[G]′ = G − κ V₁[G]`; hence `δ = V[G]` solves `δ″ + κδ′ = G`. -/
theorem hasDerivAt_rayV1 {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G R) {B q : ℝ} (hq : 2 ≤ q)
    (hGb : ∀ t ∈ R, ‖G t‖ ≤ B * ‖t‖ ^ (-q)) {z : ℂ} (hz : z ∈ R) :
    HasDerivAt (rayV1 κ e G) (G z - κ * rayV1 κ e G z) z := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h := (hR.hasDerivAt_integral he hG hq hGb continuous_rayK1
    (fun τ hτ => norm_rayK1_le (κ := κ) hκe hτ) hz).const_mul (-e)
  refine h.congr_deriv ?_
  rw [hR.integral_mul_deriv he hG hq hGb (u := rayKer1 κ e) (u' := fun τ => κ * e * rayKer1 κ e τ)
    (K := max (‖κ‖) 1) hasDerivAt_rayK1 (continuous_const.mul continuous_rayK1)
    (fun τ hτ => (norm_rayK1_le hκe hτ).trans (le_max_right _ _))
    (fun τ hτ => by
      rw [norm_mul, norm_mul, he, mul_one]
      calc ‖κ‖ * ‖rayKer1 κ e τ‖ ≤ ‖κ‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_rayK1_le hκe hτ) (norm_nonneg _)
        _ ≤ max ‖κ‖ 1 := by rw [mul_one]; exact le_max_left _ _) hz, rayK1_zero, rayV1]
  have : ∫ τ in Ioi (0 : ℝ), κ * e * rayKer1 κ e τ * G (z + τ * e) =
      κ * e * ∫ τ in Ioi (0 : ℝ), rayKer1 κ e τ * G (z + τ * e) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
  rw [this]
  field_simp
  ring

end RayRegion

/-! ### Bounds for the Volterra operators -/

theorem rpow_neg_div_self {x : ℝ} (hx : 0 < x) (q : ℝ) : x ^ (-q) / x = x ^ (-(q + 1)) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one]
  field_simp

namespace RayRegion

variable {R : Set ℂ} {e : ℂ} (hR : RayRegion R e) (he : ‖e‖ = 1) {κ : ℂ} (hκe : (κ * e).re ≤ 0)
include hR he hκe

theorem norm_rayV_le {G : ℂ → ℂ} (hG : ContinuousOn G R) {A q : ℝ} (hq : 2 ≤ q) {z : ℂ}
    (hz : z ∈ R) (hb : ∀ τ : ℝ, 0 ≤ τ → ‖G (z + τ * e)‖ ≤ A * ‖z + τ * e‖ ^ (-q)) :
    ‖rayV κ e G z‖ ≤ max (2 / ‖κ‖) 1 * A * (‖z‖ ^ (1 - q) * rayC q) := by
  obtain ⟨-, h⟩ := hR.integrableOn_kernel he hz hG hq hb continuous_rayK
    (fun τ hτ => (norm_rayK_le (κ := κ) hκe hτ).trans (le_max_left _ _))
  rw [rayV, norm_mul, norm_neg, he, one_mul]
  exact (norm_integral_le_integral_norm _).trans h

theorem norm_rayV1_le {G : ℂ → ℂ} (hG : ContinuousOn G R) {A q : ℝ} (hq : 2 ≤ q) {z : ℂ}
    (hz : z ∈ R) (hb : ∀ τ : ℝ, 0 ≤ τ → ‖G (z + τ * e)‖ ≤ A * ‖z + τ * e‖ ^ (-q)) :
    ‖rayV1 κ e G z‖ ≤ max (2 / ‖κ‖) 1 * A * (‖z‖ ^ (1 - q) * rayC q) := by
  obtain ⟨-, h⟩ := hR.integrableOn_kernel he hz hG hq hb continuous_rayK1
    (fun τ hτ => (norm_rayK1_le (κ := κ) hκe hτ).trans (le_max_right _ _))
  rw [rayV1, norm_mul, norm_neg, he, one_mul]
  exact (norm_integral_le_integral_norm _).trans h

theorem rayV_sub {G₁ G₂ : ℂ → ℂ} (hG₁ : ContinuousOn G₁ R) (hG₂ : ContinuousOn G₂ R)
    {A q : ℝ} (hq : 2 ≤ q) {z : ℂ} (hz : z ∈ R)
    (hb₁ : ∀ τ : ℝ, 0 ≤ τ → ‖G₁ (z + τ * e)‖ ≤ A * ‖z + τ * e‖ ^ (-q))
    (hb₂ : ∀ τ : ℝ, 0 ≤ τ → ‖G₂ (z + τ * e)‖ ≤ A * ‖z + τ * e‖ ^ (-q)) :
    rayV κ e G₁ z - rayV κ e G₂ z = rayV κ e (fun t => G₁ t - G₂ t) z ∧
      rayV1 κ e G₁ z - rayV1 κ e G₂ z = rayV1 κ e (fun t => G₁ t - G₂ t) z := by
  have hK : ∀ τ : ℝ, 0 ≤ τ → ‖rayKer κ e τ‖ ≤ 2 / ‖κ‖ := fun τ hτ => norm_rayK_le hκe hτ
  have hK1 : ∀ τ : ℝ, 0 ≤ τ → ‖rayKer1 κ e τ‖ ≤ 1 := fun τ hτ => norm_rayK1_le hκe hτ
  obtain ⟨i₁, -⟩ := hR.integrableOn_kernel he hz hG₁ hq hb₁ continuous_rayK hK
  obtain ⟨i₂, -⟩ := hR.integrableOn_kernel he hz hG₂ hq hb₂ continuous_rayK hK
  obtain ⟨j₁, -⟩ := hR.integrableOn_kernel he hz hG₁ hq hb₁ continuous_rayK1 hK1
  obtain ⟨j₂, -⟩ := hR.integrableOn_kernel he hz hG₂ hq hb₂ continuous_rayK1 hK1
  constructor
  · rw [rayV, rayV, rayV, ← mul_sub, ← integral_sub i₁ i₂]
    simp only [mul_sub]
  · rw [rayV1, rayV1, rayV1, ← mul_sub, ← integral_sub j₁ j₂]
    simp only [mul_sub]

end RayRegion

/-! ### Existence: Picard iteration -/

/-- The right-hand side `G = −ρ − Pψ − Qφ` for a pair `(φ, ψ) = (δ, δ′)`. -/
def rayRhs (P Q ρ φ ψ : ℂ → ℂ) (t : ℂ) : ℂ := -ρ t - P t * ψ t - Q t * φ t

/-- The Picard iterates `(φₛ, ψₛ)`: `(φ₀, ψ₀) = 0`, `φₛ₊₁ = V[G(φₛ, ψₛ)]`,
`ψₛ₊₁ = V₁[G(φₛ, ψₛ)]`. -/
noncomputable def rayIter (κ e : ℂ) (P Q ρ : ℂ → ℂ) : ℕ → (ℂ → ℂ) × (ℂ → ℂ)
  | 0 => (0, 0)
  | s + 1 => (rayV κ e (rayRhs P Q ρ (rayIter κ e P Q ρ s).1 (rayIter κ e P Q ρ s).2),
      rayV1 κ e (rayRhs P Q ρ (rayIter κ e P Q ρ s).1 (rayIter κ e P Q ρ s).2))

/-- The bound for `G(φ, ψ)` from bounds for `φ` and `ψ`. -/
theorem norm_rayRhs_sub_le {R : Set ℂ} {e : ℂ} (hR : RayRegion R e) {P Q ρ : ℂ → ℂ} {β q : ℝ}
    (hPb : ∀ t ∈ R, ‖P t‖ ≤ β / ‖t‖) (hQb : ∀ t ∈ R, ‖Q t‖ ≤ β / ‖t‖) {φ₁ ψ₁ φ₂ ψ₂ : ℂ → ℂ} {A : ℝ} {t : ℂ} (ht : t ∈ R)
    (h1 : ‖φ₁ t - φ₂ t‖ ≤ A * ‖t‖ ^ (-q)) (h2 : ‖ψ₁ t - ψ₂ t‖ ≤ A * ‖t‖ ^ (-q)) :
    ‖rayRhs P Q ρ φ₁ ψ₁ t - rayRhs P Q ρ φ₂ ψ₂ t‖ ≤ 2 * β * A * ‖t‖ ^ (-(q + 1)) := by
  have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr (hR.ne_zero t ht)
  have hβ : 0 ≤ β := by
    have := (norm_nonneg _).trans (hPb t ht)
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr ht0)
  have e1 : rayRhs P Q ρ φ₁ ψ₁ t - rayRhs P Q ρ φ₂ ψ₂ t =
      -(P t * (ψ₁ t - ψ₂ t)) - Q t * (φ₁ t - φ₂ t) := by simp only [rayRhs]; ring
  rw [e1, ← rpow_neg_div_self ht0]
  calc ‖-(P t * (ψ₁ t - ψ₂ t)) - Q t * (φ₁ t - φ₂ t)‖
      ≤ ‖P t‖ * ‖ψ₁ t - ψ₂ t‖ + ‖Q t‖ * ‖φ₁ t - φ₂ t‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul, norm_mul]
    _ ≤ β / ‖t‖ * (A * ‖t‖ ^ (-q)) + β / ‖t‖ * (A * ‖t‖ ^ (-q)) := by
        gcongr
        · exact hPb t ht
        · exact hQb t ht
    _ = 2 * β * A * (‖t‖ ^ (-q) / ‖t‖) := by ring


theorem geom_sum_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (s : ℕ) :
    ∑ j ∈ Finset.range s, r ^ j ≤ 2 := by
  refine le_trans (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hr0 hr j) ?_
  exact sum_geometric_two_le s

section Iteration

variable {R : Set ℂ} {e κ : ℂ} (hR : RayRegion R e) (he : ‖e‖ = 1) (hκ : κ ≠ 0)
  (hκe : (κ * e).re ≤ 0) {P Q ρ : ℂ → ℂ} (hP : DifferentiableOn ℂ P R)
  (hQ : DifferentiableOn ℂ Q R) (hρ : DifferentiableOn ℂ ρ R) {β M q : ℝ} (hq : 1 ≤ q)
  (hPb : ∀ t ∈ R, ‖P t‖ ≤ β / ‖t‖) (hQb : ∀ t ∈ R, ‖Q t‖ ≤ β / ‖t‖)
  (hρb : ∀ t ∈ R, ‖ρ t‖ ≤ M * ‖t‖ ^ (-(q + 1)))
  (hsmall : 2 * max (2 / ‖κ‖) 1 * β * rayC (q + 1) ≤ 1 / 2) (hβ : 0 ≤ β) (hM : 0 ≤ M)
include hR he hκ hκe hP hQ hρ hq hPb hQb hρb hsmall hβ hM

omit hsmall in
/-- The Picard iterates are holomorphic, `φₛ′ = ψₛ`, and
`|φₛ₊₁ − φₛ|, |ψₛ₊₁ − ψₛ| ≤ a rˢ |z|^{−q}` with `a = L M c`, `r = 2Lβc ≤ ½`. -/
theorem rayIter_spec (s : ℕ) :
    DifferentiableOn ℂ (rayIter κ e P Q ρ s).1 R ∧ DifferentiableOn ℂ (rayIter κ e P Q ρ s).2 R ∧
    (∀ z ∈ R, HasDerivAt (rayIter κ e P Q ρ s).1 ((rayIter κ e P Q ρ s).2 z) z) ∧
    (∀ z ∈ R, ‖(rayIter κ e P Q ρ s).1 z‖ ≤
        max (2 / ‖κ‖) 1 * M * rayC (q + 1) *
          (∑ j ∈ Finset.range s, (2 * max (2 / ‖κ‖) 1 * β * rayC (q + 1)) ^ j) * ‖z‖ ^ (-q) ∧
      ‖(rayIter κ e P Q ρ s).2 z‖ ≤
        max (2 / ‖κ‖) 1 * M * rayC (q + 1) *
          (∑ j ∈ Finset.range s, (2 * max (2 / ‖κ‖) 1 * β * rayC (q + 1)) ^ j) * ‖z‖ ^ (-q)) ∧
    (∀ z ∈ R, ‖(rayIter κ e P Q ρ (s + 1)).1 z - (rayIter κ e P Q ρ s).1 z‖ ≤
        max (2 / ‖κ‖) 1 * M * rayC (q + 1) *
          (2 * max (2 / ‖κ‖) 1 * β * rayC (q + 1)) ^ s * ‖z‖ ^ (-q) ∧
      ‖(rayIter κ e P Q ρ (s + 1)).2 z - (rayIter κ e P Q ρ s).2 z‖ ≤
        max (2 / ‖κ‖) 1 * M * rayC (q + 1) *
          (2 * max (2 / ‖κ‖) 1 * β * rayC (q + 1)) ^ s * ‖z‖ ^ (-q)) := by
  set L := max (2 / ‖κ‖) 1 with hL
  set c := rayC (q + 1) with hc
  set a := L * M * c with ha
  set r := 2 * L * β * c with hr
  have hq2 : 2 ≤ q + 1 := by linarith
  have hexp : ∀ x : ℝ, x ^ (1 - (q + 1)) = x ^ (-q) := fun x => by
    rw [show (1 : ℝ) - (q + 1) = -q by ring]
  have hL0 : 0 ≤ L := le_trans zero_le_one (le_max_right _ _)
  have hc0 : 0 ≤ c := rayC_nonneg _
  -- `M ≥ 0` and `β ≥ 0` are only used at points of `R`
  -- the right-hand side of a pair of holomorphic functions
  have hG_diff : ∀ φ ψ : ℂ → ℂ, DifferentiableOn ℂ φ R → DifferentiableOn ℂ ψ R →
      DifferentiableOn ℂ (rayRhs P Q ρ φ ψ) R := fun φ ψ hφ hψ => by
    unfold rayRhs
    exact ((hρ.neg).sub (hP.mul hψ)).sub (hQ.mul hφ)
  have hG_bound : ∀ φ ψ : ℂ → ℂ, ∀ A : ℝ, (∀ t ∈ R, ‖φ t‖ ≤ A * ‖t‖ ^ (-q)) →
      (∀ t ∈ R, ‖ψ t‖ ≤ A * ‖t‖ ^ (-q)) →
      ∀ t ∈ R, ‖rayRhs P Q ρ φ ψ t‖ ≤ (M + 2 * β * A) * ‖t‖ ^ (-(q + 1)) :=
    fun φ ψ A hφ hψ t ht => by
      have h := norm_rayRhs_sub_le hR hPb hQb (ρ := ρ)
        (φ₂ := 0) (ψ₂ := 0) ht (by simpa using hφ t ht) (by simpa using hψ t ht)
      have h0 : rayRhs P Q ρ 0 0 t = -ρ t := by simp [rayRhs]
      rw [h0] at h
      calc ‖rayRhs P Q ρ φ ψ t‖ ≤ ‖rayRhs P Q ρ φ ψ t - -ρ t‖ + ‖ρ t‖ := by
            have := norm_add_le (rayRhs P Q ρ φ ψ t - -ρ t) (-ρ t)
            rwa [norm_neg, sub_add_cancel] at this
        _ ≤ 2 * β * A * ‖t‖ ^ (-(q + 1)) + M * ‖t‖ ^ (-(q + 1)) := add_le_add h (hρb t ht)
        _ = (M + 2 * β * A) * ‖t‖ ^ (-(q + 1)) := by ring
  induction s with
  | zero =>
    refine ⟨differentiableOn_const 0, differentiableOn_const 0,
      fun z _ => hasDerivAt_const z 0, fun z _ => by simp [rayIter], fun z hz => ?_⟩
    have hb : ∀ τ : ℝ, 0 ≤ τ → ‖rayRhs P Q ρ 0 0 (z + τ * e)‖ ≤
        M * ‖z + τ * e‖ ^ (-(q + 1)) := fun τ hτ => by
      simpa [rayRhs] using hρb _ (hR.add_mem z hz τ hτ)
    have hcont : ContinuousOn (rayRhs P Q ρ 0 0) R :=
      (hG_diff 0 0 (differentiableOn_const 0) (differentiableOn_const 0)).continuousOn
    have h1 := hR.norm_rayV_le he hκe hcont hq2 hz hb
    have h2 := hR.norm_rayV1_le he hκe hcont hq2 hz hb
    rw [hexp] at h1 h2
    simp only [rayIter, Pi.zero_apply, sub_zero, pow_zero,
      mul_one]
    exact ⟨by linarith, by linarith⟩
  | succ s ih =>
    obtain ⟨hd1, hd2, -, hbd, hdiff⟩ := ih
    set φ := (rayIter κ e P Q ρ s).1
    set ψ := (rayIter κ e P Q ρ s).2
    set S := ∑ j ∈ Finset.range s, r ^ j
    have hr0 : 0 ≤ r := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) hβ) hc0
    have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hL0 hM) hc0
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => pow_nonneg hr0 j
    -- `G = G(φ, ψ)`
    have hGd := hG_diff φ ψ hd1 hd2
    have hGb := hG_bound φ ψ (a * S) (fun t ht => (hbd t ht).1) (fun t ht => (hbd t ht).2)
    have hiter : rayIter κ e P Q ρ (s + 1) =
        (rayV κ e (rayRhs P Q ρ φ ψ), rayV1 κ e (rayRhs P Q ρ φ ψ)) := rfl
    have hD1 : ∀ z ∈ R, HasDerivAt (rayIter κ e P Q ρ (s + 1)).1
        ((rayIter κ e P Q ρ (s + 1)).2 z) z := fun z hz => by
      rw [hiter]; exact hR.hasDerivAt_rayV he hκ hκe hGd hq2 hGb hz
    have hD2 : ∀ z ∈ R, HasDerivAt (rayIter κ e P Q ρ (s + 1)).2
        (rayRhs P Q ρ φ ψ z - κ * (rayIter κ e P Q ρ (s + 1)).2 z) z := fun z hz => by
      rw [hiter]; exact hR.hasDerivAt_rayV1 he hκe hGd hq2 hGb hz
    have hdd1 : DifferentiableOn ℂ (rayIter κ e P Q ρ (s + 1)).1 R := fun z hz =>
      (hD1 z hz).differentiableAt.differentiableWithinAt
    have hdd2 : DifferentiableOn ℂ (rayIter κ e P Q ρ (s + 1)).2 R := fun z hz =>
      (hD2 z hz).differentiableAt.differentiableWithinAt
    refine ⟨hdd1, hdd2, hD1, fun z hz => ?_, fun z hz => ?_⟩
    · rw [Finset.sum_range_succ]
      obtain ⟨b1, b2⟩ := hbd z hz
      obtain ⟨c1, c2⟩ := hdiff z hz
      constructor
      · calc ‖(rayIter κ e P Q ρ (s + 1)).1 z‖
            ≤ ‖φ z‖ + ‖(rayIter κ e P Q ρ (s + 1)).1 z - φ z‖ := by
              have := norm_add_le (φ z) ((rayIter κ e P Q ρ (s + 1)).1 z - φ z)
              rwa [add_sub_cancel] at this
          _ ≤ _ := by linarith
      · calc ‖(rayIter κ e P Q ρ (s + 1)).2 z‖
            ≤ ‖ψ z‖ + ‖(rayIter κ e P Q ρ (s + 1)).2 z - ψ z‖ := by
              have := norm_add_le (ψ z) ((rayIter κ e P Q ρ (s + 1)).2 z - ψ z)
              rwa [add_sub_cancel] at this
          _ ≤ _ := by linarith
    · -- the next difference
      set φ' := (rayIter κ e P Q ρ (s + 1)).1
      set ψ' := (rayIter κ e P Q ρ (s + 1)).2
      have hbd' : ∀ t ∈ R, ‖φ' t‖ ≤ a * (S + r ^ s) * ‖t‖ ^ (-q) ∧
          ‖ψ' t‖ ≤ a * (S + r ^ s) * ‖t‖ ^ (-q) := fun t ht => by
        obtain ⟨b1, b2⟩ := hbd t ht
        obtain ⟨c1, c2⟩ := hdiff t ht
        constructor
        · have := norm_add_le (φ t) (φ' t - φ t)
          rw [add_sub_cancel] at this
          linarith
        · have := norm_add_le (ψ t) (ψ' t - ψ t)
          rw [add_sub_cancel] at this
          linarith
      have hiter2 : rayIter κ e P Q ρ (s + 1 + 1) =
          (rayV κ e (rayRhs P Q ρ φ' ψ'), rayV1 κ e (rayRhs P Q ρ φ' ψ')) := rfl
      have hGd' := hG_diff φ' ψ' hdd1 hdd2
      set A := M + 2 * β * (a * (S + r ^ s) + a * S) with hA
      have hb1 : ∀ τ : ℝ, 0 ≤ τ → ‖rayRhs P Q ρ φ' ψ' (z + τ * e)‖ ≤
          A * ‖z + τ * e‖ ^ (-(q + 1)) := fun τ hτ => by
        refine (hG_bound φ' ψ' (a * (S + r ^ s)) (fun t ht => (hbd' t ht).1)
          (fun t ht => (hbd' t ht).2) _ (hR.add_mem z hz τ hτ)).trans ?_
        gcongr
        rw [hA]
        nlinarith [mul_nonneg hβ (mul_nonneg ha0 hS0)]
      have hb2 : ∀ τ : ℝ, 0 ≤ τ → ‖rayRhs P Q ρ φ ψ (z + τ * e)‖ ≤
          A * ‖z + τ * e‖ ^ (-(q + 1)) := fun τ hτ => by
        refine (hGb _ (hR.add_mem z hz τ hτ)).trans ?_
        gcongr
        rw [hA]
        nlinarith [mul_nonneg hβ (mul_nonneg ha0 (add_nonneg hS0 (pow_nonneg hr0 s)))]
      obtain ⟨e1, e2⟩ := hR.rayV_sub he hκe hGd'.continuousOn hGd.continuousOn hq2 hz hb1 hb2
      have hdb : ∀ τ : ℝ, 0 ≤ τ →
          ‖(fun t => rayRhs P Q ρ φ' ψ' t - rayRhs P Q ρ φ ψ t) (z + τ * e)‖ ≤
            2 * β * (a * r ^ s) * ‖z + τ * e‖ ^ (-(q + 1)) := fun τ hτ => by
        have ht := hR.add_mem z hz τ hτ
        exact norm_rayRhs_sub_le hR hPb hQb (ρ := ρ) ht
          (hdiff _ ht).1 (hdiff _ ht).2
      have hcd : ContinuousOn (fun t => rayRhs P Q ρ φ' ψ' t - rayRhs P Q ρ φ ψ t) R :=
        hGd'.continuousOn.sub hGd.continuousOn
      have k1 := hR.norm_rayV_le he hκe hcd hq2 hz hdb
      have k2 := hR.norm_rayV1_le he hκe hcd hq2 hz hdb
      rw [hexp] at k1 k2
      have e1' : rayV κ e (rayRhs P Q ρ φ' ψ') z - φ' z =
          rayV κ e (fun t => rayRhs P Q ρ φ' ψ' t - rayRhs P Q ρ φ ψ t) z := e1
      have e2' : rayV1 κ e (rayRhs P Q ρ φ' ψ') z - ψ' z =
          rayV1 κ e (fun t => rayRhs P Q ρ φ' ψ' t - rayRhs P Q ρ φ ψ t) z := e2
      rw [hiter2]
      simp only
      rw [e1', e2']
      have hfin : L * (2 * β * (a * r ^ s)) * (‖z‖ ^ (-q) * c) = a * r ^ (s + 1) * ‖z‖ ^ (-q) := by
        rw [hr, ha, pow_succ]; ring
      exact ⟨k1.trans hfin.le, k2.trans hfin.le⟩

end Iteration


/-- Geometric tails: if `|Fⱼ₊₁ − Fⱼ| ≤ A rʲ` (`0 ≤ r ≤ ½`) then `|Fₘ − Fₙ| ≤ 2A rⁿ` (`m ≥ n`). -/
theorem norm_sub_le_of_geom {F : ℕ → ℂ} {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hF : ∀ j, ‖F (j + 1) - F j‖ ≤ A * r ^ j) {n m : ℕ} (hnm : n ≤ m) :
    ‖F m - F n‖ ≤ 2 * A * r ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have h1 : F (n + k) - F n = ∑ j ∈ Finset.range k, (F (n + (j + 1)) - F (n + j)) := by
    rw [Finset.sum_range_sub (fun j => F (n + j)) k]
    simp
  rw [h1]
  calc ‖∑ j ∈ Finset.range k, (F (n + (j + 1)) - F (n + j))‖
      ≤ ∑ j ∈ Finset.range k, A * r ^ n * r ^ j := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [mul_assoc, ← pow_add]
        exact hF (n + j)
    _ = A * r ^ n * ∑ j ∈ Finset.range k, r ^ j := by rw [Finset.mul_sum]
    _ ≤ A * r ^ n * 2 :=
        mul_le_mul_of_nonneg_left (geom_sum_le_two hr0 hr k) (by positivity)
    _ = 2 * A * r ^ n := by ring

theorem norm_lim_sub_le_of_geom {F : ℕ → ℂ} {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) (hF : ∀ j, ‖F (j + 1) - F j‖ ≤ A * r ^ j) {L : ℂ}
    (hL : Tendsto F atTop (𝓝 L)) (n : ℕ) : ‖L - F n‖ ≤ 2 * A * r ^ n := by
  have ht : Tendsto (fun m => ‖F m - F n‖) atTop (𝓝 ‖L - F n‖) :=
    (hL.sub_const (F n)).norm
  exact le_of_tendsto ht (eventually_atTop.mpr ⟨n, fun m hm => norm_sub_le_of_geom hA hr0 hr hF hm⟩)

section Existence

variable {R : Set ℂ} {e κ : ℂ} (hR : RayRegion R e) (he : ‖e‖ = 1) (hκ : κ ≠ 0)
  (hκe : (κ * e).re ≤ 0) {P Q ρ : ℂ → ℂ} (hP : DifferentiableOn ℂ P R)
  (hQ : DifferentiableOn ℂ Q R) (hρ : DifferentiableOn ℂ ρ R) {β M q : ℝ} (hq : 1 ≤ q)
  (hPb : ∀ t ∈ R, ‖P t‖ ≤ β / ‖t‖) (hQb : ∀ t ∈ R, ‖Q t‖ ≤ β / ‖t‖)
  (hρb : ∀ t ∈ R, ‖ρ t‖ ≤ M * ‖t‖ ^ (-(q + 1)))
  (hsmall : 2 * max (2 / ‖κ‖) 1 * β * rayC (q + 1) ≤ 1 / 2) (hβ : 0 ≤ β) (hM : 0 ≤ M)
  {b : ℝ} (hb : 0 < b) (hRb : ∀ z ∈ R, b ≤ ‖z‖)
include hR he hκ hκe hP hQ hρ hq hPb hQb hρb hsmall hβ hM hb hRb

/-- **The Volterra equation along rays** (Olver 1997b, Ch. 7, §2.3): there is a holomorphic `δ`
on `R` with `δ″ + κδ′ = −ρ − Pδ′ − Qδ` and `|δ(z)|, |δ′(z)| ≤ 2LMc_{q+1} |z|^{−q}`,
`L = max(2/|κ|, 1)`. -/
theorem ray_volterra :
    ∃ δ δ₁ : ℂ → ℂ, (∀ z ∈ R, HasDerivAt δ (δ₁ z) z ∧
        HasDerivAt δ₁ (rayRhs P Q ρ δ δ₁ z - κ * δ₁ z) z) ∧
      ∀ z ∈ R, ‖δ z‖ ≤ 2 * (max (2 / ‖κ‖) 1 * M * rayC (q + 1)) * ‖z‖ ^ (-q) ∧
        ‖δ₁ z‖ ≤ 2 * (max (2 / ‖κ‖) 1 * M * rayC (q + 1)) * ‖z‖ ^ (-q) := by
  have spec := rayIter_spec hR he hκ hκe hP hQ hρ hq hPb hQb hρb hβ hM
  set L := max (2 / ‖κ‖) 1 with hL
  set c := rayC (q + 1) with hc
  set a := L * M * c with ha
  set r := 2 * L * β * c with hr
  have hL0 : 0 ≤ L := le_trans zero_le_one (le_max_right _ _)
  have hc0 : 0 ≤ c := rayC_nonneg _
  have hr0 : 0 ≤ r := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) hβ) hc0
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hL0 hM) hc0
  have hq2 : 2 ≤ q + 1 := by linarith
  set φ := fun s => (rayIter κ e P Q ρ s).1 with hφ
  set ψ := fun s => (rayIter κ e P Q ρ s).2 with hψ
  set W := b ^ (-q) with hW
  have hwW : ∀ z ∈ R, ‖z‖ ^ (-q) ≤ W := fun z hz =>
    Real.rpow_le_rpow_of_nonpos hb (hRb z hz) (by linarith)
  have hw0 : ∀ z : ℂ, 0 ≤ ‖z‖ ^ (-q) := fun z => by positivity
  -- uniform convergence of the telescoping series
  have hsum : Summable fun n : ℕ => a * r ^ n * W :=
    ((summable_geometric_of_lt_one hr0 (by linarith)).mul_left a).mul_right W
  have hunif : ∀ F : ℕ → ℂ → ℂ, F 0 = 0 →
      (∀ n, ∀ z ∈ R, ‖F (n + 1) z - F n z‖ ≤ a * r ^ n * ‖z‖ ^ (-q)) →
      TendstoUniformlyOn F (fun z => ∑' n, (F (n + 1) z - F n z)) atTop R := by
    intro F hF0 hF
    have h := tendstoUniformlyOn_tsum_nat hsum (f := fun n z => F (n + 1) z - F n z) (s := R)
      fun n z hz => (hF n z hz).trans (mul_le_mul_of_nonneg_left (hwW z hz) (by positivity))
    refine h.congr (Eventually.of_forall fun N z _ => ?_)
    simp only
    rw [Finset.sum_range_sub (fun n => F n z), hF0, Pi.zero_apply, sub_zero]
  have h0φ : φ 0 = 0 := rfl
  have h0ψ : ψ 0 = 0 := rfl
  have hUφ := hunif φ h0φ fun n z hz => (spec n).2.2.2.2 z hz |>.1
  have hUψ := hunif ψ h0ψ fun n z hz => (spec n).2.2.2.2 z hz |>.2
  set δ := fun z => ∑' n, (φ (n + 1) z - φ n z) with hδ
  set δ₁ := fun z => ∑' n, (ψ (n + 1) z - ψ n z) with hδ₁
  have hder : ∀ z ∈ R, HasDerivAt δ (δ₁ z) z := fun z hz =>
    hasDerivAt_of_tendstoLocallyUniformlyOn hR.isOpen hUψ.tendstoLocallyUniformlyOn
      (Eventually.of_forall fun n x hx => (spec n).2.2.1 x hx)
      (fun x hx => hUφ.tendsto_at hx) hz
  have hδd : DifferentiableOn ℂ δ R := fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  have hδ₁d : DifferentiableOn ℂ δ₁ R :=
    hUψ.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (spec n).2.1) hR.isOpen
  -- tail bounds
  have htφ : ∀ z ∈ R, ∀ n, ‖δ z - φ n z‖ ≤ 2 * (a * ‖z‖ ^ (-q)) * r ^ n := fun z hz n =>
    norm_lim_sub_le_of_geom (F := fun n => φ n z) (by positivity) hr0 hsmall
      (fun j => by rw [mul_right_comm]; exact ((spec j).2.2.2.2 z hz).1) (hUφ.tendsto_at hz) n
  have htψ : ∀ z ∈ R, ∀ n, ‖δ₁ z - ψ n z‖ ≤ 2 * (a * ‖z‖ ^ (-q)) * r ^ n := fun z hz n =>
    norm_lim_sub_le_of_geom (F := fun n => ψ n z) (by positivity) hr0 hsmall
      (fun j => by rw [mul_right_comm]; exact ((spec j).2.2.2.2 z hz).2) (hUψ.tendsto_at hz) n
  have hbδ : ∀ z ∈ R, ‖δ z‖ ≤ 2 * a * ‖z‖ ^ (-q) ∧ ‖δ₁ z‖ ≤ 2 * a * ‖z‖ ^ (-q) :=
    fun z hz => by
      have h1 := htφ z hz 0
      have h2 := htψ z hz 0
      simp only [h0φ, h0ψ, Pi.zero_apply, sub_zero, pow_zero, mul_one] at h1 h2
      exact ⟨by linarith, by linarith⟩
  -- the fixed-point property `δ₁ = V₁[G(δ, δ₁)]`
  set G := rayRhs P Q ρ δ δ₁ with hG
  have hGd : DifferentiableOn ℂ G R := by
    rw [hG]; unfold rayRhs
    exact ((hρ.neg).sub (hP.mul hδ₁d)).sub (hQ.mul hδd)
  have hGb : ∀ t ∈ R, ‖G t‖ ≤ (M + 2 * β * (2 * a)) * ‖t‖ ^ (-(q + 1)) := fun t ht => by
    have h := norm_rayRhs_sub_le hR hPb hQb (ρ := ρ)
      (φ₂ := 0) (ψ₂ := 0) ht (by simpa using (hbδ t ht).1) (by simpa using (hbδ t ht).2)
    have h0 : rayRhs P Q ρ 0 0 t = -ρ t := by simp [rayRhs]
    rw [h0] at h
    have := norm_add_le (G t - -ρ t) (-ρ t)
    rw [norm_neg, sub_add_cancel] at this
    have := hρb t ht
    nlinarith
  have hfix : ∀ z ∈ R, δ₁ z = rayV1 κ e G z := by
    intro z hz
    refine tendsto_nhds_unique ((hUψ.tendsto_at hz).comp (tendsto_add_atTop_nat 1)) ?_
    -- `ψₙ₊₁ z = V₁[Gₙ] z → V₁[G] z`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => L * (2 * β * (2 * (a * 1) * r ^ n)) *
        (‖z‖ ^ (1 - (q + 1)) * c)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by linarith : r < 1)).const_mul
        (L * (2 * β * (2 * (a * 1)))) |>.mul_const (‖z‖ ^ (1 - (q + 1)) * c)
      simp only [mul_zero, zero_mul] at this
      refine this.congr fun n => by ring
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    simp only [Function.comp_apply]
    have hbn := (spec n).2.2.2.1
    have hsn : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := geom_sum_le_two hr0 hsmall n
    have hGn : ∀ t ∈ R, ‖rayRhs P Q ρ (φ n) (ψ n) t‖ ≤
        (M + 2 * β * (2 * a)) * ‖t‖ ^ (-(q + 1)) := fun t ht => by
      have h := norm_rayRhs_sub_le hR hPb hQb (ρ := ρ)
        (φ₂ := 0) (ψ₂ := 0) ht (A := 2 * a)
        (by simpa using (hbn t ht).1.trans (mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left hsn ha0]) (hw0 t)))
        (by simpa using (hbn t ht).2.trans (mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left hsn ha0]) (hw0 t)))
      have h0 : rayRhs P Q ρ 0 0 t = -ρ t := by simp [rayRhs]
      rw [h0] at h
      have := norm_add_le (rayRhs P Q ρ (φ n) (ψ n) t - -ρ t) (-ρ t)
      rw [norm_neg, sub_add_cancel] at this
      have := hρb t ht
      nlinarith
    have hGnd : DifferentiableOn ℂ (rayRhs P Q ρ (φ n) (ψ n)) R := by
      unfold rayRhs
      exact ((hρ.neg).sub (hP.mul (spec n).2.1)).sub (hQ.mul (spec n).1)
    obtain ⟨-, e2⟩ := hR.rayV_sub he hκe hGnd.continuousOn hGd.continuousOn hq2 hz
      (fun τ hτ => hGn _ (hR.add_mem z hz τ hτ)) (fun τ hτ => hGb _ (hR.add_mem z hz τ hτ))
    have hψn : ψ (n + 1) z = rayV1 κ e (rayRhs P Q ρ (φ n) (ψ n)) z := rfl
    rw [hψn, e2]
    refine hR.norm_rayV1_le he hκe (hGnd.continuousOn.sub hGd.continuousOn) hq2 hz
      (fun τ hτ => ?_)
    have ht := hR.add_mem z hz τ hτ
    have h := norm_rayRhs_sub_le hR hPb hQb (ρ := ρ)
      (φ₁ := φ n) (ψ₁ := ψ n) (φ₂ := δ) (ψ₂ := δ₁) ht (A := 2 * (a * 1) * r ^ n)
      (by rw [norm_sub_rev]; have := htφ _ ht n; nlinarith [hw0 (z + τ * e)])
      (by rw [norm_sub_rev]; have := htψ _ ht n; nlinarith [hw0 (z + τ * e)])
    exact h
  refine ⟨δ, δ₁, fun z hz => ⟨hder z hz, ?_⟩, hbδ⟩
  have h := hR.hasDerivAt_rayV1 he hκe hGd hq2 hGb hz
  rw [← hfix z hz] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hR.isOpen.mem_nhds hz] with t ht using hfix t ht

end Existence


/-! ### Uniqueness: Wronskians along rays -/

/-- A solution of `ω′ = −(k + p) ω` on `[0, ∞)` with `|p| ≤ η < −ℜk` that stays bounded
vanishes at `0` (otherwise it grows like `e^{(−ℜk − η)s}`). -/
theorem eq_zero_of_hasDerivAt_ray {ω p : ℝ → ℂ} {k : ℂ} (hp : Continuous p)
    (hω : ∀ s : ℝ, 0 ≤ s → HasDerivAt ω (-(k + p s) * ω s) s) {η C : ℝ}
    (hpη : ∀ s : ℝ, 0 ≤ s → ‖p s‖ ≤ η) (hη : η < -k.re) (hC : ∀ s : ℝ, 0 ≤ s → ‖ω s‖ ≤ C) :
    ω 0 = 0 := by
  set I := fun s : ℝ => ∫ x in (0 : ℝ)..s, p x with hI
  have hIder : ∀ s, HasDerivAt I (p s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
  set μ := fun s : ℝ => ω s * cexp (k * s + I s) with hμ
  have hμder : ∀ s : ℝ, 0 ≤ s → HasDerivAt μ 0 s := fun s hs => by
    have hlin : HasDerivAt (fun s : ℝ => k * (s : ℂ) + I s) (k + p s) s := by
      have := ((hasDerivAt_id s).ofReal_comp.const_mul k).fun_add (hIder s)
      simpa using this
    have := (hω s hs).mul hlin.cexp
    refine this.congr_deriv ?_
    ring
  have hconst : ∀ S : ℝ, 0 ≤ S → μ S = μ 0 := fun S hS => by
    refine constant_of_has_deriv_right_zero (fun x hx => (hμder x hx.1).continuousAt
      |>.continuousWithinAt) (fun x hx => (hμder x hx.1).hasDerivWithinAt) S ⟨hS, le_rfl⟩
  have hμ0 : μ 0 = ω 0 := by simp [hμ, hI]
  have hbound : ∀ S : ℝ, 0 ≤ S → ‖ω 0‖ ≤ C * Real.exp ((k.re + η) * S) := fun S hS => by
    rw [← hμ0, ← hconst S hS, hμ, norm_mul, Complex.norm_exp]
    have hIS : ‖I S‖ ≤ η * S := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := S) (C := η)
        (f := p) fun x hx => hpη x (by
          rw [Set.uIoc_of_le hS] at hx; exact hx.1.le)
      simpa [abs_of_nonneg hS] using this
    have hre : (k * S + I S).re ≤ (k.re + η) * S := by
      have h1 : (k * (S : ℂ)).re = k.re * S := by simp
      have h2 : (I S).re ≤ η * S := (Complex.re_le_norm _).trans hIS
      rw [Complex.add_re, h1]
      linarith
    exact mul_le_mul (hC S hS) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hC 0 le_rfl))
  have hneg : k.re + η < 0 := by linarith
  have ht : Tendsto (fun S : ℝ => C * Real.exp ((k.re + η) * S)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul C
    simpa [Function.comp_def] using this
  have h0 : ‖ω 0‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨0, fun S hS => hbound S hS⟩)
  exact norm_le_zero_iff.mp h0


/-- **Uniqueness of the recessive solution.** Two solutions of `v″ + (κ + P) v′ + Q v = 0` on a
preconnected open `Ω` coincide when, on an open nonempty `U ⊆ Ω`, the rays `z + sê` stay in `Ω`
with `|P| ≤ η < −ℜ(κê)` there, the Wronskian is bounded along them, `v₂ − v₁ → 0` along them,
and `|v₁ − 1| ≤ ½` on `Ω` (Olver 1997b, Ch. 7, end of §2.3). -/
theorem eqOn_of_ray {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hU : IsOpen U)
    (hUn : U.Nonempty) (hUΩ : U ⊆ Ω) {κ ê : ℂ} (hê : ‖ê‖ = 1) {P Q v₁ v₂ d₁ d₂ : ℂ → ℂ}
    (hP : ContinuousOn P Ω)
    (h₁ : ∀ z ∈ Ω, HasDerivAt v₁ (d₁ z) z ∧ HasDerivAt d₁ (-((κ + P z) * d₁ z) - Q z * v₁ z) z)
    (h₂ : ∀ z ∈ Ω, HasDerivAt v₂ (d₂ z) z ∧ HasDerivAt d₂ (-((κ + P z) * d₂ z) - Q z * v₂ z) z)
    {η : ℝ} (hη : η < -(κ * ê).re)
    (hray : ∀ z ∈ U, ∀ s : ℝ, 0 ≤ s → z + s * ê ∈ Ω ∧ ‖P (z + s * ê)‖ ≤ η)
    (hW : ∀ z ∈ U, ∃ C, ∀ s : ℝ, 0 ≤ s →
      ‖v₁ (z + s * ê) * d₂ (z + s * ê) - d₁ (z + s * ê) * v₂ (z + s * ê)‖ ≤ C)
    (hv₁ : ∀ z ∈ Ω, ‖v₁ z - 1‖ ≤ 1 / 2)
    (hlim : ∀ z ∈ U, Tendsto (fun s : ℝ => v₂ (z + s * ê) - v₁ (z + s * ê)) atTop (𝓝 0)) :
    ∀ z ∈ Ω, v₂ z = v₁ z := by
  set Wr := fun z => v₁ z * d₂ z - d₁ z * v₂ z with hWr
  have hWder : ∀ z ∈ Ω, HasDerivAt Wr (-(κ + P z) * Wr z) z := fun z hz => by
    obtain ⟨a1, b1⟩ := h₁ z hz
    obtain ⟨a2, b2⟩ := h₂ z hz
    refine ((a1.mul b2).sub (b1.mul a2)).congr_deriv ?_
    simp only [hWr]
    ring
  have hline : ∀ z : ℂ, ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s * ê) ê s := fun z s => by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const ê).const_add z
  -- step 1: the Wronskian vanishes on `U`
  have hWU : ∀ z ∈ U, Wr z = 0 := by
    intro z hz
    obtain ⟨C, hC⟩ := hW z hz
    have hmem : ∀ s : ℝ, z + ((max s 0 : ℝ) : ℂ) * ê ∈ Ω := fun s =>
      (hray z hz _ (le_max_right _ _)).1
    have hpc : Continuous fun s : ℝ => P (z + ((max s 0 : ℝ) : ℂ) * ê) * ê :=
      (hP.comp_continuous (by fun_prop) hmem).mul continuous_const
    have := eq_zero_of_hasDerivAt_ray (ω := fun s : ℝ => Wr (z + s * ê)) (k := κ * ê) hpc
      (fun s hs => by
        have ht := (hray z hz s hs).1
        refine ((hWder _ ht).comp s (hline z s)).congr_deriv ?_
        rw [max_eq_left hs]
        ring)
      (fun s hs => by
        rw [norm_mul, hê, mul_one, max_eq_left hs]
        exact (hray z hz s hs).2) hη (fun s hs => hC s hs)
    simpa using this
  -- step 2: hence on `Ω`
  obtain ⟨z₀, hz₀⟩ := hUn
  have hWd : DifferentiableOn ℂ Wr Ω := fun z hz => (hWder z hz).differentiableAt.differentiableWithinAt
  have hWΩ : ∀ z ∈ Ω, Wr z = 0 := fun z hz =>
    (hWd.analyticOnNhd hΩ).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc (hUΩ hz₀)
      (by filter_upwards [hU.mem_nhds hz₀] with w hw using hWU w hw) hz
  -- step 3: `v₂/v₁` is constant
  have hne : ∀ z ∈ Ω, v₁ z ≠ 0 := fun z hz h0 => by
    have := hv₁ z hz
    rw [h0, zero_sub, norm_neg, norm_one] at this
    norm_num at this
  set h := fun z => v₂ z / v₁ z with hh
  have hhder : ∀ z ∈ Ω, HasDerivAt h 0 z := fun z hz => by
    refine ((h₂ z hz).1.div (h₁ z hz).1 (hne z hz)).congr_deriv ?_
    have := hWΩ z hz
    simp only [hWr] at this
    rw [div_eq_zero_iff]
    left
    linear_combination this
  have hconst : ∀ z ∈ Ω, h z = h z₀ := fun z hz =>
    hΩ.is_const_of_deriv_eq_zero hΩc
      (fun w hw => (hhder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hhder w hw).deriv) hz (hUΩ hz₀)
  -- step 4: the constant is `1`
  have hc : h z₀ = 1 := by
    have ht : Tendsto (fun s : ℝ => h (z₀ + s * ê) - 1) atTop (𝓝 0) := by
      have hb : ∀ s : ℝ, 0 ≤ s → ‖h (z₀ + s * ê) - 1‖ ≤
          2 * ‖v₂ (z₀ + s * ê) - v₁ (z₀ + s * ê)‖ := fun s hs => by
        have hm := (hray z₀ hz₀ s hs).1
        have hv := hv₁ _ hm
        have hv0 : (1 : ℝ) / 2 ≤ ‖v₁ (z₀ + s * ê)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (v₁ (z₀ + s * ê))
          rw [norm_one, norm_sub_rev] at this
          linarith
        have he : h (z₀ + s * ê) - 1 =
            (v₂ (z₀ + s * ê) - v₁ (z₀ + s * ê)) / v₁ (z₀ + s * ê) := by
          simp only [hh]; field_simp [hne _ hm]
        rw [he, norm_div, div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (v₂ (z₀ + s * ê) - v₁ (z₀ + s * ê))]
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun s hs => hb s hs⟩) ?_
      simpa using (hlim z₀ hz₀).norm.const_mul 2
    have ht' : Tendsto (fun s : ℝ => h (z₀ + s * ê) - 1) atTop (𝓝 (h z₀ - 1)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun s hs => by
        show h z₀ - 1 = h (z₀ + s * ê) - 1
        rw [hconst _ (hray z₀ hz₀ s hs).1]⟩)
    have := tendsto_nhds_unique ht' ht
    linear_combination this
  intro z hz
  have := hconst z hz
  rw [hc] at this
  simp only [hh] at this
  rw [div_eq_one_iff_eq (hne z hz)] at this
  exact this

end Azurite.DLMF
