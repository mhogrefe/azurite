/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9
public import Azurite.Texts.DLMF.Chapter12.Section3

@[expose] public section

/-!
# DLMF §12.3 Graphics: the modulus functions, Figures 12.3.5, 12.3.6

* `F(a, x)` and `G(a, x)` are even in `x` (`pcfF_even`): `(U, Ū)(a, −x)` is the image of `(U, Ū)(a, x)` under a reflection of the plane. For `a = −8`, as in the figures,
  `U(a, −x) = Ū(a, x)` (`pcfUbar_swap`: `a = 0, −2, −4, …`).
* For `a < ½`, `F(a, x)² = (2/π)Γ(½ − a)∫₀¹y^{−½−a}(1 − y²)^{−½}e^{½x²(1−y)/(1+y)}dy` (`pcfF_sq_eq_integral`; this is 12.12.4 with `y = e^{−2t}`). So `F` is strictly
  increasing in `|x|`, with its minimum at `x = 0` (`pcfF_strictMonoOn`).
* `(G²)′ = (¼x² + a)(F²)′` (`hasDerivAt_pcfFG_sq`). So for `a < 0`, `G` strictly decreases on the oscillatory interval `0 ≤ x ≤ 2√(−a)` and strictly increases for
  `x ≥ 2√(−a)`; at the turning point `G′ = 0`, the horizontal tangents at the ends of Figure 12.3.6 (`pcfG_strictAntiOn`, `pcfG_strictMonoOn`).

The integral formula is proved with the third-order equation `p‴ = (x² + 4a)p′ + xp` of products of two solutions: both sides satisfy it and agree to second order at `0`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Reflection -/

/-- `U(a, −x) = −sin(πa)U + cos(πa)Ū`, `Ū(a, −x) = cos(πa)U + sin(πa)Ū`, and `−U′(a, −x)`, `−Ū′(a, −x)` likewise. -/
theorem pcfUbar_reflection {a : ℝ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -n) (x : ℝ) :
    (pcfUr a (-x) = -Real.sin (π * a) * pcfUr a x + Real.cos (π * a) * pcfUbar a x ∧
      pcfUbar a (-x) = Real.cos (π * a) * pcfUr a x + Real.sin (π * a) * pcfUbar a x) ∧
    (-pcfUDr a (-x) = -Real.sin (π * a) * pcfUDr a x + Real.cos (π * a) * pcfUbarD a x ∧
      -pcfUbarD a (-x) = Real.cos (π * a) * pcfUDr a x + Real.sin (π * a) * pcfUbarD a x) := by
  have hG := Real.Gamma_ne_zero ha
  have hrefl : π * (Real.Gamma (1 / 2 + a))⁻¹ = Real.cos (π * a) * Real.Gamma (1 / 2 - a) := by
    have h := congrArg (·⁻¹) (Real.Gamma_mul_Gamma_one_sub (1 / 2 - a))
    rw [show 1 - (1 / 2 - a) = 1 / 2 + a by ring, show π * (1 / 2 - a) = π / 2 - π * a by ring, Real.sin_pi_div_two_sub] at h
    simp only [mul_inv, inv_div] at h
    have h2 : (Real.Gamma (1 / 2 + a))⁻¹ = Real.Gamma (1 / 2 - a) * (Real.cos (π * a) / π) := by rw [← h, mul_inv_cancel_left₀ hG]
    rw [h2]; field_simp
  have h1 (x : ℝ) : pcfUr a (-x) = -Real.sin (π * a) * pcfUr a x + Real.cos (π * a) * pcfUbar a x := by
    rw [(pcf_reflection_real a x).1, pcfUbar, div_eq_mul_inv, hrefl]; ring
  have h2 (x : ℝ) : pcfUbar a (-x) = Real.cos (π * a) * pcfUr a x + Real.sin (π * a) * pcfUbar a x := by
    rw [pcfUbar, (pcf_reflection_real a x).2, pcfUbar]
    generalize Real.Gamma (1 / 2 - a) = G at hG ⊢
    field_simp
  have dU (x : ℝ) := (hasDerivAt_pcf_real a x).1.1
  have dB (x : ℝ) := (hasDerivAt_pcfUbar a x).1
  refine ⟨⟨h1 x, h2 x⟩, ?_, ?_⟩
  · have d1 := (dU (-x)).scomp x (hasDerivAt_neg x)
    have d2 := (((dU x).const_mul (-Real.sin (π * a))).add ((dB x).const_mul (Real.cos (π * a)))).congr_of_eventuallyEq (Eventually.of_forall h1)
    have := d1.unique d2
    simpa using this
  · have d1 := (dB (-x)).scomp x (hasDerivAt_neg x)
    have d2 := (((dU x).const_mul (Real.cos (π * a))).add ((dB x).const_mul (Real.sin (π * a)))).congr_of_eventuallyEq (Eventually.of_forall h2)
    have := d1.unique d2
    simpa using this

/-- **Figures 12.3.5, 12.3.6**: `F(a, −x) = F(a, x)`, `G(a, −x) = G(a, x)`, `a ≠ ½, 3/2, …`. -/
theorem pcfF_even {a : ℝ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -n) (x : ℝ) : pcfF a (-x) = pcfF a x ∧ pcfG a (-x) = pcfG a x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pcfUbar_reflection ha x
  have hs := Real.sin_sq_add_cos_sq (π * a)
  constructor
  · rw [pcfF, pcfF, h1, h2]; congr 1; linear_combination (pcfUr a x ^ 2 + pcfUbar a x ^ 2) * hs
  · rw [pcfG, pcfG, ← neg_sq (pcfUDr a (-x)), ← neg_sq (pcfUbarD a (-x)), h3, h4]; congr 1; linear_combination (pcfUDr a x ^ 2 + pcfUbarD a x ^ 2) * hs

/-- **Figure 12.3.5**: `U(a, −x) = Ū(a, x)` for `a = 0, −2, −4, …`, in particular for `a = −8`. -/
theorem pcfUbar_swap (n : ℕ) (x : ℝ) : pcfUr (-(2 * n)) (-x) = pcfUbar (-(2 * n)) x := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := (pcfUbar_reflection (a := -(2 * n)) (lt_half_ne (by linarith)) x).1.1
  have hs : Real.sin (π * -(2 * n)) = 0 := by rw [show π * -(2 * (n : ℝ)) = -((2 * n : ℕ) * π) by push_cast; ring, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  have hc : Real.cos (π * -(2 * n)) = 1 := by rw [show π * -(2 * (n : ℝ)) = -(n * (2 * π)) by ring, Real.cos_neg, Real.cos_nat_mul_two_pi]
  rw [h, hs, hc]; ring

/-! ### The third-order equation -/

/-- `(F²)′ = 2(UU′ + ŪŪ′)`, `(G²)′ = (¼x² + a)(F²)′`. -/
theorem hasDerivAt_pcfFG_sq (a x : ℝ) : HasDerivAt (fun x => pcfF a x ^ 2) (2 * (pcfUr a x * pcfUDr a x + pcfUbar a x * pcfUbarD a x)) x ∧
    HasDerivAt (fun x => pcfG a x ^ 2) ((1 / 4 * x ^ 2 + a) * (2 * (pcfUr a x * pcfUDr a x + pcfUbar a x * pcfUbarD a x))) x := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hasDerivAt_pcf_real a x
  obtain ⟨h3, h4⟩ := hasDerivAt_pcfUbar a x
  constructor
  · refine (((h1.pow 2).add (h3.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun y => (pcfF_sq a y).1)).congr_deriv ?_
    push_cast; ring
  · refine (((h2.pow 2).add (h4.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun y => (pcfF_sq a y).2)).congr_deriv ?_
    push_cast; ring

/-- A solution of `r‴ = (x² + 4a)r′ + xr` with `r(0) = r′(0) = r″(0) = 0` vanishes. -/
theorem pcf_third_order_unique {a : ℝ} {r r₁ r₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt r (r₁ x) x) (h2 : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (h3 : ∀ x, HasDerivAt r₂ ((x ^ 2 + 4 * a) * r₁ x + x * r x) x) (z0 : r 0 = 0) (z1 : r₁ 0 = 0) (z2 : r₂ 0 = 0) (x₀ : ℝ) : r x₀ = 0 := by
  -- the solution `v` of 12.2.2 with `v(x₀) = 0`, `v′(x₀) = −√(2/π)`
  set v : ℝ → ℝ := fun x => pcfVr a x₀ * pcfUr a x - pcfUr a x₀ * pcfVr a x with hv
  set v₁ : ℝ → ℝ := fun x => pcfVr a x₀ * pcfUDr a x - pcfUr a x₀ * pcfVDr a x with hv₁
  have dv (x : ℝ) : HasDerivAt v (v₁ x) x := ((hasDerivAt_pcf_real a x).1.1.const_mul _).sub ((hasDerivAt_pcf_real a x).2.1.const_mul _)
  have dv₁ (x : ℝ) : HasDerivAt v₁ ((1 / 4 * x ^ 2 + a) * v x) x :=
    (((hasDerivAt_pcf_real a x).1.2.const_mul _).sub ((hasDerivAt_pcf_real a x).2.2.const_mul _)).congr_deriv (by simp only [hv]; ring)
  set J : ℝ → ℝ := fun x => r₂ x * v x ^ 2 - 2 * (r₁ x * (v x * v₁ x)) + 2 * (r x * v₁ x ^ 2) - 2 * ((1 / 4 * x ^ 2 + a) * (r x * v x ^ 2)) with hJ
  have dJ (x : ℝ) : HasDerivAt J 0 x := by
    have hq : HasDerivAt (fun x : ℝ => 1 / 4 * x ^ 2 + a) (x / 2) x := by
      refine (((hasDerivAt_pow 2 x).const_mul (1 / 4)).add_const a).congr_deriv ?_
      push_cast; ring
    have dv2 : HasDerivAt (fun x => v x ^ 2) (2 * (v x * v₁ x)) x := ((dv x).pow 2).congr_deriv (by push_cast; ring)
    have dv3 : HasDerivAt (fun x => v₁ x ^ 2) (2 * (v₁ x * ((1 / 4 * x ^ 2 + a) * v x))) x := ((dv₁ x).pow 2).congr_deriv (by push_cast; ring)
    refine (((((h3 x).mul dv2).sub (((h2 x).mul ((dv x).mul (dv₁ x))).const_mul 2)).add (((h1 x).mul dv3).const_mul 2)).sub
      ((hq.mul ((h1 x).mul dv2)).const_mul 2)).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  have hc := is_const_of_deriv_eq_zero (fun x => (dJ x).differentiableAt) (fun x => (dJ x).deriv) x₀ 0
  have hW := pcf_wronskian_real a x₀
  have hv0 : v x₀ = 0 := by simp only [hv]; ring
  have hv1 : v₁ x₀ = -√(2 / π) := by simp only [hv₁]; linarith
  simp only [hJ, z0, z1, z2, hv0, hv1] at hc
  have h2π : √(2 / π) ^ 2 ≠ 0 := (pow_pos (Real.sqrt_pos.2 (by positivity)) 2).ne'
  have h5 : r x₀ * √(2 / π) ^ 2 = 0 := by linear_combination hc / 2
  exact (mul_eq_zero.1 h5).resolve_right h2π

/-! ### The integrals -/

/-- `∫₀¹y^{σ−1}(1 − y²)^{−½}dy = √πΓ(½σ)/(2Γ(½σ + ½))`, `σ > 0`. -/
theorem integral_rpow_mul_one_sub_sq {σ : ℝ} (hσ : 0 < σ) : IntervalIntegrable (fun y : ℝ => y ^ (σ - 1) * (1 - y ^ 2) ^ (-(1 / 2) : ℝ)) volume 0 1 ∧
    ∫ y in (0 : ℝ)..1, y ^ (σ - 1) * (1 - y ^ 2) ^ (-(1 / 2) : ℝ) = √π * Real.Gamma (σ / 2) / (2 * Real.Gamma (σ / 2 + 1 / 2)) := by
  have hu : 0 < ((σ / 2 : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  have hv : 0 < ((1 / 2 : ℝ) : ℂ).re := by rw [ofReal_re]; norm_num
  set g : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun u => u ^ (σ / 2 - 1) * (1 - u) ^ (-(1 / 2) : ℝ) with hg
  have hcong : ∀ u ∈ Ioo (0 : ℝ) 1, (u : ℂ) ^ (((σ / 2 : ℝ) : ℂ) - 1) * (1 - (u : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - 1) = ((u ^ (σ / 2 - 1) * (1 - u) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) :=
    fun u hu => by
      rw [ofReal_mul, ofReal_cpow hu.1.le, ofReal_cpow (by linarith [hu.2])]; push_cast; congr 2; ring
  have hbi : IntegrableOn (fun u : ℝ => u ^ (σ / 2 - 1) * (1 - u) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have h := Complex.betaIntegral_convergent hu hv
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
    exact ((h.congr_fun hcong measurableSet_Ioo).re).congr_fun (fun u _ => ofReal_re _) measurableSet_Ioo
  have hbv : ∫ u in Ioo (0 : ℝ) 1, u ^ (σ / 2 - 1) * (1 - u) ^ (-(1 / 2) : ℝ) = Real.Gamma (σ / 2) * √π / Real.Gamma (σ / 2 + 1 / 2) := by
    have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcong,
      integral_complex_ofReal, ← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one_half_eq] at h
    have h' : Real.Gamma (σ / 2) * √π = Real.Gamma (σ / 2 + 1 / 2) * ∫ u in Ioo (0 : ℝ) 1, u ^ (σ / 2 - 1) * (1 - u) ^ (-(1 / 2) : ℝ) := by exact_mod_cast h
    have hG := (Real.Gamma_pos_of_pos (show 0 < σ / 2 + 1 / 2 by positivity)).ne'
    rw [h', mul_div_cancel_left₀ _ hG]
  have hgi : IntegrableOn g (Ioi 0) := by
    rw [hg, integrableOn_indicator_iff (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)).nullMeasurableSet, inter_eq_left.2 Ioo_subset_Ioi_self]; exact hbi
  have hgv : ∫ u in Ioi (0 : ℝ), g u = Real.Gamma (σ / 2) * √π / Real.Gamma (σ / 2 + 1 / 2) := by
    rw [← hbv, hg, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
  have hsubst : ∀ y ∈ Ioi (0 : ℝ), (2 * y ^ ((2 : ℝ) - 1)) • g (y ^ (2 : ℝ)) = 2 * (Ioo (0 : ℝ) 1).indicator (fun y => y ^ (σ - 1) * (1 - y ^ 2) ^ (-(1 / 2) : ℝ)) y := fun y hy => by
    have hy0 : (0 : ℝ) < y := hy
    rw [Real.rpow_two, smul_eq_mul, hg]
    by_cases h1 : y < 1
    · have m1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, h1⟩
      have m2 : y ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
      rw [indicator_of_mem m1, indicator_of_mem m2, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le, Real.rpow_natCast]
      have e : y ^ ((2 : ℝ) - 1) * y ^ (((2 : ℕ) : ℝ) * (σ / 2 - 1)) = y ^ (σ - 1) := by rw [← Real.rpow_add hy0]; congr 1; push_cast; ring
      rw [← e]; ring
    · have m1 : y ∉ Ioo (0 : ℝ) 1 := fun h => h1 h.2
      have m2 : y ^ 2 ∉ Ioo (0 : ℝ) 1 := fun h => h1 (by nlinarith [h.2])
      rw [indicator_of_notMem m1, indicator_of_notMem m2]; ring
  have hI := (integrableOn_Ioi_comp_rpow_iff g (two_ne_zero (α := ℝ))).2 hgi
  have hV := integral_comp_rpow_Ioi_of_pos (g := g) (two_pos (α := ℝ))
  rw [abs_of_pos (two_pos (α := ℝ))] at hI
  have hI2 := (hI.congr_fun hsubst measurableSet_Ioi).const_mul (1 / 2)
  rw [setIntegral_congr_fun measurableSet_Ioi hsubst, integral_const_mul, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self, hgv] at hV
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h : IntegrableOn ((Ioo (0 : ℝ) 1).indicator fun y => y ^ (σ - 1) * (1 - y ^ 2) ^ (-(1 / 2) : ℝ)) (Ioi 0) :=
      IntegrableOn.congr_fun hI2 (fun y _ => by ring) measurableSet_Ioi
    rwa [integrableOn_indicator_iff (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)).nullMeasurableSet, inter_eq_left.2 Ioo_subset_Ioi_self] at h
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hG := (Real.Gamma_pos_of_pos (show 0 < σ / 2 + 1 / 2 by positivity)).ne'
    generalize Real.Gamma (σ / 2 + 1 / 2) = G at hV hG ⊢
    field_simp at hV ⊢; linarith

/-- The weight `y^{s−1}(1 − y²)^{−½}`. -/
noncomputable def pcfW (s y : ℝ) : ℝ := y ^ (s - 1) * (1 - y ^ 2) ^ (-(1 / 2) : ℝ)
/-- `κ = (1 − y)/(1 + y)`, `0 ≤ y ≤ 1` (`= tanh t` for `y = e^{−2t}`). -/
noncomputable def pcfKap (y : ℝ) : ℝ := (1 - y) / (1 + |y|)
/-- `∫₀¹y^{s−1}(1 − y²)^{−½}φ(x, y)dy`. -/
noncomputable def pcfN (s : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, pcfW s y * φ x y

theorem continuous_pcfKap : Continuous pcfKap := Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity

theorem hasDerivAt_pcfN {s : ℝ} (hs : 0 < s) {φ φ' : ℝ → ℝ → ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (hφ' : Continuous fun p : ℝ × ℝ => φ' p.1 p.2)
    (hd : ∀ x y, HasDerivAt (fun x => φ x y) (φ' x y) x) (x : ℝ) : HasDerivAt (pcfN s φ) (pcfN s φ' x) x := by
  have hw : IntervalIntegrable (pcfW s) volume 0 1 := (integral_rpow_mul_one_sub_sq hs).1
  have hsec {φ : ℝ → ℝ → ℝ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (x : ℝ) : IntervalIntegrable (fun y => pcfW s y * φ x y) volume 0 1 :=
    hw.mul_continuousOn (hφ.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousOn
  obtain ⟨K, hK⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hφ'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x y => pcfW s y * φ x y) (F' := fun x y => pcfW s y * φ' x y)
    (bound := fun y => ‖pcfW s y‖ * K) (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun x => (hsec hφ x).aestronglyMeasurable_restrict_uIoc) (hsec hφ x)
    (hsec hφ' x).aestronglyMeasurable_restrict_uIoc (Eventually.of_forall fun y hy x' hx' => ?_) (hw.norm.mul_const K)
    (Eventually.of_forall fun y _ x' _ => (hd x' y).const_mul _)).2
  rw [uIoc_of_le zero_le_one] at hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK (x', y) ⟨Metric.ball_subset_closedBall hx', hy.1.le, hy.2⟩) (norm_nonneg _)

/-- `y^{s−1}`, `(1 − y)^{−½}`, `(1 + y)^{−½}` and their products with powers, `0 < y < 1`. -/
theorem pcfW_factor (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : pcfW s y = y ^ (s - 1) * (1 - y) ^ (-(1 / 2) : ℝ) * (1 + y) ^ (-(1 / 2) : ℝ) ∧
    y ^ s = y ^ (s - 1) * y ∧ (1 - y) ^ (1 / 2 : ℝ) = (1 - y) ^ (-(1 / 2) : ℝ) * (1 - y) := by
  have h1 : 0 < 1 - y := by linarith [hy.2]
  have h2 : 0 < 1 + y := by linarith [hy.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [pcfW, show 1 - y ^ 2 = (1 - y) * (1 + y) by ring, Real.mul_rpow h1.le h2.le]; ring
  · rw [← Real.rpow_add_one hy.1.ne']; congr 1; ring
  · rw [← Real.rpow_add_one h1.ne']; congr 1; norm_num

/-- `y^s(1 − y)^{½}(1 + y)^{−½}` and its derivative. -/
theorem hasDerivAt_pcfH (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun y : ℝ => y ^ s * (1 - y) ^ (1 / 2 : ℝ) * (1 + y) ^ (-(1 / 2) : ℝ))
    (pcfW s y * (s * (1 - y) - y / (1 + y))) y := by
  have h1 : 0 < 1 - y := by linarith [hy.2]
  have h2 : 0 < 1 + y := by linarith [hy.1]
  obtain ⟨e0, e1, e2⟩ := pcfW_factor s hy
  have d1 := Real.hasDerivAt_rpow_const (p := s) (Or.inl hy.1.ne')
  have d2 := ((hasDerivAt_id y).const_sub 1).rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1.ne')
  have d3 := ((hasDerivAt_id y).const_add 1).rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl h2.ne')
  refine ((d1.mul d2).mul d3).congr_deriv ?_
  have e3 : (1 + y) ^ (-(1 / 2) - 1 : ℝ) = (1 + y) ^ (-(1 / 2) : ℝ) / (1 + y) := Real.rpow_sub_one h2.ne' _
  simp only [id, Pi.mul_apply]
  rw [e0, e3, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, e1, e2]
  generalize y ^ (s - 1) = A
  generalize (1 - y) ^ (-(1 / 2) : ℝ) = B
  generalize (1 + y) ^ (-(1 / 2) : ℝ) = C
  field_simp; ring

/-- The kernels `e^{½κx²}` and its first three derivatives in `x`. -/
noncomputable def pcfK0 (x y : ℝ) : ℝ := Real.exp (pcfKap y * x ^ 2 / 2)
noncomputable def pcfK1 (x y : ℝ) : ℝ := pcfKap y * x * Real.exp (pcfKap y * x ^ 2 / 2)
noncomputable def pcfK2 (x y : ℝ) : ℝ := (pcfKap y + pcfKap y ^ 2 * x ^ 2) * Real.exp (pcfKap y * x ^ 2 / 2)
noncomputable def pcfK3 (x y : ℝ) : ℝ := (3 * pcfKap y ^ 2 * x + pcfKap y ^ 3 * x ^ 3) * Real.exp (pcfKap y * x ^ 2 / 2)

theorem continuous_pcfK : (Continuous fun p : ℝ × ℝ => pcfK0 p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => pcfK1 p.1 p.2) ∧ (Continuous fun p : ℝ × ℝ => pcfK2 p.1 p.2) ∧
    Continuous fun p : ℝ × ℝ => pcfK3 p.1 p.2 := by
  have := continuous_pcfKap
  unfold pcfK0 pcfK1 pcfK2 pcfK3
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

theorem hasDerivAt_pcfK (x y : ℝ) : HasDerivAt (fun x => pcfK0 x y) (pcfK1 x y) x ∧ HasDerivAt (fun x => pcfK1 x y) (pcfK2 x y) x ∧
    HasDerivAt (fun x => pcfK2 x y) (pcfK3 x y) x := by
  unfold pcfK0 pcfK1 pcfK2 pcfK3
  generalize pcfKap y = k
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := (hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)
  have h0 : HasDerivAt (fun x : ℝ => Real.exp (k * x ^ 2 / 2)) (k * x * Real.exp (k * x ^ 2 / 2)) x :=
    ((hs.const_mul k).div_const 2).exp.congr_deriv (by ring)
  have hx : HasDerivAt (fun x : ℝ => k * x) k x := ((hasDerivAt_id x).const_mul k).congr_deriv (mul_one k)
  have hq : HasDerivAt (fun x : ℝ => k + k ^ 2 * x ^ 2) (2 * k ^ 2 * x) x := ((hs.const_mul (k ^ 2)).const_add k).congr_deriv (by ring)
  exact ⟨h0, (hx.mul h0).congr_deriv (by ring), (hq.mul h0).congr_deriv (by ring)⟩

theorem intervalIntegrable_pcfW_mul {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable (fun y => pcfW s y * f y) volume 0 1 :=
  (show IntervalIntegrable (pcfW s) volume 0 1 from (integral_rpow_mul_one_sub_sq hs).1).mul_continuousOn hf.continuousOn

/-- The third-order equation for the integral: the integrand of `N‴ − (x² + 4a)N′ − xN` is `x d/dy(4y^s(1 − y)^{½}(1 + y)^{−3/2}e^{½κx²})`, `s = ½ − a`. -/
theorem pcfN_ode {s : ℝ} (hs : 0 < s) (x : ℝ) : pcfN s pcfK3 x = (x ^ 2 + 4 * (1 / 2 - s)) * pcfN s pcfK1 x + x * pcfN s pcfK0 x := by
  obtain ⟨c0, c1, -, c3⟩ := continuous_pcfK
  have sec {φ : ℝ → ℝ → ℝ} (h : Continuous fun p : ℝ × ℝ => φ p.1 p.2) : IntervalIntegrable (fun y => pcfW s y * φ x y) volume 0 1 :=
    intervalIntegrable_pcfW_mul hs (h.comp (by fun_prop : Continuous fun y : ℝ => (x, y)))
  have i0 := sec c0; have i1 := sec c1; have i3 := sec c3
  set H : ℝ → ℝ := fun y => 4 * x * (y ^ s * (1 - y) ^ (1 / 2 : ℝ) * (1 + y) ^ (-(1 / 2) : ℝ)) * ((1 + y)⁻¹ * Real.exp ((1 - y) / (1 + y) * x ^ 2 / 2)) with hH
  have hcont : ContinuousOn H (Icc 0 1) := fun y hy => by
    have h2 : 1 + y ≠ 0 := by linarith [hy.1]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (continuousAt_const.mul (((Real.continuousAt_rpow_const _ _ (Or.inr hs.le)).mul ?_).mul ?_)) (ContinuousAt.mul ?_ ?_))
    · exact ContinuousAt.rpow_const (by fun_prop) (Or.inr (by norm_num))
    · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl h2)
    · exact ContinuousAt.inv₀ (by fun_prop) h2
    · exact Real.continuous_exp.continuousAt.comp (((ContinuousAt.div (by fun_prop) (by fun_prop) h2).mul_const _).div_const _)
  have hder : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt H (pcfW s y * pcfK3 x y - (x ^ 2 + 4 * (1 / 2 - s)) * (pcfW s y * pcfK1 x y) - x * (pcfW s y * pcfK0 x y)) y := fun y hy => by
    have h2 : 1 + y ≠ 0 := by linarith [hy.1]
    have hk : pcfKap y = (1 - y) / (1 + y) := by rw [pcfKap, abs_of_pos hy.1]
    have dk : HasDerivAt (fun y : ℝ => (1 - y) / (1 + y)) (-2 / (1 + y) ^ 2) y := by
      refine (((hasDerivAt_id y).const_sub 1).div ((hasDerivAt_id y).const_add 1) h2).congr_deriv ?_
      simp only [id]; ring
    have dE : HasDerivAt (fun y : ℝ => Real.exp ((1 - y) / (1 + y) * x ^ 2 / 2)) (Real.exp ((1 - y) / (1 + y) * x ^ 2 / 2) * (-2 / (1 + y) ^ 2 * x ^ 2 / 2)) y :=
      ((dk.mul_const (x ^ 2)).div_const 2).exp
    have di : HasDerivAt (fun y : ℝ => (1 + y)⁻¹) (-1 / (1 + y) ^ 2) y := ((hasDerivAt_id y).const_add 1).inv h2
    refine (((hasDerivAt_pcfH s hy).const_mul (4 * x)).mul (di.mul dE)).congr_deriv ?_
    obtain ⟨e0, e1, e2⟩ := pcfW_factor s hy
    simp only [Pi.mul_apply]
    unfold pcfK0 pcfK1 pcfK3
    rw [hk, e0, e1, e2]
    generalize Real.exp ((1 - y) / (1 + y) * x ^ 2 / 2) = E
    generalize y ^ (s - 1) = A
    generalize (1 - y) ^ (-(1 / 2) : ℝ) = B
    generalize (1 + y) ^ (-(1 / 2) : ℝ) = C
    field_simp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder ((i3.sub (i1.const_mul _)).sub (i0.const_mul x))
  have h0 : H 0 = 0 := by simp only [hH]; rw [Real.zero_rpow hs.ne']; ring
  have h1 : H 1 = 0 := by simp only [hH]; rw [sub_self, Real.zero_rpow (by norm_num)]; ring
  rw [h0, h1, intervalIntegral.integral_sub (i3.sub (i1.const_mul _)) (i0.const_mul x), intervalIntegral.integral_sub i3 (i1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold pcfN; linarith

/-- Values at `x = 0`: `∫w = M₀`, `∫wκ = (1 − 2s)M₀ + 2sM₁`, `M_j = ∫y^jw`. -/
theorem pcfN_zero {s : ℝ} (hs : 0 < s) : pcfN s pcfK0 0 = √π * Real.Gamma (s / 2) / (2 * Real.Gamma (s / 2 + 1 / 2)) ∧ pcfN s pcfK1 0 = 0 ∧
    pcfN s pcfK2 0 = (1 - 2 * s) * (√π * Real.Gamma (s / 2) / (2 * Real.Gamma (s / 2 + 1 / 2))) + 2 * s * (√π * Real.Gamma (s / 2 + 1 / 2) / (2 * Real.Gamma (s / 2 + 1))) := by
  have m0 := (integral_rpow_mul_one_sub_sq hs).2
  have m1 := (integral_rpow_mul_one_sub_sq (show 0 < s + 1 by linarith)).2
  rw [show (s + 1) / 2 = s / 2 + 1 / 2 by ring, show s / 2 + 1 / 2 + 1 / 2 = s / 2 + 1 by ring, add_sub_cancel_right] at m1
  have iw : IntervalIntegrable (fun y => pcfW s y * 1) volume 0 1 := intervalIntegrable_pcfW_mul hs continuous_const
  have iy : IntervalIntegrable (fun y => pcfW s y * y) volume 0 1 := intervalIntegrable_pcfW_mul hs continuous_id
  have ik : IntervalIntegrable (fun y => pcfW s y * pcfKap y) volume 0 1 := intervalIntegrable_pcfW_mul hs continuous_pcfKap
  have v0 : ∫ y in (0 : ℝ)..1, pcfW s y * 1 = √π * Real.Gamma (s / 2) / (2 * Real.Gamma (s / 2 + 1 / 2)) := by simp only [mul_one]; exact m0
  have v1 : ∫ y in (0 : ℝ)..1, pcfW s y * y = √π * Real.Gamma (s / 2 + 1 / 2) / (2 * Real.Gamma (s / 2 + 1)) := by
    rw [← m1, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have : y ^ s = y ^ (s - 1) * y := by rw [← Real.rpow_add_one hy.1.ne']; congr 1; ring
    simp only [pcfW]; rw [this]; ring
  have hcont : ContinuousOn (fun y : ℝ => y ^ s * (1 - y) ^ (1 / 2 : ℝ) * (1 + y) ^ (-(1 / 2) : ℝ)) (Icc 0 1) := fun y hy => by
    refine ContinuousAt.continuousWithinAt (((Real.continuousAt_rpow_const _ _ (Or.inr hs.le)).mul ?_).mul ?_)
    · exact ContinuousAt.rpow_const (by fun_prop) (Or.inr (by norm_num))
    · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith [hy.1]))
  have hder : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y ^ s * (1 - y) ^ (1 / 2 : ℝ) * (1 + y) ^ (-(1 / 2) : ℝ))
      ((s - 1 / 2) * (pcfW s y * 1) - s * (pcfW s y * y) + 1 / 2 * (pcfW s y * pcfKap y)) y := fun y hy => by
    refine (hasDerivAt_pcfH s hy).congr_deriv ?_
    have h2 : 1 + y ≠ 0 := by linarith [hy.1]
    rw [pcfKap, abs_of_pos hy.1]; field_simp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder (((iw.const_mul _).sub (iy.const_mul s)).add (ik.const_mul _))
  rw [intervalIntegral.integral_add ((iw.const_mul _).sub (iy.const_mul s)) (ik.const_mul _), intervalIntegral.integral_sub (iw.const_mul _) (iy.const_mul s),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, v0, v1, sub_self,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.zero_rpow hs.ne'] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [← v0, pcfN]; simp [pcfK0]
  · simp [pcfN, pcfK1]
  · have e : pcfN s pcfK2 0 = ∫ y in (0 : ℝ)..1, pcfW s y * pcfKap y := by rw [pcfN]; simp [pcfK2]
    rw [e]; linarith

/-- **12.12.4**, real `x`, `y = e^{−2t}`: `F(a, x)² = (2/π)Γ(½ − a)∫₀¹y^{−½−a}(1 − y²)^{−½}e^{½x²(1−y)/(1+y)}dy`, `a < ½`. -/
theorem pcfF_sq_eq_integral {a : ℝ} (ha : a < 1 / 2) (x : ℝ) : pcfF a x ^ 2 = 2 / π * Real.Gamma (1 / 2 - a) * pcfN (1 / 2 - a) pcfK0 x := by
  have hs : 0 < 1 / 2 - a := by linarith
  have hπ := Real.pi_pos
  have hsπ : √π ^ 2 = π := Real.sq_sqrt hπ.le
  have hsπ0 : 0 < √π := Real.sqrt_pos.2 hπ
  set L := 2 / π * Real.Gamma (1 / 2 - a) with hL
  obtain ⟨c0, c1, c2, c3⟩ := continuous_pcfK
  have n0 := hasDerivAt_pcfN hs c0 c1 fun x y => (hasDerivAt_pcfK x y).1
  have n1 := hasDerivAt_pcfN hs c1 c2 fun x y => (hasDerivAt_pcfK x y).2.1
  have n2 := hasDerivAt_pcfN hs c2 c3 fun x y => (hasDerivAt_pcfK x y).2.2
  obtain ⟨z0, z1, z2⟩ := pcfN_zero hs
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := pcf_zero_polar ha
  have hq := Real.Gamma_pos_of_pos (show 0 < 1 / 4 - a / 2 by linarith)
  have hp := Real.Gamma_pos_of_pos (show 0 < 3 / 4 - a / 2 by linarith)
  have hcs := Real.sin_sq_add_cos_sq (π * (a / 2 + 1 / 4))
  have hdup : Real.Gamma (1 / 2 - a) * (2 ^ (a / 2 + 1 / 4) * 2 ^ (a / 2 + 1 / 4)) * √π = Real.Gamma (1 / 4 - a / 2) * Real.Gamma (3 / 4 - a / 2) := by
    have h := Real.Gamma_mul_Gamma_add_half (1 / 4 - a / 2)
    rw [show 1 / 4 - a / 2 + 1 / 2 = 3 / 4 - a / 2 by ring, show 2 * (1 / 4 - a / 2) = 1 / 2 - a by ring, show 1 - (1 / 2 - a) = a / 2 + 1 / 4 + (a / 2 + 1 / 4) by ring,
      Real.rpow_add two_pos] at h
    exact h.symm
  have hG1 : Real.Gamma ((1 / 2 - a) / 2 + 1) = (1 / 4 - a / 2) * Real.Gamma (1 / 4 - a / 2) := by
    rw [show (1 / 2 - a) / 2 + 1 = (1 / 4 - a / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hpw : (2 : ℝ) ^ (a / 2 + 1 / 4) * 2 ^ (a / 2 + 1 / 4) = 2 * (2 ^ (a / 2 - 1 / 4) * 2 ^ (a / 2 - 1 / 4)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, show a / 2 + 1 / 4 + (a / 2 + 1 / 4) = a / 2 - 1 / 4 + (a / 2 - 1 / 4) + 1 by ring,
      Real.rpow_add_one two_ne_zero]; ring
  rw [show (1 / 2 - a) / 2 = 1 / 4 - a / 2 by ring, show 1 / 4 - a / 2 + 1 / 2 = 3 / 4 - a / 2 by ring] at z0 z2
  rw [show (1 / 2 - a) / 2 = 1 / 4 - a / 2 by ring] at hG1
  rw [hG1] at z2
  have t1 : (0 : ℝ) < 2 ^ (a / 2 + 1 / 4) := by positivity
  have t2 : (0 : ℝ) < 2 ^ (a / 2 - 1 / 4) := by positivity
  have hF0 : pcfUr a 0 ^ 2 + pcfUbar a 0 ^ 2 = L * (√π * Real.Gamma (1 / 4 - a / 2) / (2 * Real.Gamma (3 / 4 - a / 2))) := by
    have e : pcfUr a 0 ^ 2 + pcfUbar a 0 ^ 2 = (√π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4))) ^ 2 := by
      rw [f1, f2]; linear_combination (√π * Real.Gamma (1 / 4 - a / 2) / (π * 2 ^ (a / 2 + 1 / 4))) ^ 2 * hcs
    have e2 : Real.Gamma (1 / 2 - a) = Real.Gamma (1 / 4 - a / 2) * Real.Gamma (3 / 4 - a / 2) / ((2 ^ (a / 2 + 1 / 4) * 2 ^ (a / 2 + 1 / 4)) * √π) := by
      rw [← hdup]; field_simp
    rw [e, hL, e2]
    generalize Real.Gamma (1 / 4 - a / 2) = u at hq ⊢
    generalize Real.Gamma (3 / 4 - a / 2) = v at hp ⊢
    field_simp; rw [hsπ]
  have hG0 : pcfUDr a 0 ^ 2 + pcfUbarD a 0 ^ 2 = L * ((1 / 2 - a) * (√π * Real.Gamma (3 / 4 - a / 2) / (2 * ((1 / 4 - a / 2) * Real.Gamma (1 / 4 - a / 2))))) := by
    have e : pcfUDr a 0 ^ 2 + pcfUbarD a 0 ^ 2 = (√π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4))) ^ 2 := by
      rw [f3, f4]; linear_combination (√π * Real.Gamma (3 / 4 - a / 2) / (π * 2 ^ (a / 2 - 1 / 4))) ^ 2 * hcs
    have e2 : Real.Gamma (1 / 2 - a) = Real.Gamma (1 / 4 - a / 2) * Real.Gamma (3 / 4 - a / 2) / (2 * (2 ^ (a / 2 - 1 / 4) * 2 ^ (a / 2 - 1 / 4)) * √π) := by
      rw [← hdup, hpw]; field_simp
    have ha4 : (1 / 2 - a) = 2 * (1 / 4 - a / 2) := by ring
    have hb : 0 < 1 / 4 - a / 2 := by linarith
    rw [e, hL, e2, ha4]
    generalize Real.Gamma (1 / 4 - a / 2) = u at hq ⊢
    generalize Real.Gamma (3 / 4 - a / 2) = v at hp ⊢
    generalize 1 / 4 - a / 2 = b at hb ⊢
    field_simp; rw [hsπ]
  -- the difference
  have hS (x : ℝ) : HasDerivAt (fun x => 2 * (pcfUr a x * pcfUDr a x + pcfUbar a x * pcfUbarD a x)) (2 * pcfG a x ^ 2 + 2 * (1 / 4 * x ^ 2 + a) * pcfF a x ^ 2) x := by
    obtain ⟨⟨h1, h2⟩, -⟩ := hasDerivAt_pcf_real a x
    obtain ⟨h3, h4⟩ := hasDerivAt_pcfUbar a x
    refine (((h1.mul h2).add (h3.mul h4)).const_mul 2).congr_deriv ?_
    rw [(pcfF_sq a x).1, (pcfF_sq a x).2]; ring
  have hT (x : ℝ) : HasDerivAt (fun x => 2 * pcfG a x ^ 2 + 2 * (1 / 4 * x ^ 2 + a) * pcfF a x ^ 2)
      ((x ^ 2 + 4 * a) * (2 * (pcfUr a x * pcfUDr a x + pcfUbar a x * pcfUbarD a x)) + x * pcfF a x ^ 2) x := by
    obtain ⟨g1, g2⟩ := hasDerivAt_pcfFG_sq a x
    have hq : HasDerivAt (fun x : ℝ => 2 * (1 / 4 * x ^ 2 + a)) x x := by
      refine ((((hasDerivAt_pow 2 x).const_mul (1 / 4)).add_const a).const_mul 2).congr_deriv ?_
      push_cast; ring
    exact ((g2.const_mul 2).add (hq.mul g1)).congr_deriv (by ring)
  have key := pcf_third_order_unique (a := a) (r := fun x => pcfF a x ^ 2 - L * pcfN (1 / 2 - a) pcfK0 x)
    (r₁ := fun x => 2 * (pcfUr a x * pcfUDr a x + pcfUbar a x * pcfUbarD a x) - L * pcfN (1 / 2 - a) pcfK1 x)
    (r₂ := fun x => 2 * pcfG a x ^ 2 + 2 * (1 / 4 * x ^ 2 + a) * pcfF a x ^ 2 - L * pcfN (1 / 2 - a) pcfK2 x)
    (fun x => (hasDerivAt_pcfFG_sq a x).1.sub ((n0 x).const_mul L)) (fun x => (hS x).sub ((n1 x).const_mul L))
    (fun x => ((hT x).sub ((n2 x).const_mul L)).congr_deriv (by rw [pcfN_ode hs x]; ring)) ?_ ?_ ?_ x
  · linarith
  · rw [(pcfF_sq a 0).1, z0, hF0, sub_self]
  · rw [z1, f1, f2, f3, f4]; ring
  · rw [(pcfF_sq a 0).1, (pcfF_sq a 0).2, z2, hF0, hG0]; ring

/-! ### Monotonicity -/

/-- `(F²)′ > 0`, `x > 0`, `a < ½`. -/
theorem pcfF_sq_deriv_pos {a : ℝ} (ha : a < 1 / 2) {x : ℝ} (hx : 0 < x) : 0 < 2 * (pcfUr a x * pcfUDr a x + pcfUbar a x * pcfUbarD a x) := by
  have hs : 0 < 1 / 2 - a := by linarith
  have hG := Real.Gamma_pos_of_pos hs
  obtain ⟨c0, c1, -, -⟩ := continuous_pcfK
  have h := ((hasDerivAt_pcfN hs c0 c1 fun x y => (hasDerivAt_pcfK x y).1) x).const_mul (2 / π * Real.Gamma (1 / 2 - a))
  have h2 := (hasDerivAt_pcfFG_sq a x).1.unique (h.congr_of_eventuallyEq (Eventually.of_forall (pcfF_sq_eq_integral ha)))
  rw [h2]
  refine mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_pcfW_mul hs (c1.comp (by fun_prop : Continuous fun y : ℝ => (x, y)))) (fun y hy => ?_) one_pos)
  have h3 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h4 : 0 < pcfKap y := div_pos (by linarith [hy.2]) (by positivity)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hy.1 _) (Real.rpow_pos_of_pos h3 _)) (by unfold pcfK1; positivity)

/-- **Figure 12.3.5**: `F(a, ·)` is strictly increasing on `[0, ∞)`, `a < ½`; with `pcfF_even` its only minimum is at `x = 0`. -/
theorem pcfF_strictMonoOn {a : ℝ} (ha : a < 1 / 2) : StrictMonoOn (pcfF a) (Ici 0) := by
  have h : StrictMonoOn (fun x => pcfF a x ^ 2) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun y _ => (hasDerivAt_pcfFG_sq a y).1.continuousAt.continuousWithinAt) fun y hy => by
      rw [interior_Ici] at hy
      rw [(hasDerivAt_pcfFG_sq a y).1.deriv]; exact pcfF_sq_deriv_pos ha hy
  exact fun x hx y hy hxy => lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (h hx hy hxy)

/-- **Figure 12.3.6**: `G(a, ·)` is strictly decreasing on `[0, 2√(−a)]`, `a < 0`. -/
theorem pcfG_strictAntiOn {a : ℝ} (ha : a < 0) : StrictAntiOn (pcfG a) (Icc 0 (2 * √(-a))) := by
  have h : StrictAntiOn (fun x => pcfG a x ^ 2) (Icc 0 (2 * √(-a))) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y _ => (hasDerivAt_pcfFG_sq a y).2.continuousAt.continuousWithinAt) fun y hy => by
      rw [interior_Icc] at hy
      rw [(hasDerivAt_pcfFG_sq a y).2.deriv]
      refine mul_neg_of_neg_of_pos ?_ (pcfF_sq_deriv_pos (by linarith) hy.1)
      have := pow_lt_pow_left₀ hy.2 hy.1.le two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by linarith)] at this; linarith
  exact fun x hx y hy hxy => lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (h hx hy hxy)

/-- `G(a, ·)` is strictly increasing on `[2√(−a), ∞)` (on `[0, ∞)` for `0 ≤ a < ½`), and `G′ = 0` at the turning point `x = 2√(−a)`, `a ≤ 0`. -/
theorem pcfG_strictMonoOn {a : ℝ} (ha : a < 1 / 2) : StrictMonoOn (pcfG a) (Ici (2 * √(-a))) ∧ (a ≤ 0 → HasDerivAt (pcfG a) 0 (2 * √(-a))) := by
  have h0 : 0 ≤ 2 * √(-a) := by positivity
  have h : StrictMonoOn (fun x => pcfG a x ^ 2) (Ici (2 * √(-a))) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ => (hasDerivAt_pcfFG_sq a y).2.continuousAt.continuousWithinAt) fun y hy => by
      rw [interior_Ici] at hy
      have hy0 : 0 < y := h0.trans_lt hy
      rw [(hasDerivAt_pcfFG_sq a y).2.deriv]
      refine mul_pos ?_ (pcfF_sq_deriv_pos ha hy0)
      have h1 := pow_lt_pow_left₀ hy h0 two_ne_zero
      rw [mul_pow] at h1
      have h2 : -a ≤ √(-a) ^ 2 := by
        rcases le_total 0 (-a) with h | h
        · rw [Real.sq_sqrt h]
        · exact h.trans (sq_nonneg _)
      linarith
  refine ⟨fun x hx y hy hxy => lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (h hx hy hxy), fun h1 => ?_⟩
  have hpos := (pcfF_pos (lt_half_ne ha) (2 * √(-a))).2
  have hd := (hasDerivAt_pcfFG_sq a (2 * √(-a))).2.sqrt (pow_pos hpos 2).ne'
  have e : (1 / 4 * (2 * √(-a)) ^ 2 + a) = 0 := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [e, zero_mul, zero_div] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x => (Real.sqrt_sq (Real.sqrt_nonneg _)).symm)

end Azurite.DLMF
