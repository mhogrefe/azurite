/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Real

@[expose] public section

/-!
# DLMF §10.17(iv): error bounds for complex argument and order

Olver (1997b, Ch. 7, §13): `u(t) = √(πt/2) e^{−iω} H⁽¹⁾_ν(t)` satisfies
`u″ + 2iu′ − (ν² − ¼)u/t² = 0`, and the remainder `R = u − ∑_{k<ℓ} i^k a_k t^{−k}` satisfies the same
equation with forcing `−2iℓ i^ℓ a_ℓ t^{−ℓ−1}`. Along a path from `z` on which `ℑt` is nondecreasing,
variation of parameters gives `R(z) = ∫ K(z, t) φ(t) dt` with `K = (e^{2i(t−z)} − 1)/(2i)`,
`|K| ≤ 1` (`path_volterra`), and a backward Gronwall inequality (`backward_gronwall`) gives 10.17.14.

Paths are written in the logarithmic variable `w` (`t = eʷ`), so that they may wind around the
origin (`ph t = ℑw`); a path is a `C¹` map `ℝ → ℂ`, of which only `s ≥ 0` is used.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Variation of parameters along a path -/

/-- Along a `C¹` path `τ` with nondecreasing `ℑτ`, if `r′ = pτ′`, `p′ = (−2ip + φ)τ′` and
`r, p → 0`, then `|r(a)| ≤ ∫_a^∞ |q||τ′|`. -/
theorem path_volterra (a : ℝ) {τ τ' r p q : ℝ → ℂ}
    (hτ : ∀ s, HasDerivAt τ (τ' s) s) (hτ' : Continuous τ')
    (hr : ∀ s, HasDerivAt r (p s * τ' s) s)
    (hp : ∀ s, HasDerivAt p ((-2 * I * p s + q s) * τ' s) s)
    (hq : Continuous q)
    (hmono : MonotoneOn (fun s => (τ s).im) (Ici a))
    (hr0 : Tendsto r atTop (𝓝 0)) (hp0 : Tendsto p atTop (𝓝 0))
    (hint : IntegrableOn (fun s => q s * τ' s) (Ioi a)) :
    ‖r a‖ ≤ ∫ s in Ioi a, ‖q s * τ' s‖ := by
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun s => (hτ s).continuousAt
  set f : ℝ → ℂ := fun s => q s * τ' s with hf_def
  have hfc : Continuous f := hq.mul hτ'
  set E : ℝ → ℂ := fun s => cexp (2 * I * τ s) with hE_def
  have hEc : Continuous E := Complex.continuous_exp.comp (continuous_const.mul hτc)
  have hnE : ∀ s, ‖E s‖ = Real.exp (-2 * (τ s).im) := fun s => by
    simp only [E, Complex.norm_exp]; congr 1; simp [mul_re]
  have hE0 : ∀ s, E s ≠ 0 := fun s => Complex.exp_ne_zero _
  have hEle : ∀ s, a ≤ s → ‖E s‖ ≤ Real.exp (-2 * (τ a).im) := fun s hs => by
    rw [hnE]; exact Real.exp_le_exp.2 (by nlinarith [hmono ((mem_Ici.2 le_rfl)) hs hs])
  set g : ℝ → ℂ := fun s => f s * E s with hg_def
  have hgc : Continuous g := hfc.mul hEc
  have hgint : IntegrableOn g (Ioi a) := by
    refine (hint.norm.const_mul (Real.exp (-2 * (τ a).im))).mono' hgc.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hEle s (le_of_lt hs)) (norm_nonneg _)
  -- primitives
  set Φ : ℝ → ℂ := fun s => (∫ σ in Ioi a, g σ) - ∫ σ in a..s, g σ
  set Ψ : ℝ → ℂ := fun s => (∫ σ in Ioi a, f σ) - ∫ σ in a..s, f σ
  have hΦ : ∀ s, HasDerivAt Φ (-g s) s := fun s => by
    simpa using (hgc.integral_hasStrictDerivAt a s).hasDerivAt.const_sub (∫ σ in Ioi a, g σ)
  have hΨ : ∀ s, HasDerivAt Ψ (-f s) s := fun s => by
    simpa using (hfc.integral_hasStrictDerivAt a s).hasDerivAt.const_sub (∫ σ in Ioi a, f σ)
  have hΦ0 : Tendsto Φ atTop (𝓝 0) := by
    have := (intervalIntegral_tendsto_integral_Ioi a hgint tendsto_id).const_sub
      (∫ σ in Ioi a, g σ)
    simpa using this
  have hΨ0 : Tendsto Ψ atTop (𝓝 0) := by
    have := (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).const_sub
      (∫ σ in Ioi a, f σ)
    simpa using this
  -- `p E = −Φ` on `[0, ∞)`
  have hpE : ∀ s, HasDerivAt (fun s => p s * E s) (g s) s := fun s => by
    have hEd : HasDerivAt E (2 * I * τ' s * E s) s := by
      have := ((hτ s).const_mul (2 * I)).cexp
      simpa [E, mul_comm, mul_left_comm, mul_assoc] using this
    convert (hp s).mul hEd using 1
    simp only [g, f]; ring
  have hA : ∀ s, a ≤ s → p s * E s = -Φ s := by
    intro s hs
    have hX : ∀ X, ∫ σ in s..X, g σ = p X * E X - p s * E s := fun X =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hpE x)
        (hgc.intervalIntegrable _ _)
    have h1 : Tendsto (fun X => p X * E X - p s * E s) atTop (𝓝 (0 - p s * E s)) := by
      refine Tendsto.sub_const ?_ _
      have hb : ∀ᶠ X in atTop, ‖E X‖ ≤ Real.exp (-2 * (τ a).im) :=
        eventually_atTop.2 ⟨a, fun X hX => hEle X hX⟩
      have hl := hp0.norm.mul_const (Real.exp (-2 * (τ a).im))
      rw [norm_zero, zero_mul] at hl
      refine squeeze_zero_norm' ?_ hl
      filter_upwards [hb] with X hX
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
    have h2 : Tendsto (fun X => ∫ σ in s..X, g σ) atTop (𝓝 (Φ s)) := by
      have := (intervalIntegral_tendsto_integral_Ioi a hgint tendsto_id).sub_const
        (∫ σ in a..s, g σ)
      refine this.congr fun X => ?_
      simp only [id]
      rw [intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)]
    have := tendsto_nhds_unique (h2.congr hX) h1
    rw [this]; ring
  -- `r = G`
  set G : ℝ → ℂ := fun s => ((E s)⁻¹ * Φ s - Ψ s) / (2 * I)
  have hG : ∀ s, HasDerivAt G (-(τ' s) * ((E s)⁻¹ * Φ s)) s := fun s => by
    have hEi : HasDerivAt (fun s => (E s)⁻¹) (-(2 * I * τ' s) * (E s)⁻¹) s := by
      have := ((hτ s).const_mul (-(2 * I))).cexp
      have heq : (fun s => (E s)⁻¹) = fun s => cexp (-(2 * I) * τ s) := by
        ext u; simp only [E, ← Complex.exp_neg]; ring_nf
      rw [heq]
      convert this using 1
      simp only [E, ← Complex.exp_neg]; ring_nf
    convert ((hEi.mul (hΦ s)).sub (hΨ s)).div_const (2 * I) using 1
    have hEs := hE0 s
    simp only [g]
    field_simp
    ring_nf
  have hH : ∀ X, a ≤ X → r X - G X = r a - G a := by
    intro X hX
    refine constant_of_has_deriv_right_zero (f := fun s => r s - G s)
      (fun s _ => ((hr s).continuousAt.sub (hG s).continuousAt).continuousWithinAt)
      (fun s hs => ?_) X ⟨hX, le_rfl⟩
    have := ((hr s).sub (hG s)).hasDerivWithinAt (s := Ici s)
    convert this using 1
    have := hA s hs.1
    have hEs := hE0 s
    rw [show (E s)⁻¹ * Φ s = -p s by rw [show Φ s = -(p s * E s) by rw [this]; ring]; field_simp]
    ring
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => (E s)⁻¹ * Φ s) atTop (𝓝 0) := by
      have : ∀ᶠ s in atTop, (E s)⁻¹ * Φ s = -p s := eventually_atTop.2 ⟨a, fun s hs => by
        have := hA s hs; have hEs := hE0 s
        rw [show Φ s = -(p s * E s) by rw [this]; ring]; field_simp⟩
      rw [show (0 : ℂ) = -0 by simp]
      exact (hp0.neg).congr' (this.mono fun s hs => hs.symm)
    simpa using (h1.sub hΨ0).div_const (2 * I)
  have hr0G : r a = G a := by
    have hlim : Tendsto (fun X => r X - G X) atTop (𝓝 (r a - G a)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨a, fun X hX => (hH X hX).symm⟩)
    have := tendsto_nhds_unique hlim (by simpa using hr0.sub hGlim)
    exact sub_eq_zero.1 this
  -- the bound
  rw [hr0G]
  have hG0 : G a = ∫ σ in Ioi a, f σ * ((E a)⁻¹ * E σ - 1) / (2 * I) := by
    simp only [G, Φ, Ψ, intervalIntegral.integral_same, sub_zero]
    rw [integral_div, ← integral_const_mul]
    have hfi : IntegrableOn (fun σ => (E a)⁻¹ * g σ) (Ioi a) := hgint.const_mul _
    rw [← integral_sub hfi hint]
    congr 1; congr 1; ext σ; simp only [g]; ring
  rw [hG0]
  refine norm_integral_le_of_norm_le (hint.norm) ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun σ hσ => ?_))
  have hk : ‖(E a)⁻¹ * E σ‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hnE, hnE, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith [hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt hσ)) (le_of_lt hσ)])
  rw [norm_div, norm_mul, show ‖(2 : ℂ) * I‖ = 2 by simp]
  have : ‖(E a)⁻¹ * E σ - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp only [norm_one]; linarith)
  calc ‖f σ‖ * ‖(E a)⁻¹ * E σ - 1‖ / 2 ≤ ‖f σ‖ * 2 / 2 := by gcongr
    _ = ‖f σ‖ := by ring


/-- **Backward Gronwall inequality** on `[0, ∞)`: if `m ≤ A + ∫_s^∞ k m` with `k ≥ 0` integrable and
`m ≥ 0` bounded, then `m(0) ≤ A exp(∫_0^∞ k)`. -/
theorem backward_gronwall {m k : ℝ → ℝ} {A : ℝ} (hm : Continuous m) (hk : Continuous k)
    (hk0 : ∀ s, 0 ≤ k s) (hm0 : ∀ s, 0 ≤ m s) (hkint : IntegrableOn k (Ioi 0)) {B : ℝ} (hmB : ∀ s, 0 ≤ s → m s ≤ B)
    (h : ∀ s, 0 ≤ s → m s ≤ A + ∫ σ in Ioi s, k σ * m σ) :
    m 0 ≤ A * Real.exp (∫ σ in Ioi 0, k σ) := by
  have hkmc : Continuous fun s => k s * m s := hk.mul hm
  have hkm : IntegrableOn (fun s => k s * m s) (Ioi 0) := by
    refine (hkint.mul_const B).mono' hkmc.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 s) (hm0 s))]
    exact mul_le_mul_of_nonneg_left (hmB s (le_of_lt hs)) (hk0 s)
  set Φ : ℝ → ℝ := fun s => (∫ σ in Ioi 0, k σ * m σ) - ∫ σ in (0 : ℝ)..s, k σ * m σ
  set K : ℝ → ℝ := fun s => (∫ σ in Ioi 0, k σ) - ∫ σ in (0 : ℝ)..s, k σ
  have hΦ : ∀ s, HasDerivAt Φ (-(k s * m s)) s := fun s => by
    simpa using (hkmc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub (∫ σ in Ioi 0, k σ * m σ)
  have hK : ∀ s, HasDerivAt K (-k s) s := fun s => by
    simpa using (hk.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub (∫ σ in Ioi 0, k σ)
  have hΦeq : ∀ s, 0 ≤ s → Φ s = ∫ σ in Ioi s, k σ * m σ := fun s hs => by
    simp only [Φ]; rw [← intervalIntegral.integral_Ioi_sub_Ioi hkm hs]; ring
  set H : ℝ → ℝ := fun s => (A + Φ s) * Real.exp (-K s)
  have hH : ∀ s, HasDerivAt H (k s * Real.exp (-K s) * (A + Φ s - m s)) s := fun s => by
    have := ((hΦ s).const_add A).mul (hK s).neg.exp
    convert this using 1; simp only [Pi.neg_apply]; ring
  have hmono : MonotoneOn H (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hH s).continuousAt.continuousWithinAt)
      (fun s _ => (hH s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hH s).deriv]
    have := h s (le_of_lt hs)
    rw [← hΦeq s (le_of_lt hs)] at this
    exact mul_nonneg (mul_nonneg (hk0 s) (Real.exp_pos _).le) (by linarith)
  have hlim : Tendsto H atTop (𝓝 ((A + 0) * Real.exp (-0))) := by
    have hΦ0 : Tendsto Φ atTop (𝓝 0) := by
      have := (intervalIntegral_tendsto_integral_Ioi 0 hkm tendsto_id).const_sub
        (∫ σ in Ioi 0, k σ * m σ)
      simpa using this
    have hK0 : Tendsto K atTop (𝓝 0) := by
      have := (intervalIntegral_tendsto_integral_Ioi 0 hkint tendsto_id).const_sub (∫ σ in Ioi 0, k σ)
      simpa using this
    exact (hΦ0.const_add A).mul (Real.continuous_exp.continuousAt.tendsto.comp hK0.neg)
  have hH0 : H 0 ≤ A := by
    have := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun X hX =>
      hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hX) hX⟩)
    simpa using this
  have hm00 := h 0 le_rfl
  simp only [H, K, intervalIntegral.integral_same, sub_zero] at hH0
  rw [hΦeq 0 le_rfl] at hH0
  have he := Real.exp_pos (∫ σ in Ioi 0, k σ)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he] at hH0
  linarith


theorem exists_bound_of_tendsto_zero {r : ℝ → ℂ} (hr : Continuous r) (h0 : Tendsto r atTop (𝓝 0)) :
    ∃ B, ∀ s, 0 ≤ s → ‖r s‖ ≤ B := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((h0.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
    hr.continuousOn
  refine ⟨max C 1, fun s hs => ?_⟩
  rcases le_or_gt s X with h | h
  · exact (hC s ⟨hs, h⟩).trans (le_max_left _ _)
  · exact (hX s h.le).le.trans (le_max_right _ _)

theorem exists_lower_of_tendsto_atTop {f : ℝ → ℝ} (hf : Continuous f) (h : Tendsto f atTop atTop) :
    ∃ L, ∀ s, 0 ≤ s → L ≤ f s := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.eventually_ge_atTop 0)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨min (-C) 0, fun s hs => ?_⟩
  rcases le_or_gt s X with h' | h'
  · have := hC s ⟨hs, h'⟩; rw [Real.norm_eq_abs] at this
    exact (min_le_left _ _).trans (by linarith [neg_abs_le (f s)])
  · exact (min_le_right _ _).trans (hX s h'.le)

/-! ### Olver's theorem for `R″ − R′ + 2ieʷR′ − cR = −2iℓβ e^{(1−ℓ)w}` -/

/-- Olver's bound along a path `w = γ(s)` (`t = e^{γ(s)}`, `ℑt` nondecreasing) for a solution of
`R_{ww} − R_w + 2ieʷR_w − cR = −2iℓβe^{(1−ℓ)w}` that tends to `0` with `e^{−w}R_w` along the path:
`|R(γ(0))| ≤ 2|β| V_ℓ exp(|c| V_1)`, `V_m = ∫₀^∞ m e^{−mℜγ}|γ′|`. -/
theorem olver_bound_of_ode {R R1 : ℂ → ℂ} {c β : ℂ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ v, HasDerivAt R (R1 v) v)
    (hR1 : ∀ v, HasDerivAt R1
      (R1 v - 2 * I * cexp v * R1 v + c * R v - 2 * I * ℓ * β * cexp ((1 - ℓ) * v)) v)
    {γ γ' : ℝ → ℂ} (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hγ' : Continuous γ')
    (hmono : MonotoneOn (fun s => (cexp (γ s)).im) (Ici 0))
    (hre : Tendsto (fun s => (γ s).re) atTop atTop)
    (hV1 : IntegrableOn (fun s => Real.exp (-(γ s).re) * ‖γ' s‖) (Ioi 0))
    (hRlim : Tendsto (fun s => R (γ s)) atTop (𝓝 0))
    (hR1lim : Tendsto (fun s => cexp (-γ s) * R1 (γ s)) atTop (𝓝 0)) :
    ‖R (γ 0)‖ ≤ 2 * ‖β‖ * (∫ s in Ioi 0, ℓ * Real.exp (-(ℓ * (γ s).re)) * ‖γ' s‖) *
      Real.exp (‖c‖ * ∫ s in Ioi 0, Real.exp (-(γ s).re) * ‖γ' s‖) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun v => (hR v).continuousAt
  have hR1c : Continuous R1 := continuous_iff_continuousAt.2 fun v => (hR1 v).continuousAt
  set τ : ℝ → ℂ := fun s => cexp (γ s)
  set τ' : ℝ → ℂ := fun s => cexp (γ s) * γ' s
  set r : ℝ → ℂ := fun s => R (γ s)
  set p : ℝ → ℂ := fun s => cexp (-γ s) * R1 (γ s)
  set q : ℝ → ℂ := fun s => c * R (γ s) * cexp (-(2 * γ s)) -
    2 * I * ℓ * β * cexp (-((ℓ + 1) * γ s))
  have hrc : Continuous r := hRc.comp hγc
  have hqc : Continuous q := by simp only [q]; fun_prop
  have hτ : ∀ s, HasDerivAt τ (τ' s) s := fun s => (hγ s).cexp.congr_deriv (by simp [τ'])
  have hτ'c : Continuous τ' := (Complex.continuous_exp.comp hγc).mul hγ'
  have hr : ∀ s, HasDerivAt r (p s * τ' s) s := fun s => by
    refine ((hR (γ s)).comp s (hγ s)).congr_deriv ?_
    simp only [p, τ']
    rw [show cexp (-γ s) * R1 (γ s) * (cexp (γ s) * γ' s) =
      (cexp (-γ s) * cexp (γ s)) * R1 (γ s) * γ' s by ring, ← Complex.exp_add]
    simp
  have hp : ∀ s, HasDerivAt p ((-2 * I * p s + q s) * τ' s) s := fun s => by
    have h1 := ((hγ s).neg.cexp).mul ((hR1 (γ s)).comp s (hγ s))
    refine h1.congr_deriv ?_
    simp only [p, q, τ']
    have e1 : cexp (-γ s) * cexp (γ s) = 1 := by rw [← Complex.exp_add]; simp
    have e2 : cexp (-(2 * γ s)) * cexp (γ s) = cexp (-γ s) := by
      rw [← Complex.exp_add]; ring_nf
    have e3 : cexp (-((ℓ + 1) * γ s)) * cexp (γ s) = cexp (-γ s) * cexp ((1 - ℓ) * γ s) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
    simp only [Pi.neg_apply, Function.comp_apply]
    linear_combination (-(γ' s) * c * R (γ s)) * e2 + (2 * I * ℓ * β * γ' s) * e3
  -- bounds
  have hγre : Continuous fun s => (γ s).re := continuous_re.comp hγc
  obtain ⟨L, hL⟩ := exists_lower_of_tendsto_atTop hγre hre
  obtain ⟨B, hB⟩ := exists_bound_of_tendsto_zero hrc hRlim
  set k : ℝ → ℝ := fun s => ‖c‖ * (Real.exp (-(γ s).re) * ‖γ' s‖)
  set V : ℝ → ℝ := fun s => ℓ * Real.exp (-(ℓ * (γ s).re)) * ‖γ' s‖
  set f : ℝ → ℝ := fun s => 2 * ‖β‖ * V s
  have hkc : Continuous k := by simp only [k]; fun_prop
  have hVc : Continuous V := by simp only [V]; fun_prop
  have hfc : Continuous f := continuous_const.mul hVc
  have hk0 : ∀ s, 0 ≤ k s := fun s => by simp only [k]; positivity
  have hf0 : ∀ s, 0 ≤ f s := fun s => by simp only [f, V]; positivity
  have hkint : IntegrableOn k (Ioi 0) := hV1.const_mul _
  have hVint : IntegrableOn V (Ioi 0) := by
    refine (hV1.const_mul (ℓ * Real.exp (-((ℓ - 1) * L)))).mono' hVc.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have hLs := hL s (le_of_lt hs)
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    simp only [V, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have : Real.exp (-(ℓ * (γ s).re)) ≤ Real.exp (-((ℓ - 1) * L)) * Real.exp (-(γ s).re) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    calc (ℓ : ℝ) * Real.exp (-(ℓ * (γ s).re)) * ‖γ' s‖
        ≤ ℓ * (Real.exp (-((ℓ - 1) * L)) * Real.exp (-(γ s).re)) * ‖γ' s‖ := by gcongr
      _ = _ := by ring
  have hfint : IntegrableOn f (Ioi 0) := hVint.const_mul _
  have hqτ : ∀ s, ‖q s * τ' s‖ ≤ k s * ‖r s‖ + f s := fun s => by
    have e2 : cexp (-(2 * γ s)) * cexp (γ s) = cexp (-γ s) := by rw [← Complex.exp_add]; ring_nf
    have e3 : cexp (-((ℓ + 1) * γ s)) * cexp (γ s) = cexp (-(ℓ * γ s)) := by
      rw [← Complex.exp_add]; ring_nf
    have : q s * τ' s = c * R (γ s) * cexp (-γ s) * γ' s - 2 * I * ℓ * β * cexp (-(ℓ * γ s)) * γ' s := by
      simp only [q, τ']; linear_combination (c * R (γ s) * γ' s) * e2 - (2 * I * ℓ * β * γ' s) * e3
    rw [this]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    have n1 : ‖cexp (-γ s)‖ = Real.exp (-(γ s).re) := by rw [Complex.norm_exp]; simp
    have n2 : ‖cexp (-(ℓ * γ s))‖ = Real.exp (-(ℓ * (γ s).re)) := by rw [Complex.norm_exp]; simp
    simp only [norm_mul, n1, n2, k, f, V, r, norm_I, Complex.norm_natCast, Complex.norm_ofNat]
    ring
  have hm : ∀ s0, 0 ≤ s0 → ‖r s0‖ ≤ (∫ s in Ioi 0, f s) + ∫ s in Ioi s0, k s * ‖r s‖ := by
    intro s0 hs0
    have hsub : Ioi s0 ⊆ Ioi 0 := Ioi_subset_Ioi hs0
    have hbint : IntegrableOn (fun s => k s * B + f s) (Ioi s0) :=
      IntegrableOn.mono_set (f := fun s => k s * B + f s) ((hkint.mul_const B).add hfint) hsub
    have hkr : IntegrableOn (fun s => k s * ‖r s‖) (Ioi s0) := by
      refine (IntegrableOn.mono_set (f := fun s => k s * B) (hkint.mul_const B) hsub).mono' (hkc.mul hrc.norm).aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 s) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hB s (hs0.trans (le_of_lt hs))) (hk0 s)
    have hqint : IntegrableOn (fun s => q s * τ' s) (Ioi s0) := by
      refine hbint.mono' (hqc.mul hτ'c).aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
      refine (hqτ s).trans ?_
      have := mul_le_mul_of_nonneg_left (hB s (hs0.trans (le_of_lt hs))) (hk0 s)
      linarith
    have hv := path_volterra s0 hτ hτ'c hr hp hqc (hmono.mono (Ici_subset_Ici.2 hs0)) hRlim
      hR1lim hqint
    refine hv.trans ?_
    calc ∫ s in Ioi s0, ‖q s * τ' s‖ ≤ ∫ s in Ioi s0, (k s * ‖r s‖ + f s) :=
          setIntegral_mono_on hqint.norm (hkr.add (hfint.mono_set hsub)) measurableSet_Ioi
            fun s _ => hqτ s
      _ = (∫ s in Ioi s0, k s * ‖r s‖) + ∫ s in Ioi s0, f s := integral_add hkr (hfint.mono_set hsub)
      _ ≤ (∫ s in Ioi s0, k s * ‖r s‖) + ∫ s in Ioi 0, f s := by
          exact add_le_add_right (setIntegral_mono_set hfint
            (Eventually.of_forall (by intro s; exact hf0 s)) (Eventually.of_forall hsub)) _
      _ = _ := by ring
  have hg := backward_gronwall (m := fun s => ‖r s‖) hrc.norm hkc hk0 (fun s => norm_nonneg _)
    hkint hB hm
  calc ‖R (γ 0)‖ = ‖r 0‖ := rfl
    _ ≤ _ := hg
    _ = _ := by
      simp only [f, k]
      rw [integral_const_mul, integral_const_mul]


/-! ### The differential equation of `√(πz/2) e^{−iω} H⁽¹⁾_ν` on the logarithmic surface -/

/-- Two entire functions of `w` agreeing on the strip `|ℑw| < π` agree everywhere. -/
theorem eq_of_strip {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ w : ℂ, -π < w.im → w.im < π → F w = G w) (w : ℂ) : F w = G w := by
  set U := {w : ℂ | -π < w.im ∧ w.im < π}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have h0 : (0 : ℂ) ∈ U := ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  exact (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hG.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ 0)
    (Filter.eventually_of_mem (hUo.mem_nhds h0) fun v hv => h v hv.1 hv.2) (mem_univ w)

/-- 10.6.1 on the logarithmic surface: `eʷ(H_ν + H_{ν+2}) = 2(ν+1)H_{ν+1}`. -/
theorem hankelH1L_rec (ν w : ℂ) :
    cexp w * (hankelH1L ν w + hankelH1L (ν + 1 + 1) w) = 2 * (ν + 1) * hankelH1L (ν + 1) w := by
  refine eq_of_strip (F := fun w => cexp w * (hankelH1L ν w + hankelH1L (ν + 1 + 1) w))
    (G := fun w => 2 * (ν + 1) * hankelH1L (ν + 1) w)
    (Complex.differentiable_exp.mul ((differentiable_hankelH1L ν).add (differentiable_hankelH1L _)))
    ((differentiable_const _).mul (differentiable_hankelH1L _)) (fun v h1 h2 => ?_) w
  rw [hankelH1L_strip h1 h2.le, hankelH1L_strip h1 h2.le, hankelH1L_strip h1 h2.le,
    hankelH1_eq_cyl, hankelH1_eq_cyl, hankelH1_eq_cyl]
  have hr := cylinderC_rec 1 I (ν + 1) (Complex.exp_ne_zero v)
  rw [show ν + 1 - 1 = ν by ring] at hr
  rw [hr]; field_simp [Complex.exp_ne_zero v]

/-- The prefactor `√(π/2) e^{w/2} e^{−iω(eʷ)}`. -/
noncomputable def hankE (ν w : ℂ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * cexp (w / 2) * cexp (-(I * hankelOmega ν (cexp w)))

theorem hasDerivAt_hankE (ν w : ℂ) : HasDerivAt (hankE ν) ((1 / 2 - I * cexp w) * hankE ν w) w := by
  have h1 : HasDerivAt (fun w : ℂ => cexp (w / 2)) (cexp (w / 2) * (1 / 2)) w :=
    ((hasDerivAt_id w).div_const 2).cexp.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ => cexp (-(I * hankelOmega ν (cexp w))))
      (cexp (-(I * hankelOmega ν (cexp w))) * (-(I * cexp w))) w := by
    have : HasDerivAt (fun w : ℂ => -(I * hankelOmega ν (cexp w))) (-(I * cexp w)) w := by
      simp only [hankelOmega]
      exact (((Complex.hasDerivAt_exp w).sub_const _).sub_const _ |>.const_mul I).neg
    exact this.cexp
  have := (h1.const_mul ((√(π / 2) : ℝ) : ℂ)).mul h2
  unfold hankE
  convert this using 1; ring

theorem hankNorm1L_eq_E (ν w : ℂ) : hankNorm1L ν w = hankE ν w * hankelH1L ν w := rfl

/-- `hankE (ν + 1) = i · hankE ν`. -/
theorem hankE_succ (ν w : ℂ) : hankE (ν + 1) w = I * hankE ν w := by
  unfold hankE
  rw [hankelOmega_succ, show -(I * (hankelOmega ν (cexp w) - π / 2)) =
    -(I * hankelOmega ν (cexp w)) + π / 2 * I by ring, Complex.exp_add, cexp_pi_div_two_mul_I]
  ring

/-- `∂_w` of `U = hankNorm1L ν`. -/
noncomputable def hankU1 (ν w : ℂ) : ℂ :=
  hankE ν w * ((1 / 2 + ν - I * cexp w) * hankelH1L ν w - cexp w * hankelH1L (ν + 1) w)

theorem hasDerivAt_hankNorm1L (ν w : ℂ) : HasDerivAt (hankNorm1L ν) (hankU1 ν w) w := by
  have hH := ((differentiable_hankelH1L ν) w).hasDerivAt
  rw [hankelH1L_deriv] at hH
  exact ((hasDerivAt_hankE ν w).mul hH).congr_deriv (by simp only [hankU1]; ring)

/-- `U_{ww} = U_w − 2ieʷU_w + (ν² − ¼)U`: `√(πt/2)e^{−iω}H⁽¹⁾_ν(t)` solves
`u″ + 2iu′ − (ν² − ¼)u/t² = 0`. -/
theorem hasDerivAt_hankU1 (ν w : ℂ) :
    HasDerivAt (hankU1 ν) (hankU1 ν w - 2 * I * cexp w * hankU1 ν w +
      (ν ^ 2 - 1 / 4) * hankNorm1L ν w) w := by
  have hH := ((differentiable_hankelH1L ν) w).hasDerivAt
  rw [hankelH1L_deriv] at hH
  have hH1 := ((differentiable_hankelH1L (ν + 1)) w).hasDerivAt
  rw [hankelH1L_deriv] at hH1
  have hex := Complex.hasDerivAt_exp w
  have hA := ((((hasDerivAt_const w (1 / 2 + ν)).sub (hex.const_mul I)).mul hH).sub (hex.mul hH1))
  have := (hasDerivAt_hankE ν w).mul hA
  refine this.congr_deriv ?_
  have hr := hankelH1L_rec ν w
  simp only [hankU1, hankNorm1L_eq_E, Pi.sub_apply, Pi.mul_apply]
  linear_combination (hankE ν w * cexp w) * hr - (cexp w ^ 2 * hankE ν w * hankelH1L ν w) * I_sq


/-! ### The truncated series and the remainder `R⁺_ℓ` -/

/-- `∑_{k<ℓ} i^k a_k(ν) e^{−kw}`. -/
noncomputable def hankS (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ℓ, I ^ k * hankelA ν k * cexp (-(k : ℂ) * w)

noncomputable def hankS1 (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ℓ, -(k : ℂ) * (I ^ k * hankelA ν k * cexp (-(k : ℂ) * w))

noncomputable def hankS2 (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ℓ, (k : ℂ) ^ 2 * (I ^ k * hankelA ν k * cexp (-(k : ℂ) * w))

theorem hasDerivAt_hankS (ν : ℂ) (ℓ : ℕ) (w : ℂ) : HasDerivAt (hankS ν ℓ) (hankS1 ν ℓ w) w := by
  unfold hankS hankS1
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := (((hasDerivAt_id w).const_mul (-(k : ℂ))).cexp).const_mul (I ^ k * hankelA ν k)
  exact this.congr_deriv (by simp only [id]; ring)

theorem hasDerivAt_hankS1 (ν : ℂ) (ℓ : ℕ) (w : ℂ) : HasDerivAt (hankS1 ν ℓ) (hankS2 ν ℓ w) w := by
  unfold hankS1 hankS2
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := ((((hasDerivAt_id w).const_mul (-(k : ℂ))).cexp).const_mul (I ^ k * hankelA ν k)).const_mul
    (-(k : ℂ))
  exact this.congr_deriv (by simp only [id]; ring)

/-- The recurrence of Hankel's coefficients in the form `(k² + k − (ν² − ¼)) i^k a_k = 2i(k+1) i^{k+1} a_{k+1}`. -/
theorem hankelA_ode_rec (ν : ℂ) (k : ℕ) :
    ((k : ℂ) ^ 2 + k - (ν ^ 2 - 1 / 4)) * (I ^ k * hankelA ν k) =
      2 * I * (k + 1) * (I ^ (k + 1) * hankelA ν (k + 1)) := by
  rw [hankelA_succ, pow_succ]
  have h8 : (8 * ((k : ℂ) + 1)) ≠ 0 := by
    have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact mul_ne_zero (by norm_num) this
  field_simp
  linear_combination ((-(2 : ℂ) * (k + 1) * (4 * ν ^ 2 - (2 * k + 1) ^ 2)) + (8 * k * ν ^ 2 + 22 * k +
    16 * k ^ 2 - 8 * k ^ 3 - 24 * ν ^ 2 + 6)) * (I ^ k * hankelA ν k) * I_sq

/-- Telescoping: `S″ − S′ + 2ieʷS′ − (ν² − ¼)S = 2iℓ i^ℓ a_ℓ e^{(1−ℓ)w}`. -/
theorem hankS2_eq (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    hankS2 ν ℓ w = hankS1 ν ℓ w - 2 * I * cexp w * hankS1 ν ℓ w + (ν ^ 2 - 1 / 4) * hankS ν ℓ w +
      2 * I * ℓ * (I ^ ℓ * hankelA ν ℓ) * cexp ((1 - ℓ) * w) := by
  induction ℓ with
  | zero => simp [hankS, hankS1, hankS2]
  | succ ℓ ih =>
    simp only [hankS, hankS1, hankS2, Finset.sum_range_succ] at ih ⊢
    have key := hankelA_ode_rec ν ℓ
    have e1 : cexp ((1 - ((ℓ + 1 : ℕ) : ℂ)) * w) = cexp (-(ℓ : ℂ) * w) := by push_cast; ring_nf
    have e2 : cexp w * cexp (-(ℓ : ℂ) * w) = cexp ((1 - ℓ) * w) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e1]
    push_cast
    linear_combination ih + cexp (-(ℓ : ℂ) * w) * key - (2 * I * ℓ * (I ^ ℓ * hankelA ν ℓ)) * e2

/-- **10.17.13** (upper sign): `R⁺_ℓ(ν, z)` on the logarithmic surface `z = eʷ`,
`√(πz/2) e^{−iω} H⁽¹⁾_ν(z) = ∑_{k<ℓ} i^k a_k(ν) z^{−k} + R⁺_ℓ(ν, z)`. -/
noncomputable def hankRem1 (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ := hankNorm1L ν w - hankS ν ℓ w

/-- `∂_w R⁺_ℓ`. -/
noncomputable def hankRem1D (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ := hankU1 ν w - hankS1 ν ℓ w

theorem hasDerivAt_hankRem1 (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    HasDerivAt (hankRem1 ν ℓ) (hankRem1D ν ℓ w) w :=
  (hasDerivAt_hankNorm1L ν w).sub (hasDerivAt_hankS ν ℓ w)

theorem hasDerivAt_hankRem1D (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    HasDerivAt (hankRem1D ν ℓ) (hankRem1D ν ℓ w - 2 * I * cexp w * hankRem1D ν ℓ w +
      (ν ^ 2 - 1 / 4) * hankRem1 ν ℓ w - 2 * I * ℓ * (I ^ ℓ * hankelA ν ℓ) * cexp ((1 - ℓ) * w)) w := by
  refine ((hasDerivAt_hankU1 ν w).sub (hasDerivAt_hankS1 ν ℓ w)).congr_deriv ?_
  simp only [hankRem1D, hankRem1]
  linear_combination -(hankS2_eq ν ℓ w)


/-- **DLMF 10.17.13** (upper sign; `z = eʷ`, `z^{1/2} = e^{w/2}` by 10.17.7):
`H⁽¹⁾_ν(z) = (2/(πz))^{1/2} e^{iω} (∑_{k<ℓ} i^k a_k(ν) z^{−k} + R⁺_ℓ(ν, z))`. -/
theorem dlmf_10_17_13 (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    hankelH1L ν w = ((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (I * hankelOmega ν (cexp w)) *
      (hankS ν ℓ w + hankRem1 ν ℓ w) := by
  rw [hankRem1, add_sub_cancel, hankNorm1L]
  have h1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w))) = 1 := by
    rw [← Complex.exp_add]; simp
  have h3 := sqrt_pi_half_mul_sqrt_two_div_pi
  linear_combination (-(hankelH1L ν w)) * (cexp (-(w / 2)) * cexp (w / 2) *
      (cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w))))) * h3 -
    hankelH1L ν w * (cexp (I * hankelOmega ν (cexp w)) * cexp (-(I * hankelOmega ν (cexp w)))) * h1 -
    hankelH1L ν w * h2

/-! ### Limits along a path -/

theorem tendsto_zero_of_le_exp {g : ℝ → ℂ} {γ : ℝ → ℂ} {C m : ℝ} (hm : 0 < m)
    (hre : Tendsto (fun s => (γ s).re) atTop atTop)
    (h : ∀ᶠ s in atTop, ‖g s‖ ≤ C * Real.exp (-(m * (γ s).re))) : Tendsto g atTop (𝓝 0) := by
  have h0 : Tendsto (fun s => C * Real.exp (-(m * (γ s).re))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hre.const_mul_atTop hm))
    simpa using this.const_mul C
  exact squeeze_zero_norm' h h0

/-- Path data for `𝒱_{z,i∞}`: a `C¹` path `γ` in the logarithmic variable from `w` (`z = eʷ`),
along which `ℑt = ℑe^{γ}` is nondecreasing, `|t| → ∞` within the sector of validity
`−π + δ ≤ ph t ≤ 2π − δ` of 10.17.5, and `∫|t|^{−2}|dt| < ∞`. -/
structure HankelPath (w : ℂ) where
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  start : γ 0 = w
  hasDerivAt : ∀ s, HasDerivAt γ (γ' s) s
  continuous_deriv : Continuous γ'
  im_mono : MonotoneOn (fun s => (cexp (γ s)).im) (Ici 0)
  re_tendsto : Tendsto (fun s => (γ s).re) atTop atTop
  sector : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧
    ∀ᶠ s in atTop, -π + δ ≤ (γ s).im ∧ (γ s).im ≤ 2 * π - δ
  var_int : IntegrableOn (fun s => Real.exp (-(γ s).re) * ‖γ' s‖) (Ioi 0)

/-- The variation `𝒱(t^{−m})` (2.3.6) along a path `t = e^{γ(s)}`, `0 ≤ s < ∞`:
`∫₀^∞ |d(t^{−m})/ds| ds`. -/
noncomputable def olverVar (γ : ℝ → ℂ) (m : ℕ) : ℝ :=
  ∫ s in Ioi 0, ‖deriv (fun s => cexp (-(m : ℂ) * γ s)) s‖

theorem olverVar_eq {γ γ' : ℝ → ℂ} (hγ : ∀ s, HasDerivAt γ (γ' s) s) (m : ℕ) :
    olverVar γ m = ∫ s in Ioi 0, m * Real.exp (-(m * (γ s).re)) * ‖γ' s‖ := by
  unfold olverVar
  congr 1; ext s
  rw [(((hγ s).const_mul (-(m : ℂ))).cexp).deriv, norm_mul, norm_mul, Complex.norm_exp, norm_neg,
    Complex.norm_natCast]
  simp only [neg_mul, neg_re]
  rw [show ((m : ℂ) * γ s).re = m * (γ s).re by simp]
  ring

theorem tendsto_hankRem1_path (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (P : HankelPath w) :
    Tendsto (fun s => hankRem1 ν ℓ (P.γ s)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδ', hev⟩ := P.sector
  obtain ⟨C, R0, hC⟩ := hankelH1_expansion ν hδ hδ' ℓ
  refine tendsto_zero_of_le_exp (m := ℓ) (C := C) (by exact_mod_cast hℓ) P.re_tendsto ?_
  filter_upwards [hev, P.re_tendsto.eventually_ge_atTop R0] with s hs hR
  exact hC _ hs.1 hs.2 hR

theorem hankRem1D_eq (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    cexp (-w) * hankRem1D ν ℓ w = (1 / 2 + ν) * cexp (-w) * hankNorm1L ν w -
      I * (hankNorm1L ν w - hankNorm1L (ν + 1) w) - cexp (-w) * hankS1 ν ℓ w := by
  have e : cexp (-w) * cexp w = 1 := by rw [← Complex.exp_add]; simp
  simp only [hankRem1D, hankU1, hankNorm1L_eq_E, hankE_succ]
  linear_combination (hankE ν w * (-(I * hankelH1L ν w) - hankelH1L (ν + 1) w)) * e -
    (hankE ν w * hankelH1L (ν + 1) w) * I_sq

theorem tendsto_hankNorm1L_path (ν : ℂ) {w : ℂ} (P : HankelPath w) :
    Tendsto (fun s => hankNorm1L ν (P.γ s)) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hδ', hev⟩ := P.sector
  obtain ⟨C, R0, hC⟩ := hankelH1_expansion ν hδ hδ' 1
  have : Tendsto (fun s => hankNorm1L ν (P.γ s) - 1) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_exp (m := 1) (C := C) one_pos P.re_tendsto ?_
    filter_upwards [hev, P.re_tendsto.eventually_ge_atTop R0] with s hs hR
    have := hC _ hs.1 hs.2 hR
    simpa [hankelA_zero] using this
  simpa using this.add_const 1

theorem tendsto_cexp_neg_path {w : ℂ} (P : HankelPath w) :
    Tendsto (fun s => cexp (-P.γ s)) atTop (𝓝 0) :=
  tendsto_zero_of_le_exp (m := 1) (C := 1) one_pos P.re_tendsto
    (Eventually.of_forall fun s => by rw [Complex.norm_exp]; simp)

theorem tendsto_hankRem1D_path (ν : ℂ) (ℓ : ℕ) {w : ℂ} (P : HankelPath w) :
    Tendsto (fun s => cexp (-P.γ s) * hankRem1D ν ℓ (P.γ s)) atTop (𝓝 0) := by
  simp only [hankRem1D_eq]
  have hE := tendsto_cexp_neg_path P
  have hS : Tendsto (fun s => cexp (-P.γ s) * hankS1 ν ℓ (P.γ s)) atTop (𝓝 0) := by
    simp only [hankS1, Finset.mul_sum]
    rw [show (0 : ℂ) = ∑ k ∈ Finset.range ℓ, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun k _ => ?_
    refine tendsto_zero_of_le_exp (m := 1) (C := k * ‖hankelA ν k‖) one_pos P.re_tendsto
      ((P.re_tendsto.eventually_ge_atTop 0).mono fun s hs0 => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_I, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_exp, Complex.norm_exp]
    have h1 : (-P.γ s).re = -(P.γ s).re := by simp
    have h2 : (-(k : ℂ) * P.γ s).re = -(k * (P.γ s).re) := by simp
    rw [h1, h2]
    have hk : Real.exp (-(k * (P.γ s).re)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hka : 0 ≤ (k : ℝ) * ‖hankelA ν k‖ := by positivity
    have := mul_le_mul_of_nonneg_left hk (mul_nonneg hka (Real.exp_pos (-(P.γ s).re)).le)
    rw [one_mul]; linarith [this]
  have := ((hE.mul (tendsto_hankNorm1L_path ν P)).const_mul (1 / 2 + ν)).sub
    (((tendsto_hankNorm1L_path ν P).sub (tendsto_hankNorm1L_path (ν + 1) P)).const_mul I) |>.sub hS
  simp only [sub_self, mul_zero, zero_mul] at this
  refine this.congr fun s => ?_
  ring


/-- **DLMF 10.17.14** (upper sign, Olver 1997b, Ch. 7, §13): along any admissible path from `z` to
`i∞` (`HankelPath`: `ℑt` nondecreasing),
`|R⁺_ℓ(ν, z)| ≤ 2|a_ℓ(ν)| 𝒱_{z,i∞}(t^{−ℓ}) exp(|ν² − ¼| 𝒱_{z,i∞}(t^{−1}))`, `ℓ ≥ 1`, all complex `ν`. -/
theorem dlmf_10_17_14 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (P : HankelPath w) :
    ‖hankRem1 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * olverVar P.γ ℓ *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * olverVar P.γ 1) := by
  have h := olver_bound_of_ode hℓ (hasDerivAt_hankRem1 ν ℓ) (hasDerivAt_hankRem1D ν ℓ)
    P.hasDerivAt P.continuous_deriv P.im_mono P.re_tendsto P.var_int
    (tendsto_hankRem1_path ν hℓ P) (tendsto_hankRem1D_path ν ℓ P)
  rw [P.start] at h
  rw [olverVar_eq P.hasDerivAt, olverVar_eq P.hasDerivAt]
  simp only [Nat.cast_one, one_mul] at h ⊢
  rwa [norm_mul, norm_pow, norm_I, one_pow, one_mul] at h


/-! ### The lower sign, by conjugation -/

open ComplexConjugate in
theorem conj_hankelA_conj (ν : ℂ) (k : ℕ) : conj (hankelA (conj ν) k) = hankelA ν k := by
  simp [hankelA, map_prod, map_ofNat]

/-- `∑_{k<ℓ} (−i)^k a_k(ν) e^{−kw}`. -/
noncomputable def hankS' (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ℓ, (-I) ^ k * hankelA ν k * cexp (-(k : ℂ) * w)

/-- **10.17.13** (lower sign): `R⁻_ℓ(ν, z)`,
`√(πz/2) e^{iω} H⁽²⁾_ν(z) = ∑_{k<ℓ} (−i)^k a_k(ν) z^{−k} + R⁻_ℓ(ν, z)`. -/
noncomputable def hankRem2 (ν : ℂ) (ℓ : ℕ) (w : ℂ) : ℂ := hankNorm2L ν w - hankS' ν ℓ w

open ComplexConjugate in
theorem hankNorm2L_eq_conj (ν w : ℂ) : hankNorm2L ν w = conj (hankNorm1L (conj ν) (conj w)) := by
  have hH : hankelH2L ν w = conj (hankelH1L (conj ν) (conj w)) := by
    have := hankelH2L_conj ν (conj w); rwa [conj_conj] at this
  unfold hankNorm2L hankNorm1L
  rw [hH, map_mul, map_mul, map_mul, conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
  congr 3
  · simp [map_div₀, map_ofNat]
  · simp [hankelOmega, map_sub, map_mul, map_div₀, conj_ofReal, map_ofNat, ← Complex.exp_conj]

open ComplexConjugate in
theorem hankRem2_eq_conj (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    hankRem2 ν ℓ w = conj (hankRem1 (conj ν) ℓ (conj w)) := by
  rw [hankRem2, hankRem1, map_sub, ← hankNorm2L_eq_conj, hankS', hankS, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_pow, conj_I, conj_hankelA_conj, ← Complex.exp_conj]
  simp [map_neg, map_natCast]

/-- **DLMF 10.17.13** (lower sign). -/
theorem dlmf_10_17_13_lower (ν : ℂ) (ℓ : ℕ) (w : ℂ) :
    hankelH2L ν w = ((√(2 / π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-(I * hankelOmega ν (cexp w))) *
      (hankS' ν ℓ w + hankRem2 ν ℓ w) := by
  rw [hankRem2, add_sub_cancel, hankNorm2L]
  have h1 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h3 := sqrt_pi_half_mul_sqrt_two_div_pi
  linear_combination (-(hankelH2L ν w)) * (cexp (-(w / 2)) * cexp (w / 2) *
      (cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w)))) * h3 -
    hankelH2L ν w * (cexp (-(I * hankelOmega ν (cexp w))) * cexp (I * hankelOmega ν (cexp w))) * h1 -
    hankelH2L ν w * h2

/-- Path data for `𝒱_{z,−i∞}`: as `HankelPath`, with `ℑt` nonincreasing and the sector of 10.17.6. -/
structure HankelPath2 (w : ℂ) where
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  start : γ 0 = w
  hasDerivAt : ∀ s, HasDerivAt γ (γ' s) s
  continuous_deriv : Continuous γ'
  im_anti : AntitoneOn (fun s => (cexp (γ s)).im) (Ici 0)
  re_tendsto : Tendsto (fun s => (γ s).re) atTop atTop
  sector : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧
    ∀ᶠ s in atTop, -2 * π + δ ≤ (γ s).im ∧ (γ s).im ≤ π - δ
  var_int : IntegrableOn (fun s => Real.exp (-(γ s).re) * ‖γ' s‖) (Ioi 0)

theorem hasDerivAt_conj_comp {γ : ℝ → ℂ} {γ' : ℂ} {s : ℝ} (h : HasDerivAt γ γ' s) :
    HasDerivAt (fun s => (starRingEnd ℂ) (γ s)) ((starRingEnd ℂ) γ') s :=
  h.star

open ComplexConjugate in
/-- The conjugate of a lower path is an upper path. -/
noncomputable def HankelPath2.conjPath {w : ℂ} (P : HankelPath2 w) : HankelPath (conj w) where
  γ := fun s => conj (P.γ s)
  γ' := fun s => conj (P.γ' s)
  start := by rw [P.start]
  hasDerivAt := fun s => hasDerivAt_conj_comp (P.hasDerivAt s)
  continuous_deriv := continuous_conj.comp P.continuous_deriv
  im_mono := fun a ha b hb hab => by
    show (cexp (conj (P.γ a))).im ≤ (cexp (conj (P.γ b))).im
    rw [Complex.exp_conj, Complex.exp_conj, conj_im, conj_im]
    exact neg_le_neg (P.im_anti ha hb hab)
  re_tendsto := by
    refine P.re_tendsto.congr fun s => ?_
    show (P.γ s).re = (conj (P.γ s)).re
    rw [conj_re]
  sector := by
    obtain ⟨δ, hδ, hδ', hev⟩ := P.sector
    refine ⟨δ, hδ, hδ', hev.mono fun s hs => ?_⟩
    show -π + δ ≤ (conj (P.γ s)).im ∧ (conj (P.γ s)).im ≤ 2 * π - δ
    rw [conj_im]; constructor <;> linarith [hs.1, hs.2]
  var_int := by
    refine P.var_int.congr_fun (fun s _ => ?_) measurableSet_Ioi
    show Real.exp (-(P.γ s).re) * ‖P.γ' s‖ = Real.exp (-(conj (P.γ s)).re) * ‖conj (P.γ' s)‖
    rw [conj_re, norm_conj]

theorem olverVar_conj {γ γ' : ℝ → ℂ} (hγ : ∀ s, HasDerivAt γ (γ' s) s) (m : ℕ) :
    olverVar (fun s => (starRingEnd ℂ) (γ s)) m = olverVar γ m := by
  rw [olverVar_eq hγ, olverVar_eq (γ' := fun s => (starRingEnd ℂ) (γ' s))
    fun s => hasDerivAt_conj_comp (hγ s)]
  simp only [conj_re, norm_conj]

open ComplexConjugate in
/-- **DLMF 10.17.14** (lower sign): along any admissible path from `z` to `−i∞`,
`|R⁻_ℓ(ν, z)| ≤ 2|a_ℓ(ν)| 𝒱_{z,−i∞}(t^{−ℓ}) exp(|ν² − ¼| 𝒱_{z,−i∞}(t^{−1}))`. -/
theorem dlmf_10_17_14_lower (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (P : HankelPath2 w) :
    ‖hankRem2 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * olverVar P.γ ℓ *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * olverVar P.γ 1) := by
  have h := dlmf_10_17_14 (conj ν) hℓ P.conjPath
  rw [hankRem2_eq_conj, norm_conj]
  have e1 : ‖hankelA (conj ν) ℓ‖ = ‖hankelA ν ℓ‖ := by
    rw [← conj_hankelA_conj ν ℓ, norm_conj]
  have e2 : ‖conj ν ^ 2 - 1 / 4‖ = ‖ν ^ 2 - 1 / 4‖ := by
    rw [← norm_conj (ν ^ 2 - 1 / 4)]; simp [map_sub, map_pow, map_ofNat]
  have e3 := olverVar_conj P.hasDerivAt
  simp only [HankelPath2.conjPath] at h
  rwa [e1, e2, e3, e3] at h

end Azurite.DLMF
