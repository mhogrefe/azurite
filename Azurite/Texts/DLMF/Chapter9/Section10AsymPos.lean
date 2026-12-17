/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10AsymNeg
public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesChiD

@[expose] public section

/-!
# DLMF §9.10(ii): asymptotics of the integrals on the positive axis (9.10.4, 9.10.5)

`∫_x^∞ Ai ~ ½π^{−1/2}x^{−3/4}e^{−ξ}` follows from l'Hôpital's rule (`0/0` at `+∞`) and
`Ai(x) ~ e^{−ξ}/(2√π x^{1/4})` (9.7.5); `∫_0^x Bi ~ π^{−1/2}x^{−3/4}e^{ξ}` from the `∞/∞` form,
proved here (`tendsto_div_of_deriv_atTop`), and `Bi(x) ~ e^{ξ}/(√π x^{1/4})` (9.7.7).
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real

namespace Azurite.DLMF

/-! ### l'Hôpital's rule, `∞/∞` at `+∞` -/

theorem le_of_deriv_nonneg_Ici {h h' : ℝ → ℝ} {X : ℝ} (hd : ∀ x, X ≤ x → HasDerivAt h (h' x) x)
    (hpos : ∀ x, X ≤ x → 0 ≤ h' x) {x : ℝ} (hx : X ≤ x) : h X ≤ h x := by
  have hmono : MonotoneOn h (Ici X) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Ici X)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ici] at hy; exact (hd y (le_of_lt hy)).hasDerivWithinAt
    · rw [interior_Ici] at hy; exact hpos y (le_of_lt hy)
  exact hmono (show X ∈ Ici X from le_rfl) hx hx

/-- l'Hôpital's rule for `∞/∞` at `+∞`. -/
theorem tendsto_div_of_deriv_atTop {f g f' g' : ℝ → ℝ} {a L : ℝ}
    (hf : ∀ x, a < x → HasDerivAt f (f' x) x) (hg : ∀ x, a < x → HasDerivAt g (g' x) x)
    (hg' : ∀ x, a < x → 0 < g' x) (hgt : Tendsto g atTop atTop)
    (hdiv : Tendsto (fun x => f' x / g' x) atTop (𝓝 L)) :
    Tendsto (fun x => f x / g x) atTop (𝓝 L) := by
  have hgpos : ∀ᶠ x in atTop, 0 < g x := hgt.eventually_gt_atTop 0
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨m, hlm, hmL⟩ := exists_between hl
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 ((tendsto_order.1 hdiv).1 m hmL)
    set X := max X₀ (a + 1)
    have hXa : a < X := by have := le_max_right X₀ (a + 1); linarith
    have hd : ∀ x, X ≤ x → HasDerivAt (fun x => f x - m * g x) (f' x - m * g' x) x :=
      fun x hx => (hf x (by linarith)).sub ((hg x (by linarith)).const_mul m)
    have hpos : ∀ x, X ≤ x → 0 ≤ f' x - m * g' x := fun x hx => by
      have h1 := hX₀ x ((le_max_left _ _).trans hx)
      have h2 := hg' x (by linarith)
      rw [lt_div_iff₀ h2] at h1; linarith
    set c := f X - m * g X
    have hc : Tendsto (fun x => c / g x) atTop (𝓝 0) := hgt.const_div_atTop c
    filter_upwards [eventually_ge_atTop X, hgpos, (tendsto_order.1 hc).1 (l - m) (by linarith)]
      with x hx hgx hcx
    have := le_of_deriv_nonneg_Ici hd hpos hx
    rw [lt_div_iff₀ hgx]
    rw [lt_div_iff₀ hgx] at hcx
    nlinarith
  · intro u hu
    obtain ⟨m, hLm, hmu⟩ := exists_between hu
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 ((tendsto_order.1 hdiv).2 m hLm)
    set X := max X₀ (a + 1)
    have hXa : a < X := by have := le_max_right X₀ (a + 1); linarith
    have hd : ∀ x, X ≤ x → HasDerivAt (fun x => m * g x - f x) (m * g' x - f' x) x :=
      fun x hx => ((hg x (by linarith)).const_mul m).sub (hf x (by linarith))
    have hpos : ∀ x, X ≤ x → 0 ≤ m * g' x - f' x := fun x hx => by
      have h1 := hX₀ x ((le_max_left _ _).trans hx)
      have h2 := hg' x (by linarith)
      rw [div_lt_iff₀ h2] at h1; linarith
    set c := m * g X - f X
    have hc : Tendsto (fun x => c / g x) atTop (𝓝 0) := hgt.const_div_atTop c
    filter_upwards [eventually_ge_atTop X, hgpos, (tendsto_order.1 hc).1 (m - u) (by linarith)]
      with x hx hgx hcx
    have := le_of_deriv_nonneg_Ici hd hpos hx
    rw [div_lt_iff₀ hgx]
    rw [lt_div_iff₀ hgx] at hcx
    nlinarith

/-! ### Rational quarter powers -/

theorem rpow_quarter_nat {x : ℝ} (hx : 0 < x) {r : ℝ} (n : ℕ) (hr : r = (n : ℝ) / 4) :
    x ^ r = (x ^ (1 / 4 : ℝ)) ^ n := by rw [quarter_pow hx, hr]

theorem rpow_quarter_neg {x : ℝ} (hx : 0 < x) {r : ℝ} (n : ℕ) (hr : r = -((n : ℝ) / 4)) :
    x ^ r = ((x ^ (1 / 4 : ℝ)) ^ n)⁻¹ := by rw [hr, Real.rpow_neg hx.le, quarter_pow hx]

/-! ### 9.10.4 -/

theorem integral_Ioi_airyAi (x : ℝ) : ∫ t in Ioi x, Airy.Ai t = 1 / 3 - ∫ t in (0 : ℝ)..x, Airy.Ai t := by
  have h := intervalIntegral.integral_interval_add_Ioi'
    (continuous_airyAi_real.intervalIntegrable x 0) integrableOn_airyAi_Ioi_zero
  rw [dlmf_9_10_11_pos, intervalIntegral.integral_symm] at h
  linarith

/-- The right side of 9.10.4. -/
noncomputable def airyTailPref (x : ℝ) : ℝ :=
  1 / 2 * (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * x ^ (3 / 2 : ℝ)))

theorem hasDerivAt_airyTailPref {x : ℝ} (hx : 0 < x) :
    HasDerivAt airyTailPref (-(airyAiPref x * (1 + 3 / 4 * x ^ (-(3 / 2) : ℝ)))) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -(3 / 4)) (Or.inl hx.ne')
  have h2 := ((Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hx.ne')).const_mul (2 / 3)).neg.exp
  have := (h1.const_mul (1 / 2 * (Real.sqrt π)⁻¹)).mul h2
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  have hq0 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [rpow_quarter_neg hx (r := -(3 / 4) - 1) 7 (by norm_num),
    rpow_quarter_neg hx (r := -(3 / 4)) 3 (by norm_num),
    rpow_quarter_nat hx (r := 3 / 2 - 1) 2 (by norm_num),
    rpow_quarter_neg hx (r := -(3 / 2)) 6 (by norm_num), airyAiPref, airyXi]
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  generalize x ^ (1 / 4 : ℝ) = q at hq0 ⊢
  generalize Real.exp (-(2 / 3 * x ^ (3 / 2 : ℝ))) = E
  field_simp
  ring

theorem tendsto_airyAi_div_pref : Tendsto (fun x => Airy.Ai x / airyAiPref x) atTop (𝓝 1) := by
  have hlow : ∀ᶠ x in atTop, 1 - airyU 1 / airyXi x ≤ Airy.Ai x / airyAiPref x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h := (dlmf_9_7_5_real hx 1).2
    have hp := airyAiPref_pos hx
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, div_one,
      show airyU 0 = 1 from rfl, mul_one] at h
    rw [le_div_iff₀ hp]
    nlinarith
  have hup : ∀ᶠ x in atTop, Airy.Ai x / airyAiPref x ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h := (dlmf_9_7_5_real hx 1).1
    have hp := airyAiPref_pos hx
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, div_one,
      show airyU 0 = 1 from rfl, mul_one] at h
    rw [div_le_iff₀ hp]
    linarith
  have hξ : Tendsto (fun x => 1 - airyU 1 / airyXi x) atTop (𝓝 1) := by
    have := (tendsto_airyXi.inv_tendsto_atTop.const_mul (airyU 1)).const_sub 1
    simpa [div_eq_mul_inv] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hξ tendsto_const_nhds hlow hup

/-- **DLMF 9.10.4**: `∫_x^∞ Ai(t) dt ~ ½π^{−1/2} x^{−3/4} exp(−⅔x^{3/2})` as `x → ∞`. -/
theorem dlmf_9_10_4 :
    (fun x : ℝ => ∫ t in Ioi x, Airy.Ai t) ~[atTop]
      fun x => 1 / 2 * (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * x ^ (3 / 2 : ℝ))) := by
  refine isEquivalent_of_tendsto_one ?_
  have hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ∫ t in Ioi x, Airy.Ai t) (-Airy.Ai x) x :=
    fun x _ => by
      have := ((continuous_airyAi_real.integral_hasStrictDerivAt 0 x).hasDerivAt).const_sub (1 / 3)
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => integral_Ioi_airyAi y)
  have hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt airyTailPref
      (-(airyAiPref x * (1 + 3 / 4 * x ^ (-(3 / 2) : ℝ)))) x := fun x hx => hasDerivAt_airyTailPref hx
  have hg' : ∀ x ∈ Ioi (0 : ℝ), -(airyAiPref x * (1 + 3 / 4 * x ^ (-(3 / 2) : ℝ))) ≠ 0 := fun x hx => by
    have := airyAiPref_pos hx
    have : 0 ≤ x ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (le_of_lt hx) _
    exact neg_ne_zero.2 (by positivity)
  have hftop : Tendsto (fun x => ∫ t in Ioi x, Airy.Ai t) atTop (𝓝 0) := by
    have := (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_airyAi_Ioi_zero tendsto_id).const_sub
      (1 / 3 : ℝ)
    rw [dlmf_9_10_11_pos, sub_self] at this
    exact this.congr fun x => (integral_Ioi_airyAi x).symm
  have hgtop : Tendsto airyTailPref atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / 2 * (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul
        (1 / 2 * (Real.sqrt π)⁻¹)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [airyTailPref]
      have := Real.rpow_nonneg hx.le (-(3 / 4) : ℝ)
      positivity
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [airyTailPref]
      have : Real.exp (-(2 / 3 * x ^ (3 / 2 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := Real.rpow_nonneg hx.le (3 / 2 : ℝ); linarith)
      have h0 : 0 ≤ 1 / 2 * (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) := by
        have := Real.rpow_nonneg hx.le (-(3 / 4) : ℝ); positivity
      exact mul_le_of_le_one_right h0 this
  have hdiv : Tendsto (fun x => -Airy.Ai x / -(airyAiPref x * (1 + 3 / 4 * x ^ (-(3 / 2) : ℝ))))
      atTop (𝓝 1) := by
    have h1 := tendsto_airyAi_div_pref
    have h2 : Tendsto (fun x : ℝ => 1 + 3 / 4 * x ^ (-(3 / 2) : ℝ)) atTop (𝓝 1) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (3 / 4)).const_add 1
    have := h1.div h2 one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.div_apply]
    rw [neg_div_neg_eq, div_div]
  exact HasDerivAt.lhopital_zero_atTop_on_Ioi hf hg hg' hftop hgtop hdiv

/-! ### 9.10.5 -/

/-- The right side of 9.10.5. -/
noncomputable def airyBiIntPref (x : ℝ) : ℝ :=
  (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ))

/-- `e^{ξ}/(√π x^{1/4})`, the leading term of `Bi(x)` (9.7.7). -/
noncomputable def airyBiPref (x : ℝ) : ℝ := Real.exp (airyXi x) / (Real.sqrt π * x ^ (1 / 4 : ℝ))

theorem airyBiPref_pos {x : ℝ} (hx : 0 < x) : 0 < airyBiPref x := by
  unfold airyBiPref
  have := Real.rpow_pos_of_pos hx (1 / 4 : ℝ)
  have := Real.sqrt_pos.2 Real.pi_pos
  positivity

theorem hasDerivAt_airyBiIntPref {x : ℝ} (hx : 0 < x) :
    HasDerivAt airyBiIntPref (airyBiPref x * (1 - 3 / 4 * x ^ (-(3 / 2) : ℝ))) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -(3 / 4)) (Or.inl hx.ne')
  have h2 := ((Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hx.ne')).const_mul (2 / 3)).exp
  have := (h1.const_mul (Real.sqrt π)⁻¹).mul h2
  refine this.congr_deriv ?_
  have hq0 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [rpow_quarter_neg hx (r := -(3 / 4) - 1) 7 (by norm_num),
    rpow_quarter_neg hx (r := -(3 / 4)) 3 (by norm_num),
    rpow_quarter_nat hx (r := 3 / 2 - 1) 2 (by norm_num),
    rpow_quarter_neg hx (r := -(3 / 2)) 6 (by norm_num), airyBiPref, airyXi]
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  generalize x ^ (1 / 4 : ℝ) = q at hq0 ⊢
  generalize Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) = E
  field_simp
  ring

theorem tendsto_airyBi_div_pref : Tendsto (fun x => Airy.Bi x / airyBiPref x) atTop (𝓝 1) := by
  have hb : ∀ᶠ x in atTop, |Airy.Bi x / airyBiPref x - 1| ≤
      (airyChi ((1 : ℕ) + 1 / 6) + 1) * (airyU 1 / airyXi x) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h := dlmf_9_7_7_bound hx 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one,
      show airyU 0 = 1 from rfl, pow_one] at h
    have e : Airy.Bi x / airyBiPref x = Real.sqrt π * x ^ (1 / 4 : ℝ) * Real.exp (-airyXi x) * Airy.Bi x := by
      rw [airyBiPref, Real.exp_neg]
      have := Real.exp_pos (airyXi x)
      field_simp
    rw [e]; exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  have := (tendsto_airyXi.inv_tendsto_atTop.const_mul (airyU 1)).const_mul
    (airyChi ((1 : ℕ) + 1 / 6) + 1)
  simpa [div_eq_mul_inv] using this

theorem tendsto_airyBiIntPref : Tendsto airyBiIntPref atTop atTop := by
  have h : Tendsto (fun x : ℝ => 2 / 3 * (Real.sqrt π)⁻¹ * x ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [airyBiIntPref]
  have hy : 2 / 3 * x ^ (3 / 2 : ℝ) ≤ Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (2 / 3 * x ^ (3 / 2 : ℝ))]
  have e : x ^ (3 / 4 : ℝ) = x ^ (-(3 / 4) : ℝ) * x ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  rw [e]
  have h0 : 0 ≤ (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) := by
    have := Real.rpow_nonneg hx.le (-(3 / 4) : ℝ); positivity
  calc 2 / 3 * (Real.sqrt π)⁻¹ * (x ^ (-(3 / 4) : ℝ) * x ^ (3 / 2 : ℝ))
      = (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) * (2 / 3 * x ^ (3 / 2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy h0

/-- **DLMF 9.10.5**: `∫_0^x Bi(t) dt ~ π^{−1/2} x^{−3/4} exp(⅔x^{3/2})` as `x → ∞`. -/
theorem dlmf_9_10_5 :
    (fun x : ℝ => ∫ t in (0 : ℝ)..x, Airy.Bi t) ~[atTop]
      fun x => (Real.sqrt π)⁻¹ * x ^ (-(3 / 4) : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) := by
  refine isEquivalent_of_tendsto_one ?_
  have hdiv : Tendsto (fun x => Airy.Bi x / (airyBiPref x * (1 - 3 / 4 * x ^ (-(3 / 2) : ℝ))))
      atTop (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ => 1 - 3 / 4 * x ^ (-(3 / 2) : ℝ)) atTop (𝓝 1) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (3 / 4)).const_sub 1
    have := tendsto_airyBi_div_pref.div h2 one_ne_zero
    rw [div_one] at this
    refine this.congr fun x => ?_
    simp only [Pi.div_apply]
    rw [div_div]
  have := tendsto_div_of_deriv_atTop (a := 1) (f := fun x => ∫ t in (0 : ℝ)..x, Airy.Bi t)
    (fun x _ => (continuous_airyBi_real.integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x hx => hasDerivAt_airyBiIntPref (by linarith)) (fun x hx => by
      have hx0 : 0 < x := by linarith
      have := airyBiPref_pos hx0
      have : x ^ (-(3 / 2) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
      have : 0 < 1 - 3 / 4 * x ^ (-(3 / 2) : ℝ) := by linarith
      positivity) tendsto_airyBiIntPref hdiv
  exact this

end Azurite.DLMF
