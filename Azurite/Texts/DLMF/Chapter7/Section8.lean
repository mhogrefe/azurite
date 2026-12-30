/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section7Barnes

@[expose] public section

/-!
# DLMF §7.8 Inequalities

Mills' ratio `M(x) = e^{x²} ∫_x^∞ e^{−t²} dt` (7.8.1, `millsRatio`) and its bounds 7.8.2–7.8.5,
the inequalities 7.8.6–7.8.8, and the monotonicity of `F(x)/√(1 − e^{−2x²})`.

**Method for 7.8.2–7.8.5.** For a candidate bound `g`, `h = e^{−x²} g − ∫_x^∞ e^{−t²} dt` has
`h′ = e^{−x²}(g′ − 2xg + 1)` and `h → 0` at `∞`. If `g′ − 2xg + 1 < 0` then `h > 0`, i.e.
`M < g` (`millsRatio_lt_of`), and if it is `> 0` then `g < M` (`lt_millsRatio_of`). For the
two bounds that are sharp at `x = 0` (upper 7.8.2, lower 7.8.3), `g′ − 2xg + 1` changes sign
once, and `h(0) = 0` (`pos_of_sign_change`).

**7.8.6–7.8.8.** 7.8.6 and 7.8.7 follow from derivative sign arguments. The monotonicity of
`F/√(1 − e^{−2x²})` reduces to the lower bound in 7.8.7. For 7.8.8 (Pólya),
`1 − e^{−4x²/π} − erf² x` has derivative `(4/√π) e^{−x²} P(x)` with `P` positive and then
negative; this follows from two applications of the sign-change lemma
`exists_sign_change`.
-/

open Real Filter Topology Set MeasureTheory
open scoped Interval

namespace Azurite.DLMF

/-! ### Mills' ratio -/

/-- `∫_x^∞ e^{−t²} dt`. -/
noncomputable def millsTail (x : ℝ) : ℝ := ∫ t in Ioi x, Real.exp (-t ^ 2)

/-- **DLMF 7.8.1**: Mills' ratio `M(x) = e^{x²} ∫_x^∞ e^{−t²} dt`. -/
noncomputable def millsRatio (x : ℝ) : ℝ := Real.exp (x ^ 2) * millsTail x

theorem integrable_exp_neg_sq_real : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

/-- `∫_x^∞ e^{−t²} dt = (√π/2) erfc x`. -/
theorem millsTail_eq (x : ℝ) : millsTail x = √π / 2 * BZ.erfc x := by
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hd : ∀ t, HasDerivAt (fun t => -(√π / 2 * BZ.erfc t)) (Real.exp (-t ^ 2)) t := by
    intro t
    refine (((hasDerivAt_BZ_erfc t).const_mul (√π / 2)).neg).congr_deriv ?_
    field_simp
  have hlim : Tendsto (fun t => -(√π / 2 * BZ.erfc t)) atTop (𝓝 (-(√π / 2 * 0))) :=
    (dlmf_7_3_F1_top.const_mul _).neg
  rw [millsTail, integral_Ioi_of_hasDerivAt_of_tendsto (hd x).continuousAt.continuousWithinAt
    (fun t _ => hd t) integrable_exp_neg_sq_real.integrableOn hlim]
  ring

theorem hasDerivAt_millsTail (x : ℝ) : HasDerivAt millsTail (-Real.exp (-x ^ 2)) x := by
  have h := ((hasDerivAt_BZ_erfc x).const_mul (√π / 2))
  have hf : millsTail = fun x => √π / 2 * BZ.erfc x := funext millsTail_eq
  rw [hf]
  convert h using 1
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

theorem tendsto_millsTail : Tendsto millsTail atTop (𝓝 0) := by
  have hf : millsTail = fun x => √π / 2 * BZ.erfc x := funext millsTail_eq
  rw [hf]
  simpa using dlmf_7_3_F1_top.const_mul (√π / 2)

theorem millsTail_zero : millsTail 0 = √π / 2 := by
  rw [millsTail_eq, dlmf_7_3_F1_zero, mul_one]

theorem millsRatio_zero : millsRatio 0 = √π / 2 := by
  simp [millsRatio, millsTail_zero]

/-! ### The comparison principle -/

/-- A function that is strictly decreasing on `[x₀, ∞)` and tends to `0` is positive there. -/
theorem pos_of_deriv_neg_tendsto_zero {h h' : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousOn h (Ici x₀))
    (hd : ∀ x, x₀ < x → HasDerivAt h (h' x) x) (hneg : ∀ x, x₀ < x → h' x < 0)
    (hlim : Tendsto h atTop (𝓝 0)) : ∀ x, x₀ ≤ x → 0 < h x := by
  have hanti : StrictAntiOn h (Ici x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x₀) hc fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x hx).deriv]
    exact hneg x hx
  intro x hx
  have h1 : 0 ≤ h (x + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hanti.antitoneOn (by simp only [mem_Ici]; linarith) (by simp only [mem_Ici]; linarith) hy
  have h2 : h (x + 1) < h x := hanti hx (by simp only [mem_Ici]; linarith) (by linarith)
  linarith

/-- If `h(x₀) = 0`, `h′ > 0` on `(x₀, a)`, `h′ < 0` on `(a, ∞)` and `h → 0`, then `h > 0` on
`(x₀, ∞)`. -/
theorem pos_of_sign_change {h h' : ℝ → ℝ} {x₀ a : ℝ} (hxa : x₀ < a) (h0 : h x₀ = 0)
    (hc : ContinuousOn h (Ici x₀)) (hd : ∀ x, x₀ < x → HasDerivAt h (h' x) x)
    (hpos : ∀ x, x₀ < x → x < a → 0 < h' x) (hneg : ∀ x, a < x → h' x < 0)
    (hlim : Tendsto h atTop (𝓝 0)) : ∀ x, x₀ < x → 0 < h x := by
  intro x hx
  rcases le_or_gt x a with hxa' | hxa'
  · have hmono : StrictMonoOn h (Icc x₀ a) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x₀ a) (hc.mono Icc_subset_Ici_self)
        fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y hy.1).deriv]
      exact hpos y hy.1 hy.2
    have := hmono ⟨le_rfl, hxa.le⟩ ⟨hx.le, hxa'⟩ hx
    rwa [h0] at this
  · exact pos_of_deriv_neg_tendsto_zero (hc.mono (Ici_subset_Ici.2 hxa.le))
      (fun y hy => hd y (hxa.trans hy)) hneg hlim x hxa'.le

theorem tendsto_exp_neg_sq_mul_of_bdd {g : ℝ → ℝ} {C : ℝ} (hg : ∀ᶠ x in atTop, |g x| ≤ C) :
    Tendsto (fun x => Real.exp (-x ^ 2) * g x) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  refine squeeze_zero_norm' ?_ (by simpa using he.mul_const C)
  filter_upwards [hg] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le

/-- The auxiliary function `h = e^{−x²} g − ∫_x^∞ e^{−t²}` and its derivative. -/
theorem hasDerivAt_mills_aux {g : ℝ → ℝ} {g' : ℝ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x => Real.exp (-x ^ 2) * g x - millsTail x)
      (Real.exp (-x ^ 2) * (g' - 2 * x * g x + 1)) x := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).neg).exp
    convert this using 1; simp
  convert (he.mul hg).sub (hasDerivAt_millsTail x) using 1
  ring

theorem millsRatio_lt_iff {g : ℝ → ℝ} {x : ℝ} :
    millsRatio x < g x ↔ 0 < Real.exp (-x ^ 2) * g x - millsTail x := by
  rw [millsRatio, sub_pos, ← mul_lt_mul_iff_of_pos_left (Real.exp_pos (-x ^ 2)), ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Upper bounds for `M`**: if `g′ − 2xg + 1 < 0` on `(x₀, ∞)` and `e^{−x²} g → 0`, then
`M < g` on `[x₀, ∞)`. -/
theorem millsRatio_lt_of {g g' : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousOn g (Ici x₀))
    (hd : ∀ x, x₀ < x → HasDerivAt g (g' x) x) (hL : ∀ x, x₀ < x → g' x - 2 * x * g x + 1 < 0)
    (hlim : Tendsto (fun x => Real.exp (-x ^ 2) * g x) atTop (𝓝 0)) :
    ∀ x, x₀ ≤ x → millsRatio x < g x := by
  intro x hx
  rw [millsRatio_lt_iff]
  refine pos_of_deriv_neg_tendsto_zero (h := fun x => Real.exp (-x ^ 2) * g x - millsTail x)
    (h' := fun x => Real.exp (-x ^ 2) * (g' x - 2 * x * g x + 1)) ?_
    (fun y hy => hasDerivAt_mills_aux (hd y hy))
    (fun y hy => mul_neg_of_pos_of_neg (Real.exp_pos _) (hL y hy)) ?_ x hx
  · exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2)).continuousOn.mul hc).sub
      (fun y _ => (hasDerivAt_millsTail y).continuousAt.continuousWithinAt)
  · simpa using hlim.sub tendsto_millsTail

/-- **Lower bounds for `M`**: if `g′ − 2xg + 1 > 0` on `(x₀, ∞)` and `e^{−x²} g → 0`, then
`g < M` on `[x₀, ∞)`. -/
theorem lt_millsRatio_of {g g' : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousOn g (Ici x₀))
    (hd : ∀ x, x₀ < x → HasDerivAt g (g' x) x) (hL : ∀ x, x₀ < x → 0 < g' x - 2 * x * g x + 1)
    (hlim : Tendsto (fun x => Real.exp (-x ^ 2) * g x) atTop (𝓝 0)) :
    ∀ x, x₀ ≤ x → g x < millsRatio x := by
  intro x hx
  have key : 0 < millsTail x - Real.exp (-x ^ 2) * g x := by
    refine pos_of_deriv_neg_tendsto_zero (h := fun x => millsTail x - Real.exp (-x ^ 2) * g x)
      (h' := fun x => -(Real.exp (-x ^ 2) * (g' x - 2 * x * g x + 1))) ?_
      (fun y hy => by
        have := (hasDerivAt_mills_aux (hd y hy)).neg
        convert this using 1
        funext z; simp only [Pi.neg_apply]; ring)
      (fun y hy => neg_neg_of_pos (mul_pos (Real.exp_pos _) (hL y hy))) ?_ x hx
    · have hT : ContinuousOn millsTail (Ici x₀) :=
        fun y _ => (hasDerivAt_millsTail y).continuousAt.continuousWithinAt
      exact hT.sub ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2)).continuousOn.mul hc)
    · simpa using tendsto_millsTail.sub hlim
  have h2 : g x = Real.exp (x ^ 2) * (Real.exp (-x ^ 2) * g x) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h2, millsRatio]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

theorem lt_millsRatio_iff {g : ℝ → ℝ} {x : ℝ} :
    g x < millsRatio x ↔ 0 < millsTail x - Real.exp (-x ^ 2) * g x := by
  rw [millsRatio, sub_pos, ← mul_lt_mul_iff_of_pos_left (Real.exp_pos (-x ^ 2)), ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Square-root bounds (7.8.2) -/

theorem hasDerivAt_sqrt_sq_add_const {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun x : ℝ => √(x ^ 2 + c)) (x / √(x ^ 2 + c)) x := by
  have hpos : 0 < x ^ 2 + c := by positivity
  have := ((hasDerivAt_pow 2 x).add_const c).sqrt hpos.ne'
  refine this.congr_deriv ?_
  have : √(x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
  field_simp

/-- `g_c(x) = (√(x²+c) − x)/c = 1/(x + √(x²+c))`. -/
noncomputable def millsSqrt (c x : ℝ) : ℝ := (√(x ^ 2 + c) - x) / c

theorem millsSqrt_eq {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    millsSqrt c x = 1 / (x + √(x ^ 2 + c)) := by
  have hs : 0 < √(x ^ 2 + c) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
  rw [millsSqrt, eq_div_iff (by linarith), div_mul_eq_mul_div, div_eq_iff hc.ne']
  linear_combination hs2

theorem hasDerivAt_millsSqrt {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (millsSqrt c) ((x / √(x ^ 2 + c) - 1) / c) x :=
  ((hasDerivAt_sqrt_sq_add_const hc x).sub (hasDerivAt_id x)).div_const c

/-- `g′ − 2xg + 1 = (√(x²+c)(2x² + c − 1) − 2x³ − (2c − 1)x)/(c√(x²+c))` for `g = millsSqrt c`. -/
theorem millsSqrt_L {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (x / √(x ^ 2 + c) - 1) / c - 2 * x * millsSqrt c x + 1 =
      (√(x ^ 2 + c) * (2 * x ^ 2 + c - 1) - 2 * x ^ 3 - (2 * c - 1) * x) /
        (c * √(x ^ 2 + c)) := by
  have hs : 0 < √(x ^ 2 + c) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
  rw [millsSqrt]
  field_simp
  linear_combination (-(2 : ℝ) * x) * hs2

/-- The sign of the numerator: it is the sign of `c(c−1)² − c(2−c)x²` (`1 ≤ c`, `x ≥ 0`). -/
theorem millsSqrt_sign {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    (0 < c * (c - 1) ^ 2 - c * (2 - c) * x ^ 2 →
      0 < √(x ^ 2 + c) * (2 * x ^ 2 + c - 1) - 2 * x ^ 3 - (2 * c - 1) * x) ∧
    (c * (c - 1) ^ 2 - c * (2 - c) * x ^ 2 < 0 →
      √(x ^ 2 + c) * (2 * x ^ 2 + c - 1) - 2 * x ^ 3 - (2 * c - 1) * x < 0) := by
  set s := √(x ^ 2 + c)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
  have hA : 0 ≤ s * (2 * x ^ 2 + c - 1) := mul_nonneg hs (by nlinarith)
  have hB : 0 ≤ 2 * x ^ 3 + (2 * c - 1) * x :=
    add_nonneg (by positivity) (mul_nonneg (by linarith) hx)
  have hD : (s * (2 * x ^ 2 + c - 1)) ^ 2 - (2 * x ^ 3 + (2 * c - 1) * x) ^ 2 =
      c * (c - 1) ^ 2 - c * (2 - c) * x ^ 2 := by
    rw [mul_pow, hs2]; ring
  constructor
  · intro hpos
    have : 2 * x ^ 3 + (2 * c - 1) * x < s * (2 * x ^ 2 + c - 1) :=
      lt_of_pow_lt_pow_left₀ 2 hA (by linarith)
    linarith
  · intro hneg
    have : s * (2 * x ^ 2 + c - 1) < 2 * x ^ 3 + (2 * c - 1) * x :=
      lt_of_pow_lt_pow_left₀ 2 hB (by linarith)
    linarith

theorem millsSqrt_bdd {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : |millsSqrt c x| ≤ √c / c := by
  have hs2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt (by positivity)
  have hsc : √c ^ 2 = c := Real.sq_sqrt hc.le
  have h1 : x ≤ √(x ^ 2 + c) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : √(x ^ 2 + c) ≤ x + √c := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sqrt_nonneg c]
  rw [millsSqrt, abs_div, abs_of_nonneg (by linarith), abs_of_pos hc]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

theorem tendsto_millsSqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => Real.exp (-x ^ 2) * millsSqrt c x) atTop (𝓝 0) :=
  tendsto_exp_neg_sq_mul_of_bdd (C := √c / c)
    ((eventually_ge_atTop 0).mono fun _ hx => millsSqrt_bdd hc hx)

/-- **7.8.2** (lower bound): `1/(x + √(x²+2)) < M(x)`, `x ≥ 0`. -/
theorem dlmf_7_8_2_lower {x : ℝ} (hx : 0 ≤ x) : 1 / (x + √(x ^ 2 + 2)) < millsRatio x := by
  rw [← millsSqrt_eq two_pos hx]
  refine lt_millsRatio_of (g := millsSqrt 2) (x₀ := 0)
    (fun y _ => (hasDerivAt_millsSqrt two_pos y).continuousAt.continuousWithinAt)
    (fun y _ => hasDerivAt_millsSqrt two_pos y) (fun y hy => ?_) (tendsto_millsSqrt two_pos) x hx
  rw [millsSqrt_L two_pos]
  have hs : 0 < √(y ^ 2 + 2) := Real.sqrt_pos.2 (by positivity)
  exact div_pos ((millsSqrt_sign (by norm_num) hy.le).1 (by norm_num)) (by positivity)

theorem four_div_pi_bounds : 1 < 4 / π ∧ 4 / π < 2 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

theorem sqrt_four_div_pi : √(4 / π) / (4 / π) = √π / 2 := by
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hpi : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  field_simp
  linear_combination (-1 : ℝ) * hpi

/-- **7.8.2** (upper bound): `M(x) ≤ 1/(x + √(x² + 4/π))`, `x ≥ 0` (strict for `x > 0`). -/
theorem dlmf_7_8_2_upper {x : ℝ} (hx : 0 ≤ x) : millsRatio x ≤ 1 / (x + √(x ^ 2 + 4 / π)) := by
  set c := 4 / π with hcdef
  obtain ⟨hc1, hc2⟩ := four_div_pi_bounds
  have hc : 0 < c := by linarith
  rw [← millsSqrt_eq hc hx]
  rcases hx.eq_or_lt with rfl | hx
  · rw [millsRatio_zero, millsSqrt]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sub_zero]
    rw [sqrt_four_div_pi]
  refine le_of_lt (millsRatio_lt_iff.2 ?_)
  set a := (c - 1) / √(2 - c)
  have hsa : 0 < √(2 - c) := Real.sqrt_pos.2 (by linarith)
  have ha : 0 < a := div_pos (by linarith) hsa
  have ha2 : a ^ 2 = (c - 1) ^ 2 / (2 - c) := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
  refine pos_of_sign_change (h := fun x => Real.exp (-x ^ 2) * millsSqrt c x - millsTail x)
    (h' := fun x => Real.exp (-x ^ 2) * ((x / √(x ^ 2 + c) - 1) / c - 2 * x * millsSqrt c x + 1))
    ha ?_ ?_ (fun y _ => hasDerivAt_mills_aux (hasDerivAt_millsSqrt hc y)) ?_ ?_ ?_ x hx
  · simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.exp_zero, one_mul, millsTail_zero, millsSqrt, zero_add, sub_zero]
    rw [sqrt_four_div_pi, sub_self]
  · exact fun y _ =>
      (hasDerivAt_mills_aux (hasDerivAt_millsSqrt hc y)).continuousAt.continuousWithinAt
  · intro y hy hya
    refine mul_pos (Real.exp_pos _) ?_
    rw [millsSqrt_L hc]
    have hs : 0 < √(y ^ 2 + c) := Real.sqrt_pos.2 (by positivity)
    refine div_pos ((millsSqrt_sign hc1.le hy.le).1 ?_) (by positivity)
    have : y ^ 2 < a ^ 2 := pow_lt_pow_left₀ hya hy.le two_ne_zero
    rw [ha2, lt_div_iff₀ (by linarith)] at this
    nlinarith
  · intro y hya
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    rw [millsSqrt_L hc]
    have hy : 0 < y := ha.trans hya
    have hs : 0 < √(y ^ 2 + c) := Real.sqrt_pos.2 (by positivity)
    refine div_neg_of_neg_of_pos ((millsSqrt_sign hc1.le hy.le).2 ?_) (by positivity)
    have : a ^ 2 < y ^ 2 := pow_lt_pow_left₀ hya ha.le two_ne_zero
    rw [ha2, div_lt_iff₀ (by linarith)] at this
    nlinarith
  · simpa using (tendsto_millsSqrt hc).sub tendsto_millsTail

/-- **7.8.2**: `1/(x + √(x²+2)) < M(x) ≤ 1/(x + √(x² + 4/π))`, `x ≥ 0`. -/
theorem dlmf_7_8_2 {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + √(x ^ 2 + 2)) < millsRatio x ∧ millsRatio x ≤ 1 / (x + √(x ^ 2 + 4 / π)) :=
  ⟨dlmf_7_8_2_lower hx, dlmf_7_8_2_upper hx⟩

/-! ### 7.8.3 -/

theorem hasDerivAt_inv_lin {a b y : ℝ} (h : a * y + b ≠ 0) :
    HasDerivAt (fun y => (a * y + b)⁻¹) (-a / (a * y + b) ^ 2) y := by
  convert (((hasDerivAt_id y).const_mul a).add_const b).inv h using 1
  · rfl
  · simp

/-- **7.8.3** (lower bound): `√π/(2√π x + 2) ≤ M(x)`, `x ≥ 0` (strict for `x > 0`). -/
theorem dlmf_7_8_3_lower {x : ℝ} (hx : 0 ≤ x) : √π / (2 * √π * x + 2) ≤ millsRatio x := by
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hpi : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  set k := 2 / √π with hk
  have hkpos : 0 < k := by positivity
  have hk2 : k ^ 2 < 2 := by
    rw [hk, div_pow, hpi, div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  set g : ℝ → ℝ := fun y => (2 * y + k)⁻¹ with hg
  have hgeq : √π / (2 * √π * x + 2) = g x := by
    simp only [hg, hk]; field_simp
  rw [hgeq]
  have hden : ∀ y : ℝ, 0 ≤ y → 2 * y + k ≠ 0 := fun y hy => by positivity
  have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt g (-2 / (2 * y + k) ^ 2) y :=
    fun y hy => hasDerivAt_inv_lin (hden y hy)
  have hL : ∀ y : ℝ, 0 ≤ y → -2 / (2 * y + k) ^ 2 - 2 * y * g y + 1 =
      (k ^ 2 + 2 * k * y - 2) / (2 * y + k) ^ 2 := by
    intro y hy
    have := hden y hy
    simp only [hg]; field_simp; ring
  rcases hx.eq_or_lt with rfl | hx
  · rw [millsRatio_zero]; simp only [hg, hk, mul_zero, zero_add, inv_div, le_refl]
  refine le_of_lt (lt_millsRatio_iff.2 ?_)
  set a := (2 - k ^ 2) / (2 * k)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  refine pos_of_sign_change (h := fun y => millsTail y - Real.exp (-y ^ 2) * g y)
    (h' := fun y => -(Real.exp (-y ^ 2) * (-2 / (2 * y + k) ^ 2 - 2 * y * g y + 1)))
    ha ?_ ?_ (fun y hy => ?_) (fun y hy hya => ?_) (fun y hya => ?_) ?_ x hx
  · simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.exp_zero, one_mul, millsTail_zero, hg, mul_zero, zero_add, hk, inv_div, sub_self]
  · exact fun y hy => ((hasDerivAt_millsTail y).continuousAt.sub (((by fun_prop :
      Continuous fun y : ℝ => Real.exp (-y ^ 2)).continuousAt).mul
        (hd y hy).continuousAt)).continuousWithinAt
  · have := (hasDerivAt_mills_aux (hd y hy.le)).neg
    convert this using 1
    funext z; simp only [Pi.neg_apply]; ring
  · rw [hL y hy.le, neg_pos]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos ?_ (by positivity))
    have : 2 * k * y < 2 * k * a := mul_lt_mul_of_pos_left hya (by positivity)
    rw [show 2 * k * a = 2 - k ^ 2 by simp only [a]; field_simp] at this
    linarith
  · have hy : 0 < y := ha.trans hya
    rw [hL y hy.le, neg_lt_zero]
    refine mul_pos (Real.exp_pos _) (div_pos ?_ (by positivity))
    have : 2 * k * a < 2 * k * y := mul_lt_mul_of_pos_left hya (by positivity)
    rw [show 2 * k * a = 2 - k ^ 2 by simp only [a]; field_simp] at this
    linarith
  · have hb : Tendsto (fun y => Real.exp (-y ^ 2) * g y) atTop (𝓝 0) := by
      refine tendsto_exp_neg_sq_mul_of_bdd (C := k⁻¹) ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      simp only [hg]
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ hkpos (by linarith)
    simpa using tendsto_millsTail.sub hb

/-- **7.8.3** (upper bound): `M(x) < 1/(x + 1)`, `x ≥ 0`. -/
theorem dlmf_7_8_3_upper {x : ℝ} (hx : 0 ≤ x) : millsRatio x < 1 / (x + 1) := by
  rw [one_div]
  have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt (fun y : ℝ => (1 * y + 1)⁻¹) (-1 / (1 * y + 1) ^ 2) y :=
    fun y hy => hasDerivAt_inv_lin (by positivity)
  have := millsRatio_lt_of (g := fun y : ℝ => (1 * y + 1)⁻¹) (x₀ := 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => hd y hy.le)
    (fun y hy => by
      have : (1 * y + 1) ≠ 0 := by positivity
      rw [show -1 / (1 * y + 1) ^ 2 - 2 * y * (1 * y + 1)⁻¹ + 1 = -(y ^ 2 / (y + 1) ^ 2) by
        field_simp; ring]
      exact neg_neg_of_pos (by positivity))
    (tendsto_exp_neg_sq_mul_of_bdd (C := 1) ((eventually_ge_atTop 0).mono fun y hy => by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith))) x hx
  simpa using this

/-- **7.8.3**: `√π/(2√π x + 2) ≤ M(x) < 1/(x + 1)`, `x ≥ 0`. -/
theorem dlmf_7_8_3 {x : ℝ} (hx : 0 ≤ x) :
    √π / (2 * √π * x + 2) ≤ millsRatio x ∧ millsRatio x < 1 / (x + 1) :=
  ⟨dlmf_7_8_3_lower hx, dlmf_7_8_3_upper hx⟩

/-! ### 7.8.4 -/

theorem three_mul_add_sqrt_pos {y : ℝ} (hy : -(√2 / 2) < y) : 0 < 3 * y + √(y ^ 2 + 4) := by
  have hs2 : √(y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs : 0 < √(y ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  rcases le_or_gt 0 y with h | h
  · positivity
  · have h22 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hy2 : y ^ 2 < 1 / 2 := by
      have : (-y) ^ 2 < (√2 / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      rw [h22] at this; nlinarith
    nlinarith

/-- **7.8.4**: `M(x) < 2/(3x + √(x² + 4))`, `x > −√2/2`. -/
theorem dlmf_7_8_4 {x : ℝ} (hx : -(√2 / 2) < x) : millsRatio x < 2 / (3 * x + √(x ^ 2 + 4)) := by
  set g : ℝ → ℝ := fun y => 2 * (3 * y + √(y ^ 2 + 4))⁻¹ with hg
  have hd : ∀ y : ℝ, -(√2 / 2) < y → HasDerivAt g
      (2 * (-(3 + y / √(y ^ 2 + 4)) / (3 * y + √(y ^ 2 + 4)) ^ 2)) y := by
    intro y hy
    have h1 := ((((hasDerivAt_id y).const_mul 3).add
      (hasDerivAt_sqrt_sq_add_const (by norm_num) y)).inv
        (three_mul_add_sqrt_pos hy).ne').const_mul 2
    simpa using h1
  have := millsRatio_lt_of (g := g) (x₀ := x)
    (fun y hy => (hd y (lt_of_lt_of_le hx hy)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy)) (fun y hy => ?_) ?_ x le_rfl
  · simpa [hg, div_eq_mul_inv] using this
  · have hy := hx.trans hy
    have hp := three_mul_add_sqrt_pos hy
    have hs : 0 < √(y ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
    have hs2 : √(y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hkey : 2 * (-(3 + y / √(y ^ 2 + 4)) / (3 * y + √(y ^ 2 + 4)) ^ 2) - 2 * y * g y + 1 =
        2 * (y ^ 3 + 3 * y - √(y ^ 2 + 4) * (1 + y ^ 2)) /
          (√(y ^ 2 + 4) * (3 * y + √(y ^ 2 + 4)) ^ 2) := by
      simp only [hg]
      field_simp
      linear_combination (√(y ^ 2 + 4) + 2 * y) * hs2
    rw [hkey]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hA : 0 ≤ √(y ^ 2 + 4) * (1 + y ^ 2) := by positivity
    have : |y ^ 3 + 3 * y| < √(y ^ 2 + 4) * (1 + y ^ 2) := by
      refine abs_lt_of_sq_lt_sq ?_ hA
      rw [mul_pow, hs2]; nlinarith [sq_nonneg y]
    linarith [le_abs_self (y ^ 3 + 3 * y)]
  · refine tendsto_exp_neg_sq_mul_of_bdd (C := 2) ?_
    filter_upwards [eventually_ge_atTop 1] with y hy
    have hy' : -(√2 / 2) < y := by linarith [Real.sqrt_nonneg 2]
    have hp := three_mul_add_sqrt_pos hy'
    simp only [hg]
    rw [abs_of_pos (by positivity)]
    have : 1 ≤ 3 * y + √(y ^ 2 + 4) := by linarith [Real.sqrt_nonneg (y ^ 2 + 4)]
    have := inv_le_one_of_one_le₀ this
    linarith

/-! ### 7.8.5 -/

/-- `x(2x²+5)/(4x⁴+12x²+3) < M(x)`, `x ≥ 0`. -/
theorem lt_millsRatio_rat {x : ℝ} (hx : 0 ≤ x) :
    x * (2 * x ^ 2 + 5) / (4 * x ^ 4 + 12 * x ^ 2 + 3) < millsRatio x := by
  have hq : ∀ y : ℝ, 0 < 4 * y ^ 4 + 12 * y ^ 2 + 3 := fun y => by positivity
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y * (2 * y ^ 2 + 5) / (4 * y ^ 4 + 12 * y ^ 2 + 3))
      ((((2 * y ^ 2 + 5) + y * (4 * y)) * (4 * y ^ 4 + 12 * y ^ 2 + 3) -
        y * (2 * y ^ 2 + 5) * (16 * y ^ 3 + 24 * y)) / (4 * y ^ 4 + 12 * y ^ 2 + 3) ^ 2) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => y * (2 * y ^ 2 + 5)) ((2 * y ^ 2 + 5) + y * (4 * y)) y := by
      refine ((hasDerivAt_id y).mul (((hasDerivAt_pow 2 y).const_mul 2).add_const 5)).congr_deriv ?_
      simp only [id, Nat.reduceSub, Nat.cast_ofNat, pow_one, one_mul]; ring
    have h2 : HasDerivAt (fun y : ℝ => 4 * y ^ 4 + 12 * y ^ 2 + 3) (16 * y ^ 3 + 24 * y) y := by
      refine ((((hasDerivAt_pow 4 y).const_mul 4).add
        ((hasDerivAt_pow 2 y).const_mul 12)).add_const 3).congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring
    exact h1.div h2 (hq y).ne'
  refine lt_millsRatio_of (x₀ := 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => hd y) (fun y _ => ?_) ?_ x hx
  · have := hq y
    rw [show (((2 * y ^ 2 + 5) + y * (4 * y)) * (4 * y ^ 4 + 12 * y ^ 2 + 3) -
        y * (2 * y ^ 2 + 5) * (16 * y ^ 3 + 24 * y)) / (4 * y ^ 4 + 12 * y ^ 2 + 3) ^ 2 -
        2 * y * (y * (2 * y ^ 2 + 5) / (4 * y ^ 4 + 12 * y ^ 2 + 3)) + 1 =
        24 / (4 * y ^ 4 + 12 * y ^ 2 + 3) ^ 2 by field_simp; ring]
    positivity
  · refine tendsto_exp_neg_sq_mul_of_bdd (C := 2) ?_
    filter_upwards [eventually_ge_atTop 1] with y hy
    have := hq y
    rw [abs_of_nonneg (by positivity), div_le_iff₀ this]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2), pow_le_pow_left₀ zero_le_one hy 3]

/-- `M(x) < (2x⁴+9x²+4)/(x(4x⁴+20x²+15))`, `x > 0`. -/
theorem millsRatio_lt_rat {x : ℝ} (hx : 0 < x) :
    millsRatio x < (2 * x ^ 4 + 9 * x ^ 2 + 4) / (x * (4 * x ^ 4 + 20 * x ^ 2 + 15)) := by
  have hq : ∀ y : ℝ, 0 < y → 0 < y * (4 * y ^ 4 + 20 * y ^ 2 + 15) := fun y hy => by positivity
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt
      (fun y => (2 * y ^ 4 + 9 * y ^ 2 + 4) / (y * (4 * y ^ 4 + 20 * y ^ 2 + 15)))
      (((8 * y ^ 3 + 18 * y) * (y * (4 * y ^ 4 + 20 * y ^ 2 + 15)) -
        (2 * y ^ 4 + 9 * y ^ 2 + 4) * (20 * y ^ 4 + 60 * y ^ 2 + 15)) /
          (y * (4 * y ^ 4 + 20 * y ^ 2 + 15)) ^ 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 4 + 9 * y ^ 2 + 4) (8 * y ^ 3 + 18 * y) y := by
      refine ((((hasDerivAt_pow 4 y).const_mul 2).add
        ((hasDerivAt_pow 2 y).const_mul 9)).add_const 4).congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring
    have h2 : HasDerivAt (fun y : ℝ => y * (4 * y ^ 4 + 20 * y ^ 2 + 15))
        (20 * y ^ 4 + 60 * y ^ 2 + 15) y := by
      refine ((hasDerivAt_id y).mul ((((hasDerivAt_pow 4 y).const_mul 4).add
        ((hasDerivAt_pow 2 y).const_mul 20)).add_const 15)).congr_deriv ?_
      simp only [id, Nat.reduceSub, Nat.cast_ofNat, pow_one, one_mul, Pi.add_apply]; ring
    exact h1.div h2 (hq y hy).ne'
  refine millsRatio_lt_of (x₀ := x)
    (fun y hy => (hd y (hx.trans_le hy)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy)) (fun y hy => ?_) ?_ x le_rfl
  · have hy := hx.trans hy
    have := hq y hy
    rw [show ((8 * y ^ 3 + 18 * y) * (y * (4 * y ^ 4 + 20 * y ^ 2 + 15)) -
        (2 * y ^ 4 + 9 * y ^ 2 + 4) * (20 * y ^ 4 + 60 * y ^ 2 + 15)) /
          (y * (4 * y ^ 4 + 20 * y ^ 2 + 15)) ^ 2 -
        2 * y * ((2 * y ^ 4 + 9 * y ^ 2 + 4) / (y * (4 * y ^ 4 + 20 * y ^ 2 + 15))) + 1 =
        -(60 / (y ^ 2 * (4 * y ^ 4 + 20 * y ^ 2 + 15) ^ 2)) by
      have : y ≠ 0 := hy.ne'
      field_simp; ring]
    exact neg_neg_of_pos (by positivity)
  · refine tendsto_exp_neg_sq_mul_of_bdd (C := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with y hy
    have := hq y (by linarith)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ this]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2), pow_le_pow_left₀ zero_le_one hy 5,
      pow_le_pow_left₀ zero_le_one hy 3]

/-- **7.8.5**: `x²/(2x²+1) ≤ x²(2x²+5)/(4x⁴+12x²+3) ≤ x M(x) < (2x⁴+9x²+4)/(4x⁴+20x²+15)
< (x²+1)/(2x²+3)`, `x ≥ 0`. -/
theorem dlmf_7_8_5 {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * x ^ 2 + 1) ≤ x ^ 2 * (2 * x ^ 2 + 5) / (4 * x ^ 4 + 12 * x ^ 2 + 3) ∧
    x ^ 2 * (2 * x ^ 2 + 5) / (4 * x ^ 4 + 12 * x ^ 2 + 3) ≤ x * millsRatio x ∧
    x * millsRatio x < (2 * x ^ 4 + 9 * x ^ 2 + 4) / (4 * x ^ 4 + 20 * x ^ 2 + 15) ∧
    (2 * x ^ 4 + 9 * x ^ 2 + 4) / (4 * x ^ 4 + 20 * x ^ 2 + 15) <
      (x ^ 2 + 1) / (2 * x ^ 2 + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  · have := lt_millsRatio_rat hx
    have h := mul_le_mul_of_nonneg_left this.le hx
    calc x ^ 2 * (2 * x ^ 2 + 5) / (4 * x ^ 4 + 12 * x ^ 2 + 3)
        = x * (x * (2 * x ^ 2 + 5) / (4 * x ^ 4 + 12 * x ^ 2 + 3)) := by ring
      _ ≤ x * millsRatio x := h
  · rcases hx.eq_or_lt with rfl | hx
    · simp
    · have := mul_lt_mul_of_pos_left (millsRatio_lt_rat hx) hx
      calc x * millsRatio x < x * ((2 * x ^ 4 + 9 * x ^ 2 + 4) /
            (x * (4 * x ^ 4 + 20 * x ^ 2 + 15))) := this
        _ = _ := by field_simp
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

/-! ### Calculus helpers -/

/-- `f(0) = 0` and `f′ > 0` on `(0, ∞)` give `f > 0` on `(0, ∞)`. -/
theorem pos_of_deriv_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < x → 0 < f' x) : ∀ x, 0 < x → 0 < f x := by
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x (le_of_lt hx)).deriv]
    exact hpos x hx
  intro x hx
  have := hmono (mem_Ici.2 le_rfl) (le_of_lt hx) hx
  rwa [h0] at this

/-- A function vanishing at `0` that increases on `(0, a)`, then decreases and becomes
negative, changes sign exactly once. -/
theorem exists_sign_change {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) (hpos : ∀ x, 0 < x → x < a → 0 < f' x)
    (hneg : ∀ x, a < x → f' x < 0) (hev : ∃ y, a < y ∧ f y < 0) :
    ∃ b, a < b ∧ (∀ x, 0 < x → x < b → 0 < f x) ∧ (∀ x, b < x → f x < 0) := by
  have hc : ∀ x, 0 ≤ x → ContinuousAt f x := fun x hx => (hd x hx).continuousAt
  have hmono : StrictMonoOn f (Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a)
      (fun x hx => (hc x hx.1).continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x (le_of_lt hx.1)).deriv]
    exact hpos x hx.1 hx.2
  have hanti : StrictAntiOn f (Ici a) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici a)
      (fun x hx => (hc x (ha.le.trans hx)).continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x (ha.le.trans (le_of_lt hx))).deriv]
    exact hneg x hx
  have hfa : 0 < f a := by
    have := hmono ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
    rwa [h0] at this
  obtain ⟨y, hay, hy⟩ := hev
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' hay.le
    (fun x hx => (hc x (ha.le.trans hx.1)).continuousWithinAt) ⟨hy.le, hfa.le⟩
  have hab : a < b := lt_of_le_of_ne hb.1 fun h => by rw [← h] at hfb; linarith
  refine ⟨b, hab, fun x hx hxb => ?_, fun x hxb => ?_⟩
  · rcases le_or_gt x a with hxa | hxa
    · have := hmono ⟨le_rfl, ha.le⟩ ⟨hx.le, hxa⟩ hx
      rwa [h0] at this
    · have := hanti (le_of_lt hxa) hb.1 hxb
      rwa [hfb] at this
  · have := hanti hb.1 (hab.le.trans (le_of_lt hxb)) hxb
    rwa [hfb] at this

theorem hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

/-- `e^{ax²}` has derivative `e^{ax²} · 2ax`. -/
theorem hasDerivAt_exp_mul_sq (a x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (a * x ^ 2)) (Real.exp (a * x ^ 2) * (a * (2 * x))) x :=
  ((hasDerivAt_sq' x).const_mul a).exp

/-- `∫_0^x e^{at²} dt` has derivative `e^{ax²}`. -/
theorem hasDerivAt_integral_exp_mul_sq (a x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, Real.exp (a * t ^ 2)) (Real.exp (a * x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ => Real.exp (a * t ^ 2)).integral_hasStrictDerivAt
    0 x).hasDerivAt

/-! ### 7.8.6 -/

/-- **7.8.6**: `∫_0^x e^{at²} dt < (2e^{ax²} + ax² − 2)/(3ax)`, `a, x > 0`. -/
theorem dlmf_7_8_6 {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, Real.exp (a * t ^ 2) <
      (2 * Real.exp (a * x ^ 2) + a * x ^ 2 - 2) / (3 * a * x) := by
  set G := fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (a * t ^ 2) with hG
  have hGd : ∀ x, HasDerivAt G (Real.exp (a * x ^ 2)) x := hasDerivAt_integral_exp_mul_sq a
  have hG0 : G 0 = 0 := by simp [hG]
  have hE := hasDerivAt_exp_mul_sq a
  -- `ψ = (ax² − 1)e^{ax²} + 1 > 0`
  have hψ : ∀ x, 0 < x → 0 < (a * x ^ 2 - 1) * Real.exp (a * x ^ 2) + 1 := by
    refine pos_of_deriv_pos (f := fun x => (a * x ^ 2 - 1) * Real.exp (a * x ^ 2) + 1)
      (f' := fun x => 2 * a ^ 2 * x ^ 3 * Real.exp (a * x ^ 2)) (by simp)
      (fun x _ => ?_) (fun x hx => by positivity)
    exact (((((hasDerivAt_sq' x).const_mul a).sub_const 1).mul (hE x)).add_const 1).congr_deriv
      (by ring)
  -- `φ′ = (ax e^{ax²} + 2ax)/3 − aG > 0`
  have hφ' : ∀ x, 0 < x → 0 < (a * x * Real.exp (a * x ^ 2) + 2 * a * x) / 3 - a * G x := by
    refine pos_of_deriv_pos
      (f := fun x => (a * x * Real.exp (a * x ^ 2) + 2 * a * x) / 3 - a * G x)
      (f' := fun x => 2 * a / 3 * ((a * x ^ 2 - 1) * Real.exp (a * x ^ 2) + 1))
      (by simp [hG0]) (fun x _ => ?_) (fun x hx => by have := hψ x hx; positivity)
    exact (((((hasDerivAt_id' x).const_mul a).mul (hE x)).add
      ((hasDerivAt_id' x).const_mul (2 * a))).div_const 3).sub ((hGd x).const_mul a) |>.congr_deriv
      (by ring)
  -- `φ = (2e^{ax²} + ax² − 2)/3 − axG > 0`
  have hφ : ∀ x, 0 < x → 0 < (2 * Real.exp (a * x ^ 2) + a * x ^ 2 - 2) / 3 - a * x * G x := by
    refine pos_of_deriv_pos
      (f := fun x => (2 * Real.exp (a * x ^ 2) + a * x ^ 2 - 2) / 3 - a * x * G x)
      (f' := fun x => (a * x * Real.exp (a * x ^ 2) + 2 * a * x) / 3 - a * G x)
      (by simp [hG0]) (fun x _ => ?_) hφ'
    exact (((((hE x).const_mul 2).add ((hasDerivAt_sq' x).const_mul a)).sub_const 2).div_const
      3).sub (((hasDerivAt_id' x).const_mul a).mul (hGd x)) |>.congr_deriv (by ring)
  have h := hφ x hx
  have hGx : G x = ∫ t in (0 : ℝ)..x, Real.exp (a * t ^ 2) := rfl
  rw [lt_div_iff₀ (by positivity), ← hGx]
  linarith

/-! ### 7.8.7 and the monotonicity of `F/√(1 − e^{−2x²})` -/

/-- `∫_0^x e^{t²} dt` (`= e^{x²} F(x)`). -/
noncomputable def expSqInt (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

theorem hasDerivAt_expSqInt (x : ℝ) : HasDerivAt expSqInt (Real.exp (x ^ 2)) x := by
  show HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)) _ x
  simpa using hasDerivAt_integral_exp_mul_sq 1 x

theorem expSqInt_zero : expSqInt 0 = 0 := by simp [expSqInt]

theorem hasDerivAt_exp_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x :=
  (hasDerivAt_sq' x).exp

theorem hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x :=
  (hasDerivAt_sq' x).neg.exp

/-- `sinh(x²) < x ∫_0^x e^{t²} dt`, `x > 0`. -/
theorem sinh_lt_mul_expSqInt {x : ℝ} (hx : 0 < x) : Real.sinh (x ^ 2) < x * expSqInt x := by
  have hω : ∀ x, 0 < x → 0 < expSqInt x - x * Real.exp (-x ^ 2) := by
    refine pos_of_deriv_pos (f := fun x => expSqInt x - x * Real.exp (-x ^ 2))
      (f' := fun x => Real.exp (x ^ 2) - Real.exp (-x ^ 2) + 2 * x ^ 2 * Real.exp (-x ^ 2))
      (by simp [expSqInt_zero]) (fun x _ => ?_) (fun x hx => ?_)
    · exact ((hasDerivAt_expSqInt x).sub
        ((hasDerivAt_id' x).mul (hasDerivAt_exp_neg_sq x))).congr_deriv
        (by ring)
    · have : Real.exp (-x ^ 2) < Real.exp (x ^ 2) := Real.exp_lt_exp.2 (by nlinarith)
      have : 0 < 2 * x ^ 2 * Real.exp (-x ^ 2) := by positivity
      linarith
  have hχ : ∀ x, 0 < x → 0 < x * expSqInt x - Real.sinh (x ^ 2) := by
    refine pos_of_deriv_pos (f := fun x => x * expSqInt x - Real.sinh (x ^ 2))
      (f' := fun x => expSqInt x - x * Real.exp (-x ^ 2))
      (by simp [expSqInt_zero]) (fun x _ => ?_) hω
    refine (((hasDerivAt_id' x).mul (hasDerivAt_expSqInt x)).sub
      ((Real.hasDerivAt_sinh (x ^ 2)).comp x (hasDerivAt_sq' x))).congr_deriv ?_
    rw [Real.cosh_eq]
    ring
  linarith [hχ x hx]

/-- `x ∫_0^x e^{t²} dt < e^{x²} − 1`, `x > 0`. -/
theorem mul_expSqInt_lt {x : ℝ} (hx : 0 < x) : x * expSqInt x < Real.exp (x ^ 2) - 1 := by
  have hψ : ∀ x, 0 < x → 0 < x * Real.exp (x ^ 2) - expSqInt x := by
    refine pos_of_deriv_pos (f := fun x => x * Real.exp (x ^ 2) - expSqInt x)
      (f' := fun x => 2 * x ^ 2 * Real.exp (x ^ 2))
      (by simp [expSqInt_zero]) (fun x _ => ?_) (fun x hx => by positivity)
    exact (((hasDerivAt_id' x).mul (hasDerivAt_exp_sq x)).sub (hasDerivAt_expSqInt x)).congr_deriv
      (by ring)
  have hφ : ∀ x, 0 < x → 0 < Real.exp (x ^ 2) - 1 - x * expSqInt x := by
    refine pos_of_deriv_pos (f := fun x => Real.exp (x ^ 2) - 1 - x * expSqInt x)
      (f' := fun x => x * Real.exp (x ^ 2) - expSqInt x)
      (by simp [expSqInt_zero]) (fun x _ => ?_) hψ
    exact (((hasDerivAt_exp_sq x).sub_const 1).sub
      ((hasDerivAt_id' x).mul (hasDerivAt_expSqInt x))).congr_deriv (by ring)
  linarith [hφ x hx]

theorem exp_sq_mul_dawsonR (x : ℝ) : Real.exp (x ^ 2) * dawsonR x = expSqInt x := by
  rw [dawsonR, expSqInt, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **7.8.7**: `sinh(x²)/x < e^{x²} F(x) = ∫_0^x e^{t²} dt < (e^{x²} − 1)/x`, `x > 0`. -/
theorem dlmf_7_8_7 {x : ℝ} (hx : 0 < x) :
    Real.sinh (x ^ 2) / x < Real.exp (x ^ 2) * dawsonR x ∧
      Real.exp (x ^ 2) * dawsonR x = ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) ∧
      ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) < (Real.exp (x ^ 2) - 1) / x := by
  refine ⟨?_, exp_sq_mul_dawsonR x, ?_⟩
  · rw [exp_sq_mul_dawsonR, div_lt_iff₀ hx, mul_comm]
    exact sinh_lt_mul_expSqInt hx
  · rw [lt_div_iff₀ hx, mul_comm]
    exact mul_expSqInt_lt hx

/-- **§7.8**: `F(x)/√(1 − e^{−2x²})` is strictly decreasing for `x > 0` (Janssen 2021); it
reduces to the lower bound of 7.8.7. -/
theorem dawsonR_div_sqrt_strictAnti :
    StrictAntiOn (fun x => dawsonR x / √(1 - Real.exp (-2 * x ^ 2))) (Ioi 0) := by
  set D : ℝ → ℝ := fun x => Real.exp (2 * x ^ 2) - 1 with hD
  have hDpos : ∀ x, 0 < x → 0 < D x := fun x hx => by
    simp only [hD]; rw [sub_pos]; exact Real.one_lt_exp_iff.2 (by positivity)
  have hee : ∀ x : ℝ, Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := fun x => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have heq : EqOn (fun x => dawsonR x / √(1 - Real.exp (-2 * x ^ 2)))
      (fun x => expSqInt x / √(D x)) (Ioi 0) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have h2 : Real.exp (2 * x ^ 2) * Real.exp (-2 * x ^ 2) = 1 := by
      rw [← Real.exp_add, show 2 * x ^ 2 + -2 * x ^ 2 = 0 by ring, Real.exp_zero]
    have h3 : Real.exp (-x ^ 2) ^ 2 = Real.exp (-2 * x ^ 2) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h1 : 1 - Real.exp (-2 * x ^ 2) = D x * Real.exp (-x ^ 2) ^ 2 := by
      simp only [hD]; rw [h3]; linear_combination -h2
    simp only
    rw [h1, Real.sqrt_mul (hDpos x hx').le, Real.sqrt_sq (Real.exp_pos _).le, ← exp_sq_mul_dawsonR]
    have hs : 0 < √(D x) := Real.sqrt_pos.2 (hDpos x hx')
    field_simp
    linear_combination (-dawsonR x) * hee x
  refine StrictAntiOn.congr ?_ heq.symm
  have hd : ∀ x, 0 < x → HasDerivAt (fun x => expSqInt x / √(D x))
      ((Real.exp (x ^ 2) * √(D x) - expSqInt x * (Real.exp (2 * x ^ 2) * (2 * (2 * x)) /
        (2 * √(D x)))) / √(D x) ^ 2) x := by
    intro x hx
    have hDd : HasDerivAt D (Real.exp (2 * x ^ 2) * (2 * (2 * x))) x :=
      (((hasDerivAt_sq' x).const_mul 2).exp).sub_const 1
    exact (hasDerivAt_expSqInt x).div (hDd.sqrt (hDpos x hx).ne')
      (Real.sqrt_pos.2 (hDpos x hx)).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx' : (0 : ℝ) < x := hx
  rw [(hd x hx').deriv]
  have hs : 0 < √(D x) := Real.sqrt_pos.2 (hDpos x hx')
  have hs2 : √(D x) ^ 2 = D x := Real.sq_sqrt (hDpos x hx').le
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  -- `e^{x²} D < 2x e^{2x²} E`, i.e. `sinh(x²) < xE`
  have key := sinh_lt_mul_expSqInt hx'
  rw [Real.sinh_eq] at key
  have he : Real.exp (2 * x ^ 2) = Real.exp (x ^ 2) * Real.exp (x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hineq : Real.exp (x ^ 2) * D x < 2 * x * Real.exp (2 * x ^ 2) * expSqInt x := by
    simp only [hD]
    rw [he]
    have hex := Real.exp_pos (x ^ 2)
    have h2 : Real.exp (x ^ 2) - Real.exp (-x ^ 2) < 2 * (x * expSqInt x) := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 (mul_pos hex hex)
    have h4 := hee x
    nlinarith
  rw [show Real.exp (x ^ 2) * √(D x) - expSqInt x * (Real.exp (2 * x ^ 2) * (2 * (2 * x)) /
      (2 * √(D x))) = (Real.exp (x ^ 2) * D x - 2 * x * Real.exp (2 * x ^ 2) * expSqInt x) /
        √(D x) by field_simp; rw [hs2] ]
  exact div_neg_of_neg_of_pos (by linarith) hs

/-! ### 7.8.8 (Pólya) -/

theorem hasDerivAt_BZ_erf (x : ℝ) : HasDerivAt BZ.erf (2 / √π * Real.exp (-x ^ 2)) x := by
  have h : BZ.erf = fun x => 2 / √π * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2) :=
    funext BZ.erf_eq_integral
  rw [h]
  exact (continuous_exp_neg_sq.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _

theorem BZ_erf_zero : BZ.erf 0 = 0 := by simp [BZ.erf_eq_integral]

theorem BZ_erf_pos {x : ℝ} (hx : 0 < x) : 0 < BZ.erf x := by
  rw [BZ.erf_eq_integral]
  exact mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_exp_neg_sq.intervalIntegrable _ _) (fun _ _ => Real.exp_pos _) hx)

theorem tendsto_BZ_erf : Tendsto BZ.erf atTop (𝓝 1) := by
  have h := dlmf_7_3_F1_top.const_sub 1
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  have := BZ.erf_eq_integral x
  rw [BZ_erfc_eq, this]; ring

/-- `y e^{ky²} → 0` for `k < 0`. -/
theorem tendsto_mul_exp_mul_sq {k : ℝ} (hk : k < 0) :
    Tendsto (fun y => y * Real.exp (k * y ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (-k * y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by linarith))
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with y hy
    positivity
  · filter_upwards [eventually_gt_atTop 0] with y hy
    have he : 1 - k * y ^ 2 ≤ Real.exp (-(k * y ^ 2)) := by
      have := Real.add_one_le_exp (-(k * y ^ 2)); linarith
    have he2 : Real.exp (k * y ^ 2) * Real.exp (-(k * y ^ 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < -k * y := by nlinarith
    rw [le_inv_comm₀ (by positivity) hpos] at *
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    have hexp := Real.exp_pos (k * y ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left he hexp.le]

/-- **7.8.8** (Pólya): `erf x < √(1 − e^{−4x²/π})`, `x > 0`. -/
theorem dlmf_7_8_8 {x : ℝ} (hx : 0 < x) : BZ.erf x < √(1 - Real.exp (-4 * x ^ 2 / π)) := by
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hsp : 0 < √π := Real.sqrt_pos.2 hpi
  have hsp2 : √π ^ 2 = π := Real.sq_sqrt hpi.le
  set k := 1 - 4 / π with hkdef
  have hk0 : k < 0 := by
    rw [hkdef, sub_neg, lt_div_iff₀ hpi]; linarith
  have hk3 : 0 < 1 + 3 * k := by
    rw [hkdef]
    have : 4 / π < 4 / 3 := by rw [div_lt_div_iff₀ hpi (by norm_num)]; linarith
    linarith
  have hk1 : 0 < 1 + k := by linarith
  -- layer 1: `Φ = e^{(1+k)x²}(1 + 2kx²) − 1`
  set Φ : ℝ → ℝ := fun x => Real.exp ((1 + k) * x ^ 2) * (1 + 2 * k * x ^ 2) - 1 with hΦ
  have hΦd : ∀ x, HasDerivAt Φ (2 * x * Real.exp ((1 + k) * x ^ 2) *
      (1 + 3 * k + 2 * k * (1 + k) * x ^ 2)) x := fun x =>
    (((hasDerivAt_exp_mul_sq (1 + k) x).mul
      (((hasDerivAt_sq' x).const_mul (2 * k)).const_add 1)).sub_const 1).congr_deriv (by ring)
  set a₁ := √((1 + 3 * k) / (-2 * k * (1 + k)))
  have hden : 0 < -2 * k * (1 + k) := by nlinarith
  have ha₁ : 0 < a₁ := Real.sqrt_pos.2 (div_pos hk3 hden)
  have ha₁2 : a₁ ^ 2 = (1 + 3 * k) / (-2 * k * (1 + k)) := Real.sq_sqrt (div_pos hk3 hden).le
  obtain ⟨b₁, hab₁, hΦpos, hΦneg⟩ := exists_sign_change (f := Φ) ha₁ (by simp [hΦ])
    (fun x _ => hΦd x)
    (fun x hx hxa => by
      have : x ^ 2 < a₁ ^ 2 := pow_lt_pow_left₀ hxa hx.le two_ne_zero
      rw [ha₁2, lt_div_iff₀ hden] at this
      have : 0 < 1 + 3 * k + 2 * k * (1 + k) * x ^ 2 := by nlinarith
      positivity)
    (fun x hxa => by
      have hx : 0 < x := ha₁.trans hxa
      have : a₁ ^ 2 < x ^ 2 := pow_lt_pow_left₀ hxa ha₁.le two_ne_zero
      rw [ha₁2, div_lt_iff₀ hden] at this
      have : 1 + 3 * k + 2 * k * (1 + k) * x ^ 2 < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg (by positivity) this)
    (by
      refine ⟨a₁ + √(-1 / k) + 1, by linarith [Real.sqrt_nonneg (-1 / k)], ?_⟩
      set y := a₁ + √(-1 / k) + 1
      have hs : √(-1 / k) ^ 2 = -1 / k := Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hk0.le)
      have hy : -1 / k < y ^ 2 := by
        have : √(-1 / k) < y := by linarith [Real.sqrt_nonneg (-1 / k)]
        have := pow_lt_pow_left₀ this (Real.sqrt_nonneg _) two_ne_zero
        linarith
      have h1 : 1 + 2 * k * y ^ 2 < 0 := by
        rw [div_lt_iff_of_neg hk0] at hy; nlinarith
      simp only [hΦ]
      nlinarith [Real.exp_pos ((1 + k) * y ^ 2)])
  -- layer 2: `P = (2/√π) x e^{kx²} − erf x`
  set P : ℝ → ℝ := fun x => 2 / √π * x * Real.exp (k * x ^ 2) - BZ.erf x with hP
  have hee : ∀ x : ℝ, Real.exp (k * x ^ 2) = Real.exp (-x ^ 2) * Real.exp ((1 + k) * x ^ 2) :=
    fun x => by rw [← Real.exp_add]; ring_nf
  have hPd : ∀ x, HasDerivAt P (2 / √π * Real.exp (-x ^ 2) * Φ x) x := by
    intro x
    refine ((((hasDerivAt_id' x).const_mul (2 / √π)).mul (hasDerivAt_exp_mul_sq k x)).sub
      (hasDerivAt_BZ_erf x)).congr_deriv ?_
    simp only [hΦ]
    rw [hee x]
    ring
  obtain ⟨c, hbc, hPpos, hPneg⟩ := exists_sign_change (f := P) (ha₁.trans hab₁)
    (by simp [hP, BZ_erf_zero]) (fun x _ => hPd x)
    (fun x hx hxb => by have := hΦpos x hx hxb; positivity)
    (fun x hxb => mul_neg_of_pos_of_neg (by positivity) (hΦneg x hxb))
    (by
      have h1 := (tendsto_mul_exp_mul_sq hk0).const_mul (2 / √π)
      rw [mul_zero] at h1
      have h2 := h1.sub tendsto_BZ_erf
      rw [zero_sub] at h2
      have hev := (h2.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).and
        (eventually_gt_atTop b₁)
      obtain ⟨y, hy1, hy2⟩ := hev.exists
      exact ⟨y, hy2, by simp only [hP]; linarith [show 2 / √π * (y * Real.exp (k * y ^ 2)) =
        2 / √π * y * Real.exp (k * y ^ 2) by ring]⟩)
  -- layer 3: `G = 1 − e^{−4x²/π} − erf² x`
  have hG : 0 < 1 - Real.exp (-4 * x ^ 2 / π) - BZ.erf x ^ 2 := by
    refine pos_of_sign_change (h := fun x => 1 - Real.exp (-4 * x ^ 2 / π) - BZ.erf x ^ 2)
      (h' := fun x => 4 / √π * Real.exp (-x ^ 2) * P x) (ha₁.trans (hab₁.trans hbc))
      (by simp [BZ_erf_zero]) ?_ (fun x _ => ?_) (fun x hx hxc => by
        have := hPpos x hx hxc; positivity)
      (fun x hxc => mul_neg_of_pos_of_neg (by positivity) (hPneg x hxc)) ?_ x hx
    · exact fun y _ => ((by fun_prop : Continuous fun x : ℝ =>
        1 - Real.exp (-4 * x ^ 2 / π)).continuousAt.sub
          ((hasDerivAt_BZ_erf y).continuousAt.pow 2)).continuousWithinAt
    · have h4 : HasDerivAt (fun x : ℝ => Real.exp (-4 * x ^ 2 / π))
          (Real.exp (-4 * x ^ 2 / π) * (-4 / π * (2 * x))) x := by
        have := ((hasDerivAt_sq' x).const_mul (-4 / π)).exp
        convert this using 2 <;> ring_nf
      refine ((h4.const_sub 1).sub ((hasDerivAt_BZ_erf x).pow 2)).congr_deriv ?_
      have he4 : Real.exp (-4 * x ^ 2 / π) = Real.exp (-x ^ 2) * Real.exp (k * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; simp only [hkdef]; ring
      simp only [hP, he4, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp
      linear_combination (8 * x * Real.exp (x ^ 2 * k)) * hsp2
    · have h1 : Tendsto (fun x : ℝ => Real.exp (-4 * x ^ 2 / π)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have : Tendsto (fun x : ℝ => -(4 / π) * x ^ 2) atTop atBot :=
          (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by
            rw [neg_lt_zero]; positivity)
        exact this.congr fun x => by ring
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub (tendsto_BZ_erf.pow 2)
      simpa using this
  rw [Real.lt_sqrt (BZ_erf_pos hx).le]
  linarith

end Azurite.DLMF
