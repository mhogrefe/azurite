/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12Zeros
public import Azurite.Texts.DLMF.Chapter9.Section12Asym
public import Azurite.Texts.DLMF.Chapter9.Section8Mono

@[expose] public section

/-!
# DLMF §9.12(ix): real zeros of `Gi` and `Gi′`

* `Gi′` has exactly one nonnegative real zero, and it is simple (`dlmf_9_12_ix_GiD`). With
  `h = Gi′`, `h″ = xh + Gi` and `Gi > 0` on `x ≥ 0`, so `h` has no local maximum with `h ≥ 0` there
  (`not_isLocalMax_of_deriv`). Since `h(0) = Bi′(0)/3 > 0` and `h(x) < 0` for `x ≥ 4` (9.12.26 with one
  term), `h` has a zero in `(0, 4)`, and a second zero would force a nonnegative local maximum.
* `Gi` and `Gi′` have infinitely many negative real zeros (`dlmf_9_12_ix_Gi_neg`,
  `dlmf_9_12_ix_GiD_neg`). By 9.12.11, `Gi = Bi − Hi` and `Gi′ = Bi′ − Hi′`, where `Bi = M cos θ` and
  `Bi′ = N cos φ` (9.8.2, 9.8.6) with phases increasing to `∞` as `x → −∞`, while
  `0 < Hi(x) ≤ 1/(π|x|)` and `0 < Hi′(x) ≤ 1/(πx²)`. Also `√|x| M² ≥ c₀ > 0` for `x ≤ −1` (`√|x| M²` is
  decreasing) and `N² ≥ 1/(π²M²) ≥ √|x|/π`. So `Gi` and `Gi′` are positive where `cos = 1` and
  negative where `cos = −1`, for all sufficiently negative `x`.
* Interlacing, first half: between two real zeros of `Gi` there is a zero of `Gi′` (Rolle).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Real forms -/

/-- `Gi(x)` for real `x`. -/
noncomputable def giR (x : ℝ) : ℝ := (scorerGi x).re

/-- `Gi′(x)` for real `x`. -/
noncomputable def giDR (x : ℝ) : ℝ := (scorerGiD x).re

/-- `Hi(x) = π⁻¹∫_0^∞ e^{−t³/3+xt} dt`, real `x`. -/
noncomputable def hiR (x : ℝ) : ℝ := 1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t)

/-- `Hi′(x) = π⁻¹∫_0^∞ t e^{−t³/3+xt} dt`, real `x`. -/
noncomputable def hiDR (x : ℝ) : ℝ :=
  1 / π * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t)

theorem scorerGi_ofReal_eq' (x : ℝ) : scorerGi x = ((Airy.Bi x - hiR x : ℝ) : ℂ) := by
  have h := dlmf_9_12_11 x
  rw [scorerHi_ofReal, airyBi_ofReal] at h
  rw [eq_sub_of_add_eq h, hiR]; push_cast; ring

theorem scorerGiD_ofReal_eq' (x : ℝ) : scorerGiD x = ((Airy.BiD x - hiDR x : ℝ) : ℂ) := by
  have h := dlmf_9_12_11_D x
  rw [scorerHiD_ofReal, airyBiD_ofReal] at h
  rw [eq_sub_of_add_eq h, hiDR]; push_cast; ring

theorem giR_eq (x : ℝ) : giR x = Airy.Bi x - hiR x := by rw [giR, scorerGi_ofReal_eq', ofReal_re]

theorem giDR_eq (x : ℝ) : giDR x = Airy.BiD x - hiDR x := by
  rw [giDR, scorerGiD_ofReal_eq', ofReal_re]

theorem scorerGi_ofReal_eq (x : ℝ) : scorerGi x = (giR x : ℂ) := by
  rw [giR_eq, scorerGi_ofReal_eq']

theorem scorerGiD_ofReal_eq (x : ℝ) : scorerGiD x = (giDR x : ℂ) := by
  rw [giDR_eq, scorerGiD_ofReal_eq']

theorem hasDerivAt_giR (x : ℝ) : HasDerivAt giR (giDR x) x :=
  (hasDerivAt_scorerGi x).real_of_complex

theorem hasDerivAt_giDR (x : ℝ) : HasDerivAt giDR (x * giR x - 1 / π) x := by
  have h := (hasDerivAt_scorerGiD x).real_of_complex
  refine h.congr_deriv ?_
  rw [scorerGi_ofReal_eq, show (x : ℂ) * (giR x : ℂ) - 1 / π = ((x * giR x - 1 / π : ℝ) : ℂ) by
    push_cast; ring, ofReal_re]

theorem continuous_giR : Continuous giR :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_giR x).continuousAt

theorem continuous_giDR : Continuous giDR :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_giDR x).continuousAt

theorem giR_pos {x : ℝ} (hx : 0 ≤ x) : 0 < giR x := by
  rw [giR, dlmf_9_12_4, ofReal_re]; exact scorerGi_real_pos hx

theorem giDR_zero_pos : 0 < giDR 0 := by
  have h := airyBiD_ofReal 0
  rw [ofReal_zero] at h
  rw [giDR, ofReal_zero, dlmf_9_12_7.2.1, h,
    show ((Airy.BiD 0 : ℂ) / 3) = ((Airy.BiD 0 / 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have := airyBiD_pos_of_nonneg (le_refl (0 : ℝ))
  positivity

/-! ### Bounds for `Hi`, `Hi′` on the negative axis -/

theorem integral_rexp_mul_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) = 1 / b := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hb
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring_nf

theorem integral_mul_rexp_mul_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-b * t) = 1 / b ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hb
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rw [one_div_pow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Real.rpow_one]; ring_nf

theorem integrableOn_rexp_mul_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => Real.exp (-b * t)) (Ioi 0) :=
  exp_neg_integrableOn_Ioi 0 hb

theorem integrableOn_mul_rexp_mul_Ioi {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-b * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num)
    one_pos hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]

theorem hiR_pos (x : ℝ) : 0 < hiR x := scorerHi_real_pos x

theorem hiDR_pos (x : ℝ) : 0 < hiDR x := scorerHiD_real_pos x

theorem hiR_le {x : ℝ} (hx : x < 0) : hiR x ≤ 1 / (π * -x) := by
  have hb : 0 < -x := by linarith
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 3 / 3 + x * t)) (Ioi 0) := (dlmf_9_5_3 x).1
  have hint2 := integrableOn_rexp_mul_Ioi hb
  have hle := setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t (ht : 0 < t) =>
    Real.exp_le_exp.2 (by nlinarith [pow_pos ht 3])
  rw [integral_rexp_mul_Ioi hb] at hle
  rw [hiR, one_div_mul_eq_div, div_le_div_iff₀ Real.pi_pos (by positivity)]
  have := Real.pi_pos
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t)) * (π * -x)
      ≤ 1 / -x * (π * -x) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 * π := by
      rw [div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self (by linarith : -x ≠ 0)]; ring

theorem hiDR_le {x : ℝ} (hx : x < 0) : hiDR x ≤ 1 / (π * x ^ 2) := by
  have hb : 0 < -x := by linarith
  have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 3 / 3 + x * t)) (Ioi 0) := by
    refine (integrableOn_pow_exp_cube 1 x).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [pow_one]; ring_nf
  have hint2 := integrableOn_mul_rexp_mul_Ioi hb
  have hle := setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t (ht : 0 < t) =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [pow_pos ht 3])) ht.le
  rw [integral_mul_rexp_mul_Ioi hb, neg_sq] at hle
  have hx2 : 0 < x ^ 2 := by nlinarith
  rw [hiDR, one_div_mul_eq_div, div_le_div_iff₀ Real.pi_pos (mul_pos Real.pi_pos hx2)]
  calc (∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t)) * (π * x ^ 2)
      ≤ 1 / x ^ 2 * (π * x ^ 2) := mul_le_mul_of_nonneg_right hle (mul_pos Real.pi_pos hx2).le
    _ = 1 * π := by
      rw [div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self hx2.ne']; ring

/-! ### `Gi′ < 0` for `x ≥ 4` -/

theorem giDR_neg {x : ℝ} (hx : 4 ≤ x) : giDR x < 0 := by
  have hx0 : 0 < x := by linarith
  have hb := dlmf_9_12_26 1 (δ := π / 3) (by positivity) (z := (x : ℂ))
    (ofReal_ne_zero.2 hx0.ne') (by rw [arg_ofReal_of_nonneg hx0.le]; simp)
  have hs : scorerAsymSum 1 1 (x : ℂ) = 1 := by simp [scorerAsymSum]
  rw [hs, mul_one, scorerGiD_ofReal_eq, sub_neg_eq_add,
    show (giDR x : ℂ) + 1 / (π * (x : ℂ) ^ 2) = ((giDR x + 1 / (π * x ^ 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx0.le,
    show 3 * (π / 3) / 4 = π / 4 by ring, Real.sin_pi_div_four] at hb
  have hle := (le_abs_self _).trans hb
  set s := Real.sqrt 2 / 2 with hs_def
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < s := by positivity
  have hs7 : 7 / 10 ≤ s := by nlinarith
  have hpi := Real.pi_pos
  have h5 : (x * s) ^ (3 * 1 + 2) = x ^ 5 * (s / 4) := by
    rw [show 3 * 1 + 2 = 5 by norm_num, mul_pow, show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs2]; ring
  rw [h5] at hle
  norm_num [Nat.factorial] at hle
  have hx5 : 0 < x ^ 5 := by positivity
  have key : 24 / (π * (3 * (x ^ 5 * (s / 4)))) < 1 / (π * x ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have e5 : x ^ 5 = x ^ 2 * x ^ 3 := by ring
    have hx3 : 64 ≤ x ^ 3 := by nlinarith [sq_nonneg x, mul_pos hx0 hx0]
    have h1 : 44 ≤ x ^ 3 * s := by nlinarith
    have h2 : 32 * x ^ 2 < x ^ 5 * s := by rw [e5]; nlinarith [pow_pos hx0 2]
    nlinarith [mul_lt_mul_of_pos_left h2 hpi]
  have e : (x ^ 2)⁻¹ * π⁻¹ = 1 / (π * x ^ 2) := by rw [one_div, mul_inv]; ring
  linarith

/-! ### No nonnegative local maximum of `Gi′` -/

/-- If `f′(q) = 0` and `f″(q) > 0`, then `f` exceeds `f(q)` arbitrarily close to the right of `q`. -/
theorem exists_gt_of_deriv_zero {f f' : ℝ → ℝ} {q d : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hq : f' q = 0) (hf' : HasDerivAt f' d q) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Ioo q (q + ε), f q < f y := by
  have hev : ∀ᶠ y in 𝓝[≠] q, 0 < slope f' q y :=
    (hasDerivAt_iff_tendsto_slope.1 hf').eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδq⟩ := hev
  have hpos : ∀ t ∈ Ioo q (q + δ), 0 < f' t := fun t ht => by
    have h := hδq (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      (ne_of_gt ht.1)
    rw [slope_def_field, hq, sub_zero] at h
    exact (div_pos_iff_of_pos_right (by linarith [ht.1])).1 h
  have hm : 0 < min ε δ := lt_min hε hδ
  set y := q + min ε δ / 2 with hy
  have hy1 : q < y := by rw [hy]; linarith
  refine ⟨y, ⟨hy1, by rw [hy]; linarith [min_le_left ε δ]⟩, ?_⟩
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f f' hy1 hcont.continuousOn
    fun t _ => hf t
  have := hpos c ⟨hc.1, by linarith [hc.2, min_le_right ε δ]⟩
  rw [hcd] at this
  exact sub_pos.1 ((div_pos_iff_of_pos_right (by linarith)).1 this)

/-- A point with `f′(q) = 0` and `f″(q) > 0` is not a local maximum. -/
theorem not_isLocalMax_of_deriv {f f' : ℝ → ℝ} {q d : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' d q) (hd : 0 < d) : ¬ IsLocalMax f q := fun hmax => by
  have hq : f' q = 0 := hmax.hasDerivAt_eq_zero (hf q)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmax
  obtain ⟨y, hy, hlt⟩ := exists_gt_of_deriv_zero hf hq hf' hd hε
  have := hball (show dist y q < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  linarith

theorem hasDerivAt_giDR_deriv (x : ℝ) :
    HasDerivAt (fun x => x * giR x - 1 / π) (giR x + x * giDR x) x := by
  have := ((hasDerivAt_id x).mul (hasDerivAt_giR x)).sub_const (1 / π)
  simpa using this

/-- `Gi′` has no local maximum at a point `q ≥ 0` with `Gi′(q) ≥ 0`. -/
theorem not_isLocalMax_giDR {q : ℝ} (hq : 0 ≤ q) (hh : 0 ≤ giDR q) : ¬ IsLocalMax giDR q :=
  not_isLocalMax_of_deriv (f' := fun x => x * giR x - 1 / π) hasDerivAt_giDR
    (hasDerivAt_giDR_deriv q) (by have := giR_pos hq; positivity)

/-- `Gi′ ≤ 0` on `[a, 4]` if `Gi′(a) = 0`, `a ≥ 0`. -/
theorem giDR_nonpos_of_zero {a : ℝ} (ha : 0 ≤ a) (h0 : giDR a = 0) :
    ∀ p ∈ Icc a 4, giDR p ≤ 0 := by
  intro p hp
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hp.1.trans hp.2))
    continuous_giDR.continuousOn
  have hqp : 0 < giDR q := hcon.trans_le (hmax hp)
  have hqa : q ≠ a := fun h => by rw [h, h0] at hqp; exact lt_irrefl _ hqp
  have hq4 : q ≠ 4 := fun h => by rw [h] at hqp; linarith [giDR_neg (le_refl (4 : ℝ))]
  have hmem : Icc a 4 ∈ 𝓝 q := Icc_mem_nhds (lt_of_le_of_ne hq.1 (Ne.symm hqa))
    (lt_of_le_of_ne hq.2 hq4)
  exact not_isLocalMax_giDR (ha.trans hq.1) hqp.le (hmax.isLocalMax hmem)

theorem giDR_zero_unique {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h0 : giDR a = 0)
    (h1 : giDR b = 0) : False := by
  have hb4 : b < 4 := by
    by_contra h
    push Not at h
    linarith [giDR_neg h]
  have hle := giDR_nonpos_of_zero ha h0
  have hmax : IsMaxOn giDR (Icc a 4) b := fun p hp => by
    show giDR p ≤ giDR b
    rw [h1]; exact hle p hp
  exact not_isLocalMax_giDR (ha.trans hab.le) h1.ge
    (hmax.isLocalMax (Icc_mem_nhds hab hb4))

/-- **§9.12(ix)**: `Gi′` has exactly one nonnegative real zero; it lies in `(0, 4)` and is simple
(`Gi″ = x Gi − 1/π ≠ 0` there). -/
theorem dlmf_9_12_ix_GiD :
    (∃! x : ℝ, 0 ≤ x ∧ scorerGiD x = 0) ∧
      ∀ x : ℝ, 0 ≤ x → scorerGiD x = 0 → 0 < x ∧ x < 4 ∧ (x : ℂ) * scorerGi x - 1 / π ≠ 0 := by
  have hz : ∀ x : ℝ, scorerGiD x = 0 ↔ giDR x = 0 := fun x => by
    rw [scorerGiD_ofReal_eq, ofReal_eq_zero]
  have hloc : ∀ x : ℝ, 0 ≤ x → giDR x = 0 → 0 < x ∧ x < 4 := fun x hx h => by
    refine ⟨lt_of_le_of_ne hx fun h' => ?_, ?_⟩
    · rw [← h'] at h; linarith [giDR_zero_pos]
    · by_contra h'
      push Not at h'
      linarith [giDR_neg h']
  refine ⟨?_, fun x hx h => ?_⟩
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 4 by norm_num)
      continuous_giDR.continuousOn (show (0 : ℝ) ∈ Icc (giDR 4) (giDR 0) from
        ⟨(giDR_neg le_rfl).le, giDR_zero_pos.le⟩)
    refine ⟨c, ⟨hc.1, (hz c).2 hc0⟩, fun y ⟨hy, hy0⟩ => ?_⟩
    rw [hz] at hy0
    rcases lt_trichotomy y c with h | h | h
    · exact (giDR_zero_unique hy h hy0 hc0).elim
    · exact h
    · exact (giDR_zero_unique hc.1 h hc0 hy0).elim
  · rw [hz] at h
    obtain ⟨hx0, hx4⟩ := hloc x hx h
    refine ⟨hx0, hx4, fun hk => ?_⟩
    rw [scorerGi_ofReal_eq, show (x : ℂ) * (giR x : ℂ) - 1 / π = ((x * giR x - 1 / π : ℝ) : ℂ) by
      push_cast; ring, ofReal_eq_zero] at hk
    -- `Gi′(x) = Gi″(x) = 0` and `Gi‴(x) = Gi(x) > 0`: `Gi′` exceeds `0` to the right of `x`
    obtain ⟨y, hy, hlt⟩ := exists_gt_of_deriv_zero (f' := fun x => x * giR x - 1 / π)
      hasDerivAt_giDR hk (hasDerivAt_giDR_deriv x) (by have := giR_pos hx; rw [h]; simpa)
      (show (0 : ℝ) < 4 - x by linarith)
    rw [h] at hlt
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (show y ≤ 4 by linarith [hy.2])
      continuous_giDR.continuousOn (show (0 : ℝ) ∈ Icc (giDR 4) (giDR y) from
        ⟨(giDR_neg le_rfl).le, hlt.le⟩)
    exact giDR_zero_unique hx (hy.1.trans_le hc.1) h hc0

/-! ### Infinitely many negative zeros -/

/-- A continuous `F` that is positive where `cos φ = 1` and negative where `cos φ = −1`, for
`x ≤ −L`, with `φ` decreasing on `(−∞, 0]` and unbounded, has zeros below every `X`. -/
theorem exists_zero_below {F φ : ℝ → ℝ} (hF : Continuous F) (hφc : Continuous φ)
    (hφa : StrictAntiOn φ (Iic 0)) (hφg : ∀ s, ∃ x ≤ 0, s ≤ φ x) (L : ℝ)
    (hpos : ∀ x ≤ -L, Real.cos (φ x) = 1 → 0 < F x)
    (hneg : ∀ x ≤ -L, Real.cos (φ x) = -1 → F x < 0) (X : ℝ) : ∃ x < X, F x = 0 := by
  set X0 := min (min X (-L)) 0 - 1 with hX0
  have hX0X : X0 < X := by rw [hX0]; linarith [min_le_left (min X (-L)) 0, min_le_left X (-L)]
  have hX0L : X0 ≤ -L := by rw [hX0]; linarith [min_le_left (min X (-L)) 0, min_le_right X (-L)]
  have hX00 : X0 ≤ 0 := by rw [hX0]; linarith [min_le_right (min X (-L)) 0]
  set j : ℕ := ⌈φ X0 / (2 * π)⌉₊ + 1
  have hj : φ X0 < j * (2 * π) := by
    have h1 := Nat.le_ceil (φ X0 / (2 * π))
    have h2 : φ X0 ≤ ⌈φ X0 / (2 * π)⌉₊ * (2 * π) := by
      rwa [div_le_iff₀ (by positivity)] at h1
    simp only [j]; push_cast; nlinarith [Real.pi_pos]
  have hφ0 : φ 0 ≤ φ X0 := hφa.antitoneOn hX00 (le_refl _) hX00
  have hs1 : φ 0 ≤ j * (2 * π) := by linarith
  obtain ⟨h1n, h1e⟩ := invIic_spec hφc hφg hs1
  obtain ⟨h2n, h2e⟩ := invIic_spec hφc hφg (show φ 0 ≤ j * (2 * π) + π by linarith [Real.pi_pos])
  set x1 := invIic φ (j * (2 * π))
  set x2 := invIic φ (j * (2 * π) + π)
  have hx1 : x1 < X0 := by
    by_contra h
    push Not at h
    have := hφa.antitoneOn hX00 h1n h
    linarith
  have hx21 : x2 < x1 := invIic_lt hφc hφa hφg hs1 (by linarith [Real.pi_pos])
  have hp : 0 < F x1 := hpos x1 (by linarith) (by rw [h1e]; exact Real.cos_nat_mul_two_pi j)
  have hn : F x2 < 0 := hneg x2 (by linarith) (by
    rw [h2e, Real.cos_add_pi, Real.cos_nat_mul_two_pi])
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx21.le hF.continuousOn
    (show (0 : ℝ) ∈ Icc (F x2) (F x1) from ⟨hn.le, hp.le⟩)
  exact ⟨c, by linarith [hc.2], hc0⟩

theorem airyMScaled_neg_one_pos : 0 < airyMScaled (-1) := by
  rw [airyMScaled]
  have := airyM_pos (-1)
  positivity

/-- **§9.12(ix)**: `Gi` has zeros below every `X`. -/
theorem dlmf_9_12_ix_Gi_neg (X : ℝ) : ∃ x < X, scorerGi x = 0 := by
  set c₀ := airyMScaled (-1)
  have hc₀ := airyMScaled_neg_one_pos
  have hpi := Real.pi_pos
  have hpos : ∀ x ≤ -max 1 (1 / (π ^ 2 * c₀) + 1), Real.cos (airyTheta x) = 1 → 0 < giR x := by
    intro x hx hcos
    -- `Gi = M − Hi > 0`
    have hL1 := le_max_left 1 (1 / (π ^ 2 * c₀) + 1)
    have hL2 := le_max_right 1 (1 / (π ^ 2 * c₀) + 1)
    set t := -x with ht
    have ht1 : 1 ≤ t := by linarith
    have ht2 : 1 / (π ^ 2 * c₀) < t := by linarith
    have hM := airyM_pos x
    have hMS : c₀ ≤ Real.sqrt t * airyM x ^ 2 :=
      airyMScaled_strictAntiOn.antitoneOn (show x < 0 by linarith) (show (-1 : ℝ) < 0 by norm_num)
        (by linarith)
    have hsq : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hsq0 : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
    have hlt : (1 / (π * t)) ^ 2 < airyM x ^ 2 := by
      have e1 : (1 / (π * t)) ^ 2 * Real.sqrt t ≤ 1 / (π ^ 2 * t) := by
        rw [div_pow, one_pow, mul_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [mul_pos (pow_pos hpi 2) (lt_of_lt_of_le one_pos ht1)]
      have e2 : 1 / (π ^ 2 * t) < c₀ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at ht2
        nlinarith
      have : (1 / (π * t)) ^ 2 * Real.sqrt t < airyM x ^ 2 * Real.sqrt t := by nlinarith
      exact lt_of_mul_lt_mul_right this hsq0.le
    have hMlt : 1 / (π * t) < airyM x :=
      lt_of_pow_lt_pow_left₀ 2 hM.le hlt
    rw [giR_eq, dlmf_9_8_2, hcos, mul_one]
    have := hiR_le (show x < 0 by linarith)
    linarith
  have hneg : ∀ x ≤ -max 1 (1 / (π ^ 2 * c₀) + 1), Real.cos (airyTheta x) = -1 → giR x < 0 := by
    intro x _ hcos
    rw [giR_eq, dlmf_9_8_2, hcos]
    have := hiR_pos x
    have := airyM_pos x
    linarith
  obtain ⟨x, hx, h0⟩ := exists_zero_below continuous_giR continuous_airyTheta airyTheta_strictAntiOn
    exists_airyTheta_ge _ hpos hneg X
  exact ⟨x, hx, by rw [scorerGi_ofReal_eq, h0, ofReal_zero]⟩

/-- **§9.12(ix)**: `Gi′` has zeros below every `X`. -/
theorem dlmf_9_12_ix_GiD_neg (X : ℝ) : ∃ x < X, scorerGiD x = 0 := by
  have hpi := Real.pi_pos
  have hpos : ∀ x ≤ -1, Real.cos (airyPhi x) = 1 → 0 < giDR x := by
    intro x hx hcos
    -- `Gi′ = N − Hi′ > 0`: `N² ≥ 1/(π²M²) ≥ √|x|/π ≥ 1/π`
    have hx0 : x < 0 := by linarith
    have hM := airyM_pos x
    have hN := airyN_pos x
    have hMS : Real.sqrt (-x) * airyM x ^ 2 ≤ 1 / π := airyMScaled_le hx0
    have hsq : 1 ≤ Real.sqrt (-x) := by rw [Real.one_le_sqrt]; linarith
    have hM2 : airyM x ^ 2 ≤ 1 / π := by nlinarith [pow_pos hM 2]
    have hN2 : 1 / π ≤ airyN x ^ 2 := by
      rw [airyN_sq_eq, le_div_iff₀ (by positivity)]
      have := sq_nonneg (airyP x)
      calc 1 / π * airyM x ^ 2 ≤ 1 / π * (1 / π) := by gcongr
        _ = 1 / π ^ 2 := by ring
        _ ≤ _ := by linarith
    have hH := hiDR_le hx0
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hH1 : hiDR x ≤ 1 / π := hH.trans (by
      rw [div_le_div_iff₀ (by positivity) hpi]; nlinarith)
    have hH2 : hiDR x < airyN x := by
      have h1 : (1 / π) ^ 2 < 1 / π := by
        rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) hpi]; nlinarith [Real.pi_gt_three]
      have hHp := hiDR_pos x
      nlinarith [mul_le_mul hH1 hH1 hHp.le (by positivity)]
    rw [giDR_eq, dlmf_9_8_6, hcos, mul_one]
    linarith
  have hneg : ∀ x ≤ -1, Real.cos (airyPhi x) = -1 → giDR x < 0 := by
    intro x _ hcos
    rw [giDR_eq, dlmf_9_8_6, hcos]
    have := hiDR_pos x
    have := airyN_pos x
    linarith
  obtain ⟨x, hx, h0⟩ := exists_zero_below continuous_giDR continuous_airyPhi airyPhi_strictAntiOn
    exists_airyPhi_ge 1 hpos hneg X
  exact ⟨x, hx, by rw [scorerGiD_ofReal_eq, h0, ofReal_zero]⟩

/-- **§9.12(ix)**: `Gi` and `Gi′` have infinitely many negative real zeros. -/
theorem dlmf_9_12_ix_neg_infinite :
    {x : ℝ | x < 0 ∧ scorerGi x = 0}.Infinite ∧ {x : ℝ | x < 0 ∧ scorerGiD x = 0}.Infinite := by
  constructor
  · refine Set.infinite_of_not_bddBelow fun ⟨b, hb⟩ => ?_
    obtain ⟨x, hx, h0⟩ := dlmf_9_12_ix_Gi_neg (min b 0)
    have := hb ⟨hx.trans_le (min_le_right b 0), h0⟩
    linarith [min_le_left b 0]
  · refine Set.infinite_of_not_bddBelow fun ⟨b, hb⟩ => ?_
    obtain ⟨x, hx, h0⟩ := dlmf_9_12_ix_GiD_neg (min b 0)
    have := hb ⟨hx.trans_le (min_le_right b 0), h0⟩
    linarith [min_le_left b 0]

/-- **§9.12(ix)**, interlacing (first half): between two real zeros of `Gi` lies a zero of `Gi′`. -/
theorem dlmf_9_12_ix_interlace_Gi {a b : ℝ} (hab : a < b) (ha : scorerGi a = 0)
    (hb : scorerGi b = 0) : ∃ c ∈ Ioo a b, scorerGiD c = 0 := by
  rw [scorerGi_ofReal_eq, ofReal_eq_zero] at ha hb
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab continuous_giR.continuousOn (ha.trans hb.symm)
    fun x _ => hasDerivAt_giR x
  exact ⟨c, hc, by rw [scorerGiD_ofReal_eq, hc0, ofReal_zero]⟩

/-! ### Interlacing and simplicity on the negative axis -/

theorem airyBi_zero_val : Airy.Bi 0 = Real.sqrt 3 * Airy.c₁ := by
  have h := airyBi_ofReal 0
  rw [ofReal_zero, dlmf_9_2_5_decimals.1] at h
  exact_mod_cast h.symm

theorem airyBiD_zero_val : Airy.BiD 0 = Real.sqrt 3 * Airy.c₂ := by
  have h := airyBiD_ofReal 0
  rw [ofReal_zero, dlmf_9_2_6_decimals.1] at h
  exact_mod_cast h.symm

theorem airyBi_zero_bounds : 0.6149266274 < Airy.Bi 0 ∧ Airy.Bi 0 < 0.6149266275 := by
  rw [airyBi_zero_val]; exact dlmf_9_2_5_decimals.2

theorem airyBiD_zero_bounds : 0.4482883573 < Airy.BiD 0 ∧ Airy.BiD 0 < 0.4482883574 := by
  rw [airyBiD_zero_val]; exact dlmf_9_2_6_decimals.2

theorem continuous_airyBi' : Continuous Airy.Bi :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Bi x).continuousAt

theorem continuous_airyBiD' : Continuous Airy.BiD :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_BiD x).continuousAt

/-- `Bi′` is decreasing on `[c, 0]` where `Bi > 0` on `(c, 0)`. -/
theorem airyBiD_antitoneOn {c : ℝ} (hpos : ∀ t ∈ Ioo c 0, 0 < Airy.Bi t) :
    AntitoneOn Airy.BiD (Icc c 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c 0) continuous_airyBiD'.continuousOn
    (fun t _ => (Airy.hasDerivAt_BiD t).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  exact mul_nonpos_of_nonpos_of_nonneg ht.2.le (hpos t ht).le

/-- `Bi > 0` on `[−1, ∞)`: on `[c, 0]` with `Bi > 0` on `(c, 0]`, `Bi(c) ≥ Bi(0) + Bi′(0)c + Bi(0)c³/6`
(`Bi″ = x Bi ≥ x Bi(0)`), which is `≥ (5/6)Bi(0) − Bi′(0) > 0` for `c ≥ −1`. -/
theorem airyBi_pos_of_ge {x : ℝ} (hx : -1 ≤ x) : 0 < Airy.Bi x := by
  rcases le_or_gt 0 x with h | h
  · exact airyBi_pos_of_nonneg h
  by_contra hcon
  push Not at hcon
  obtain ⟨b0l, -⟩ := airyBi_zero_bounds
  obtain ⟨-, d0u⟩ := airyBiD_zero_bounds
  have d0p : 0 < Airy.BiD 0 := airyBiD_pos_of_nonneg le_rfl
  set S := {t : ℝ | t ∈ Icc (-1) 0 ∧ Airy.Bi t ≤ 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_airyBi' continuous_const)
  have hSb : BddAbove S := ⟨0, fun t ht => ht.1.2⟩
  have hSn : S.Nonempty := ⟨x, ⟨hx, h.le⟩, hcon⟩
  set c := sSup S
  obtain ⟨⟨hc1, hc0⟩, hcB⟩ := hSc.csSup_mem hSn hSb
  have hc0' : c < 0 := lt_of_le_of_ne hc0 fun h' => by
    have hcB' : Airy.Bi c ≤ 0 := hcB
    rw [h'] at hcB'; linarith
  have hpos : ∀ t ∈ Ioc c 0, 0 < Airy.Bi t := fun t ht => by
    by_contra h'
    push Not at h'
    have := le_csSup hSb ⟨⟨by linarith [ht.1], ht.2⟩, h'⟩
    linarith [ht.1]
  have hD := airyBiD_antitoneOn (c := c) fun t ht => hpos t ⟨ht.1, ht.2.le⟩
  have hDge : ∀ t ∈ Icc c 0, Airy.BiD 0 ≤ Airy.BiD t := fun t ht =>
    hD ht (right_mem_Icc.2 hc0'.le) ht.2
  have hB : MonotoneOn Airy.Bi (Icc c 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c 0) continuous_airyBi'.continuousOn
      (fun t _ => (Airy.hasDerivAt_Bi t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        linarith [hDge t ⟨ht.1.le, ht.2.le⟩]
  have hBle : ∀ t ∈ Icc c 0, Airy.Bi t ≤ Airy.Bi 0 := fun t ht =>
    hB ht (right_mem_Icc.2 hc0'.le) ht.2
  -- `φ = Bi − (Bi(0) + Bi′(0)t + Bi(0)t³/6)` is convex on `[c, 0]` with `φ(0) = φ′(0) = 0`
  set B0 := Airy.Bi 0
  set D0 := Airy.BiD 0
  have hφ' : ∀ t, HasDerivAt (fun t => Airy.BiD t - D0 - B0 * t ^ 2 / 2)
      (t * Airy.Bi t - B0 * t) t := fun t => by
    have := (((Airy.hasDerivAt_BiD t).sub_const D0).sub ((hasDerivAt_pow 2 t).const_mul B0
      |>.div_const 2))
    exact this.congr_deriv (by norm_num; ring)
  have hφ : ∀ t, HasDerivAt (fun t => Airy.Bi t - B0 - D0 * t - B0 * t ^ 3 / 6)
      (Airy.BiD t - D0 - B0 * t ^ 2 / 2) t := fun t => by
    have := ((((Airy.hasDerivAt_Bi t).sub_const B0).sub ((hasDerivAt_id t).const_mul D0)).sub
      ((hasDerivAt_pow 3 t).const_mul B0 |>.div_const 6))
    exact this.congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun t => Airy.BiD t - D0 - B0 * t ^ 2 / 2) (Icc c 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c 0)
      (fun t _ => (hφ' t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ' t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        have := hBle t ⟨ht.1.le, ht.2.le⟩
        nlinarith [ht.2]
  have hφ'le : ∀ t ∈ Icc c 0, Airy.BiD t - D0 - B0 * t ^ 2 / 2 ≤ 0 := fun t ht => by
    have := hmono ht (right_mem_Icc.2 hc0'.le) ht.2
    simp only at this
    linarith
  have hanti : AntitoneOn (fun t => Airy.Bi t - B0 - D0 * t - B0 * t ^ 3 / 6) (Icc c 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c 0)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        exact hφ'le t ⟨ht.1.le, ht.2.le⟩
  have hc := hanti (left_mem_Icc.2 hc0'.le) (right_mem_Icc.2 hc0'.le) hc0'.le
  simp only at hc
  have hc3 : -1 ≤ c ^ 3 := by nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) (neg_nonneg.2 hc0)]
  nlinarith [mul_le_mul_of_nonneg_left hc3 (show 0 ≤ B0 by linarith)]

/-- `Hi′(x) ≤ Hi′(0) = (2/3)Bi′(0)` for `x ≤ 0`. -/
theorem hiDR_le_zero {x : ℝ} (hx : x ≤ 0) : hiDR x ≤ 2 * Airy.BiD 0 / 3 := by
  have h0 : hiDR 0 = 2 * Airy.BiD 0 / 3 := by
    have h := scorerHiD_ofReal 0
    rw [ofReal_zero, scorerHiD_zero, show airyBiD 0 = (Airy.BiD 0 : ℂ) by
      simpa using airyBiD_ofReal 0] at h
    have h' : ((hiDR 0 : ℝ) : ℂ) = ((2 * Airy.BiD 0 / 3 : ℝ) : ℂ) := by
      rw [hiDR, ← h]; push_cast; ring
    exact_mod_cast h'
  rw [← h0]
  have hint : ∀ y : ℝ, IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 3 / 3 + y * t)) (Ioi 0) :=
    fun y => (integrableOn_pow_exp_cube 1 y).congr_fun (fun t _ => by
      simp only [pow_one]; ring_nf) measurableSet_Ioi
  have hle := setIntegral_mono_on (hint x) (hint 0) measurableSet_Ioi fun t (ht : 0 < t) =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) ht.le
  rw [hiDR, hiDR]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- `Gi′ > 0` on `[−1, 0]`: `Gi′ = Bi′ − Hi′ ≥ Bi′(0) − (2/3)Bi′(0)`. -/
theorem giDR_pos_of_ge {x : ℝ} (hx1 : -1 ≤ x) (hx0 : x ≤ 0) : 0 < giDR x := by
  have hD := airyBiD_antitoneOn (c := -1) fun t ht => airyBi_pos_of_ge ht.1.le
  have h1 : Airy.BiD 0 ≤ Airy.BiD x := hD ⟨hx1, hx0⟩ (right_mem_Icc.2 (by norm_num)) hx0
  have := hiDR_le_zero hx0
  have := airyBiD_pos_of_nonneg (le_refl (0 : ℝ))
  rw [giDR_eq]
  linarith

/-- `Bi′² − x Bi²` is decreasing (`(Bi′² − xBi²)′ = −Bi²`): `Bi′(0)² ≤ Bi′(t)² − t Bi(t)²` for `t ≤ 0`. -/
theorem airyBi_energy {t : ℝ} (ht : t ≤ 0) :
    Airy.BiD 0 ^ 2 ≤ Airy.BiD t ^ 2 - t * Airy.Bi t ^ 2 := by
  have hE : ∀ x, HasDerivAt (fun x => Airy.BiD x ^ 2 - x * Airy.Bi x ^ 2) (-Airy.Bi x ^ 2) x :=
    fun x => by
      have := ((Airy.hasDerivAt_BiD x).pow 2).sub ((hasDerivAt_id x).mul
        ((Airy.hasDerivAt_Bi x).pow 2))
      exact this.congr_deriv (by simp only [id]; norm_num; ring)
  have hanti := antitone_of_hasDerivAt_nonpos (f' := fun x => -Airy.Bi x ^ 2) hE
    fun x => neg_nonpos.2 (sq_nonneg _)
  have := hanti ht
  simp only [zero_mul, sub_zero] at this
  exact this

theorem one_div_pi_sq_lt : 1 / π ^ 2 < 5 / 9 * Airy.BiD 0 ^ 2 := by
  obtain ⟨l, -⟩ := airyBiD_zero_bounds
  have hpi := Real.pi_gt_d2
  have hb2 : (0.2009 : ℝ) < Airy.BiD 0 ^ 2 := by nlinarith
  have hp2 : (9.85 : ℝ) < π ^ 2 := by nlinarith
  have := mul_lt_mul'' hb2 hp2 (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- At a zero `t ≤ −1` of `Gi′` with `Gi(t) < 0`: `Gi″(t) = t Gi(t) − 1/π > 0`. -/
theorem giDR_zero_curv {t : ℝ} (ht : t ≤ -1) (h0 : giDR t = 0) (hneg : giR t < 0) :
    0 < t * giR t - 1 / π := by
  have hpi := Real.pi_pos
  have hE := airyBi_energy (by linarith : t ≤ 0)
  rw [giDR_eq, sub_eq_zero] at h0
  have hH := hiDR_le_zero (by linarith : t ≤ 0)
  have hHp := hiDR_pos t
  have hd0 := airyBiD_pos_of_nonneg (le_refl (0 : ℝ))
  have hlow : 5 / 9 * Airy.BiD 0 ^ 2 ≤ -t * Airy.Bi t ^ 2 := by
    rw [h0] at hE
    nlinarith [mul_le_mul hH hH hHp.le (by positivity)]
  have hk := one_div_pi_sq_lt
  rw [giR_eq] at hneg ⊢
  have hHi := hiR_le (show t < 0 by linarith)
  have hHi0 := hiR_pos t
  have hBneg : Airy.Bi t < 0 := by
    by_contra hB
    push Not at hB
    have h1 : Airy.Bi t ≤ 1 / (π * -t) := by linarith
    have h2 : -t * Airy.Bi t ^ 2 ≤ -t * (1 / (π * -t)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB h1 2) (by linarith)
    have h3 : -t * (1 / (π * -t)) ^ 2 ≤ 1 / π ^ 2 := by
      have htp : 0 < -t := by linarith
      rw [div_pow, one_pow, mul_pow, mul_one_div, div_le_div_iff₀
        (mul_pos (pow_pos hpi 2) (pow_pos htp 2)) (pow_pos hpi 2)]
      nlinarith [pow_pos hpi 2, mul_le_mul_of_nonneg_left (show -t ≤ (-t) ^ 2 by nlinarith)
        (pow_pos hpi 2).le]
    linarith
  have hsq : 1 / π ^ 2 < (t * Airy.Bi t) ^ 2 := by
    have : -t * Airy.Bi t ^ 2 ≤ (t * Airy.Bi t) ^ 2 := by
      rw [mul_pow, neg_mul, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have htb : 1 / π < t * Airy.Bi t := by
    have hp : 0 < t * Airy.Bi t := mul_pos_of_neg_of_neg (by linarith) hBneg
    have : (1 / π) ^ 2 < (t * Airy.Bi t) ^ 2 := by rw [div_pow, one_pow]; exact hsq
    exact lt_of_pow_lt_pow_left₀ 2 hp.le this
  nlinarith

/-- **§9.12(ix)**: the real zeros of `Gi` are simple. -/
theorem dlmf_9_12_ix_Gi_simple {x : ℝ} (h : scorerGi x = 0) : scorerGiD x ≠ 0 := by
  have hx : x < 0 := by
    by_contra hx; push Not at hx; exact dlmf_9_12_ix_Gi hx h
  rw [scorerGiD_ofReal_eq, Ne, ofReal_eq_zero]
  rw [scorerGi_ofReal_eq, ofReal_eq_zero, giR_eq, sub_eq_zero] at h
  intro h0
  rcases le_or_gt (-1) x with h1 | h1
  · linarith [giDR_pos_of_ge h1 hx.le]
  rw [giDR_eq, sub_eq_zero] at h0
  have hpi := Real.pi_pos
  have hE := airyBi_energy hx.le
  rw [h0, h] at hE
  have hH := hiDR_le_zero hx.le
  have hHp := hiDR_pos x
  have hHi := hiR_le hx
  have hHi0 := hiR_pos x
  have h3 : -x * hiR x ^ 2 ≤ 1 / π ^ 2 := by
    calc -x * hiR x ^ 2 ≤ -x * (1 / (π * -x)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHi0.le hHi 2) (by linarith)
      _ ≤ 1 / π ^ 2 := by
          have htp : 0 < -x := by linarith
          rw [div_pow, one_pow, mul_pow, mul_one_div, div_le_div_iff₀
            (mul_pos (pow_pos hpi 2) (pow_pos htp 2)) (pow_pos hpi 2)]
          nlinarith [pow_pos hpi 2, mul_le_mul_of_nonneg_left (show -x ≤ (-x) ^ 2 by nlinarith)
            (pow_pos hpi 2).le]
  have := one_div_pi_sq_lt
  nlinarith [mul_le_mul hH hH hHp.le (by linarith [airyBiD_pos_of_nonneg (le_refl (0 : ℝ))])]

/-- **§9.12(ix)**: the real zeros of `Gi′` are simple (`Gi″ = x Gi − 1/π ≠ 0` there). -/
theorem dlmf_9_12_ix_GiD_simple {x : ℝ} (h : scorerGiD x = 0) :
    (x : ℂ) * scorerGi x - 1 / π ≠ 0 := by
  rcases le_or_gt 0 x with hx | hx
  · exact (dlmf_9_12_ix_GiD.2 x hx h).2.2
  rw [scorerGiD_ofReal_eq, ofReal_eq_zero] at h
  rw [scorerGi_ofReal_eq, show (x : ℂ) * (giR x : ℂ) - 1 / π = ((x * giR x - 1 / π : ℝ) : ℂ) by
    push_cast; ring, Ne, ofReal_eq_zero]
  have hx1 : x < -1 := by
    by_contra h1; push Not at h1; linarith [giDR_pos_of_ge h1 hx.le]
  have hpi := Real.pi_pos
  rcases lt_trichotomy (giR x) 0 with hg | hg | hg
  · exact (giDR_zero_curv hx1.le h hg).ne'
  · rw [hg]; simp [hpi.ne']
  · have : x * giR x < 0 := mul_neg_of_neg_of_pos hx hg
    have : 0 < 1 / π := by positivity
    linarith

/-- Near a point with `f(p) = 0` … sign of `f` from `f′(p) > 0`. -/
theorem exists_sign_of_deriv_pos {f : ℝ → ℝ} {p d : ℝ} (hf : HasDerivAt f d p) (hd : 0 < d) :
    ∃ δ > 0, (∀ t ∈ Ioo (p - δ) p, f t < f p) ∧ ∀ t ∈ Ioo p (p + δ), f p < f t := by
  have hev : ∀ᶠ y in 𝓝[≠] p, 0 < slope f p y :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδp⟩ := hev
  refine ⟨δ, hδ, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hδp (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      (ne_of_lt ht.2)
    rw [slope_def_field] at h
    have hneg : t - p < 0 := by linarith [ht.2]
    have := (div_pos_iff.1 h).resolve_left (fun h' => by linarith [h'.2])
    linarith [this.1]
  · have h := hδp (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      (ne_of_gt ht.1)
    rw [slope_def_field] at h
    exact sub_pos.1 ((div_pos_iff_of_pos_right (by linarith [ht.1])).1 h)

/-- A differentiable `f` with `f′ > 0` at every zero in `[c, d]` cannot vanish at both `c` and `d`. -/
theorem not_zero_zero_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {c d : ℝ}
    (hcd : c < d) (hc : f c = 0) (hd : f d = 0) (hpos : ∀ t ∈ Icc c d, f t = 0 → 0 < f' t) :
    False := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  obtain ⟨δ, hδ, -, hr⟩ := exists_sign_of_deriv_pos (hf c) (hpos c (left_mem_Icc.2 hcd.le) hc)
  set e := c + min δ (d - c) / 2 with he
  have hm : 0 < min δ (d - c) := lt_min hδ (by linarith)
  have hec : c < e := by rw [he]; linarith
  have hed : e < d := by rw [he]; linarith [min_le_right δ (d - c)]
  have hfe : 0 < f e := by
    have := hr e ⟨hec, by rw [he]; linarith [min_le_left δ (d - c)]⟩; rwa [hc] at this
  set S := {t : ℝ | t ∈ Icc e d ∧ f t ≤ 0}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hSn : S.Nonempty := ⟨d, ⟨hed.le, le_rfl⟩, hd.le⟩
  have hSb : BddBelow S := ⟨e, fun t ht => ht.1.1⟩
  set p := sInf S
  obtain ⟨⟨hpe, hpd⟩, hfp⟩ := hSc.csInf_mem hSn hSb
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' hpe hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (f p) (f e) from ⟨hfp, hfe.le⟩)
  have hqp : p ≤ q := csInf_le hSb ⟨⟨hq.1, hq.2.trans hpd⟩, hq0.le⟩
  have hq_eq : q = p := le_antisymm hq.2 hqp
  rw [hq_eq] at hq0
  have hpos' : ∀ t ∈ Ioo c p, 0 < f t := fun t ht => by
    rcases le_or_gt e t with h | h
    · by_contra h'
      push Not at h'
      have := csInf_le hSb ⟨⟨h, ht.2.le.trans hpd⟩, h'⟩
      linarith [ht.2]
    · have := hr t ⟨ht.1, by rw [he] at h; linarith [min_le_left δ (d - c)]⟩
      rwa [hc] at this
  obtain ⟨δ', hδ', hl, -⟩ := exists_sign_of_deriv_pos (hf p)
    (hpos p ⟨by linarith, hpd⟩ hq0)
  set t := p - min δ' (p - c) / 2 with ht
  have hm' : 0 < min δ' (p - c) := lt_min hδ' (by linarith)
  have h1 := hl t ⟨by rw [ht]; linarith [min_le_left δ' (p - c)], by rw [ht]; linarith⟩
  have h2 := hpos' t ⟨by rw [ht]; linarith [min_le_right δ' (p - c)], by rw [ht]; linarith⟩
  rw [hq0] at h1
  linarith

/-- A continuous `f` without zeros on `[c, d]` keeps the sign of `f(c)`. -/
theorem pos_of_no_zero {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ}
    (hz : ∀ t ∈ Icc c d, f t ≠ 0) (hc : 0 < f c) : ∀ t ∈ Icc c d, 0 < f t := by
  intro t ht
  by_contra h
  push Not at h
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f t) (f c) from ⟨h, hc.le⟩)
  exact hz s ⟨hs.1, hs.2.trans ht.2⟩ hs0

/-- **§9.12(ix)**, interlacing (second half): between two negative zeros of `Gi′` lies a zero of
`Gi`. -/
theorem dlmf_9_12_ix_interlace_GiD {c d : ℝ} (hcd : c < d) (hd : d < 0) (hc0 : scorerGiD c = 0)
    (hd0 : scorerGiD d = 0) : ∃ x ∈ Ioo c d, scorerGi x = 0 := by
  by_contra hno
  push Not at hno
  have hz : ∀ t ∈ Icc c d, giR t ≠ 0 := fun t ht h0 => by
    have h0' : scorerGi t = 0 := by rw [scorerGi_ofReal_eq, h0, ofReal_zero]
    rcases ht.1.lt_or_eq with h1 | h1
    · rcases ht.2.lt_or_eq with h2 | h2
      · exact hno t ⟨h1, h2⟩ h0'
      · rw [h2] at h0'; exact dlmf_9_12_ix_Gi_simple h0' hd0
    · rw [← h1] at h0'; exact dlmf_9_12_ix_Gi_simple h0' hc0
  rw [scorerGiD_ofReal_eq, ofReal_eq_zero] at hc0 hd0
  have hd1 : d < -1 := by
    by_contra h1; push Not at h1; linarith [giDR_pos_of_ge h1 hd.le]
  rcases lt_or_gt_of_ne (hz c (left_mem_Icc.2 hcd.le)) with hneg | hposc
  · -- `Gi < 0` on `[c, d]`: every zero of `Gi′` there has `Gi″ > 0`
    have hall : ∀ t ∈ Icc c d, giR t < 0 := by
      have := pos_of_no_zero (f := fun t => -giR t) continuous_giR.neg
        (fun t ht h => hz t ht (neg_eq_zero.1 h)) (by simpa using hneg)
      exact fun t ht => by simpa using this t ht
    exact not_zero_zero_of_deriv_pos (f' := fun x => x * giR x - 1 / π) hasDerivAt_giDR hcd hc0
      hd0 fun t ht h0 => giDR_zero_curv (by linarith [ht.2]) h0 (hall t ht)
  · -- `Gi > 0` on `[c, d]`: `Gi″ = x Gi − 1/π < 0`, so `Gi′` is strictly decreasing
    have hall := pos_of_no_zero continuous_giR hz hposc
    have hanti : StrictAntiOn giDR (Icc c d) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc c d) continuous_giDR.continuousOn
        (fun t _ => (hasDerivAt_giDR t).hasDerivWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          have := hall t ⟨ht.1.le, ht.2.le⟩
          have : t * giR t < 0 := mul_neg_of_neg_of_pos (by linarith [ht.2]) this
          have : 0 < 1 / π := by positivity
          linarith
    have := hanti (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
    rw [hc0, hd0] at this
    exact lt_irrefl _ this

/-- **§9.12(ix)**: the negative zeros of `Gi` and `Gi′` are interlaced: between two zeros of either
lies a zero of the other, and they have no common zero. -/
theorem dlmf_9_12_ix_interlace :
    (∀ a b : ℝ, a < b → b < 0 → scorerGi a = 0 → scorerGi b = 0 →
      ∃ c ∈ Ioo a b, scorerGiD c = 0) ∧
    (∀ c d : ℝ, c < d → d < 0 → scorerGiD c = 0 → scorerGiD d = 0 →
      ∃ x ∈ Ioo c d, scorerGi x = 0) ∧
    ∀ x : ℝ, scorerGi x = 0 → scorerGiD x ≠ 0 :=
  ⟨fun _ _ hab _ ha hb => dlmf_9_12_ix_interlace_Gi hab ha hb,
    fun _ _ hcd hd hc0 hd0 => dlmf_9_12_ix_interlace_GiD hcd hd hc0 hd0,
    fun _ h => dlmf_9_12_ix_Gi_simple h⟩

end Azurite.DLMF
