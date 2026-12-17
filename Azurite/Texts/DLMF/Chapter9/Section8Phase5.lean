/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8NemesBound
public import Azurite.Texts.DLMF.Chapter9.Section8NemesBoundD

@[expose] public section

/-!
# 9.8.22, 9.8.23 to one more order: the fifth coefficients

`airy_phase_expansion5` is `airy_phase_expansion` with five terms (`W = P(u) + O(u⁶)` from 9.8.20,
9.8.21 with `n = 6`), giving `θ`, `ϕ` to `O(|x|^{−33/2})`. Comparing with Nemes's bounds pins down
the fifth coefficients, which DLMF does not print:

  `c₅ = 1683480621875/2415919104` (θ, `airyThetaCoeff 4`),
  `c̃₅ = −1838183317201/2415919104` (ϕ, `airyPhiCoeff 4`).

They feed the `t^{−10}` terms of 9.9.18–9.9.21.
-/

open Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

theorem abs_poly5_le {a b c d e u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |a + b * u + c * u ^ 2 + d * u ^ 3 + e * u ^ 4| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h := abs_poly3_le (a := a) (b := b) (c := c) (d := d) hu0 hu1
  have h4 : |e * u ^ 4| ≤ |e| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 4)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
  have := abs_add_le (a + b * u + c * u ^ 2 + d * u ^ 3) (e * u ^ 4)
  linarith

theorem abs_poly5_one_le {b1 b2 b3 b4 b5 u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 + b5 * u ^ 5| ≤
      1 + |b1| + |b2| + |b3| + |b4| + |b5| := by
  have h := abs_poly4_le (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) hu0 hu1
  have h5 : |b5 * u ^ 5| ≤ |b5| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 5)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
  have := abs_add_le (1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4) (b5 * u ^ 5)
  linarith

/-- The pointwise bound with five terms: `|−s/W + sB(u)| ≤ K₀ s u⁶`. -/
theorem phase_deriv_bound5 {α1 α2 α3 α4 α5 b1 b2 b3 b4 b5 C ω s Wv u : ℝ}
    (hb1 : b1 = -α1) (hb2 : b2 = -α2 - α1 * b1) (hb3 : b3 = -α3 - α2 * b1 - α1 * b2)
    (hb4 : b4 = -α4 - α3 * b1 - α2 * b2 - α1 * b3)
    (hb5 : b5 = -α5 - α4 * b1 - α3 * b2 - α2 * b3 - α1 * b4) (hω : 0 < ω) (hs : 0 < s)
    (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hW : |Wv - (1 + α1 * u + α2 * u ^ 2 + α3 * u ^ 3 + α4 * u ^ 4 + α5 * u ^ 5)| ≤ C * u ^ 6)
    (hWω : ω ≤ Wv) :
    |-s / Wv + s * (1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 + b5 * u ^ 5)| ≤
      (C * (1 + |b1| + |b2| + |b3| + |b4| + |b5|) +
        (|α1 * b5 + α2 * b4 + α3 * b3 + α4 * b2 + α5 * b1| + |α2 * b5 + α3 * b4 + α4 * b3 + α5 * b2| +
          |α3 * b5 + α4 * b4 + α5 * b3| + |α4 * b5 + α5 * b4| + |α5 * b5|)) / ω * (s * u ^ 6) := by
  set P := 1 + α1 * u + α2 * u ^ 2 + α3 * u ^ 3 + α4 * u ^ 4 + α5 * u ^ 5 with hP
  set B := 1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 + b5 * u ^ 5 with hB
  set Bm := 1 + |b1| + |b2| + |b3| + |b4| + |b5|
  set Q := (α1 * b5 + α2 * b4 + α3 * b3 + α4 * b2 + α5 * b1) +
    (α2 * b5 + α3 * b4 + α4 * b3 + α5 * b2) * u + (α3 * b5 + α4 * b4 + α5 * b3) * u ^ 2 +
    (α4 * b5 + α5 * b4) * u ^ 3 + α5 * b5 * u ^ 4 with hQ
  set Qm := |α1 * b5 + α2 * b4 + α3 * b3 + α4 * b2 + α5 * b1| +
    |α2 * b5 + α3 * b4 + α4 * b3 + α5 * b2| + |α3 * b5 + α4 * b4 + α5 * b3| +
    |α4 * b5 + α5 * b4| + |α5 * b5|
  have hWp : 0 < Wv := lt_of_lt_of_le hω hWω
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans hW
    exact nonneg_of_mul_nonneg_left this (pow_pos hu0 6)
  have hPB : P * B - 1 = u ^ 6 * Q := by
    simp only [hP, hB, hQ]
    linear_combination u * hb1 + u ^ 2 * hb2 + u ^ 3 * hb3 + u ^ 4 * hb4 + u ^ 5 * hb5
  have hBb : |B| ≤ Bm := abs_poly5_one_le hu0.le hu1
  have hQb : |Q| ≤ Qm := abs_poly5_le hu0.le hu1
  have hWB : |Wv * B - 1| ≤ (C * Bm + Qm) * u ^ 6 := by
    have e : Wv * B - 1 = (Wv - P) * B + u ^ 6 * Q := by rw [← hPB]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0.le _)]
    have h1 := mul_le_mul hW hBb (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hQb (pow_nonneg hu0.le 6)
    linarith
  have e : -s / Wv + s * B = s * (Wv * B - 1) / Wv := by field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hWp, div_le_iff₀ hWp]
  have hK : 0 ≤ (C * Bm + Qm) * u ^ 6 := (abs_nonneg _).trans hWB
  calc s * |Wv * B - 1| ≤ s * ((C * Bm + Qm) * u ^ 6) := mul_le_mul_of_nonneg_left hWB hs.le
    _ = (C * Bm + Qm) * u ^ 6 / ω * ω * s := by field_simp
    _ ≤ (C * Bm + Qm) * u ^ 6 / ω * Wv * s := by gcongr
    _ = (C * Bm + Qm) / ω * (s * u ^ 6) * Wv := by ring

/-- The expansion lemma with five terms. -/
theorem airy_phase_expansion5 {ψ W : ℝ → ℝ} {α1 α2 α3 α4 α5 b1 b2 b3 b4 b5 C ω : ℝ}
    (hb1 : b1 = -α1) (hb2 : b2 = -α2 - α1 * b1) (hb3 : b3 = -α3 - α2 * b1 - α1 * b2)
    (hb4 : b4 = -α4 - α3 * b1 - α2 * b2 - α1 * b3)
    (hb5 : b5 = -α5 - α4 * b1 - α3 * b2 - α2 * b3 - α1 * b4) (hω : 0 < ω)
    (hψ : ∀ x < 0, HasDerivAt ψ (-Real.sqrt (-x) / W x) x)
    (hW : ∀ x ≤ -1, |W x - (1 + α1 * (1 / (-x) ^ 3) + α2 * (1 / (-x) ^ 3) ^ 2 +
      α3 * (1 / (-x) ^ 3) ^ 3 + α4 * (1 / (-x) ^ 3) ^ 4 + α5 * (1 / (-x) ^ 3) ^ 5)| ≤
        C * (1 / (-x) ^ 3) ^ 6)
    (hWω : ∀ x ≤ -1, ω ≤ W x) :
    ∃ L, Tendsto (fun x => ψ x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)) atBot (𝓝 L) ∧ ∃ K, ∀ x ≤ -1,
      |ψ x - (L + (2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * b1 * (-x) ^ (-3 / 2 : ℝ) -
        2 / 9 * b2 * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * b3 * (-x) ^ (-15 / 2 : ℝ) -
        2 / 21 * b4 * (-x) ^ (-21 / 2 : ℝ) - 2 / 27 * b5 * (-x) ^ (-27 / 2 : ℝ)))| ≤
          K * (-x) ^ (-33 / 2 : ℝ) := by
  -- the correction `Z` and its derivative
  set Z : ℝ → ℝ := fun x => 2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * b1 * (-x) ^ (-3 / 2 : ℝ) -
    2 / 9 * b2 * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * b3 * (-x) ^ (-15 / 2 : ℝ) -
    2 / 21 * b4 * (-x) ^ (-21 / 2 : ℝ) - 2 / 27 * b5 * (-x) ^ (-27 / 2 : ℝ) with hZ
  set Bf : ℝ → ℝ := fun u => 1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 + b5 * u ^ 5
    with hBf
  have hZd : ∀ x < 0, HasDerivAt Z (-(Real.sqrt (-x) * Bf (1 / (-x) ^ 3))) x := fun x hx => by
    have h := ((((((hasDerivAt_neg_rpow hx (3 / 2)).const_mul (2 / 3)).sub
      ((hasDerivAt_neg_rpow hx (-3 / 2)).const_mul (2 / 3 * b1))).sub
      ((hasDerivAt_neg_rpow hx (-9 / 2)).const_mul (2 / 9 * b2))).sub
      ((hasDerivAt_neg_rpow hx (-15 / 2)).const_mul (2 / 15 * b3))).sub
      ((hasDerivAt_neg_rpow hx (-21 / 2)).const_mul (2 / 21 * b4))).sub
      ((hasDerivAt_neg_rpow hx (-27 / 2)).const_mul (2 / 27 * b5))
    refine h.congr_deriv ?_
    have hs := Real.sqrt_pos.2 (by linarith : 0 < -x)
    have hy : -x = Real.sqrt (-x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    simp only [hBf]
    generalize hsd : Real.sqrt (-x) = s at hs hy
    rw [show (3 / 2 : ℝ) - 1 = ((1 : ℤ) : ℝ) / 2 by norm_num,
      show (-3 / 2 : ℝ) - 1 = ((-5 : ℤ) : ℝ) / 2 by norm_num,
      show (-9 / 2 : ℝ) - 1 = ((-11 : ℤ) : ℝ) / 2 by norm_num,
      show (-15 / 2 : ℝ) - 1 = ((-17 : ℤ) : ℝ) / 2 by norm_num,
      show (-21 / 2 : ℝ) - 1 = ((-23 : ℤ) : ℝ) / 2 by norm_num,
      show (-27 / 2 : ℝ) - 1 = ((-29 : ℤ) : ℝ) / 2 by norm_num]
    simp only [neg_rpow_half_eq hx, hsd]
    rw [hy]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  set Φ : ℝ → ℝ := fun x => ψ x - Z x with hΦ
  have hΦd : ∀ x < 0, HasDerivAt Φ (-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)) x :=
    fun x hx => ((hψ x hx).sub (hZd x hx)).congr_deriv (by ring)
  set K0 := (C * (1 + |b1| + |b2| + |b3| + |b4| + |b5|) +
    (|α1 * b5 + α2 * b4 + α3 * b3 + α4 * b2 + α5 * b1| + |α2 * b5 + α3 * b4 + α4 * b3 + α5 * b2| +
      |α3 * b5 + α4 * b4 + α5 * b3| + |α4 * b5 + α5 * b4| + |α5 * b5|)) / ω with hK0
  have hΦb : ∀ x ≤ -1, |-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)| ≤
      K0 * (-x) ^ (-35 / 2 : ℝ) := by
    intro x hx
    have hy : 1 ≤ -x := by linarith
    have hu0 : 0 < 1 / (-x) ^ 3 := by positivity
    have hu1 : 1 / (-x) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hy
    have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
    have h := phase_deriv_bound5 hb1 hb2 hb3 hb4 hb5 hω hs hu0 hu1 (hW x hx) (hWω x hx)
    have hpow : Real.sqrt (-x) * (1 / (-x) ^ 3) ^ 6 = (-x) ^ (-35 / 2 : ℝ) := by
      rw [show (-35 / 2 : ℝ) = ((-35 : ℤ) : ℝ) / 2 by norm_num, neg_rpow_half_eq (by linarith)]
      have hy2 : -x = Real.sqrt (-x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      generalize hsd : Real.sqrt (-x) = s at hs hy2
      rw [hy2]
      simp only [zpow_neg, zpow_ofNat]
      field_simp
    rw [← hpow]
    exact h
  have hK0n : 0 ≤ K0 := by
    have := (abs_nonneg _).trans (hΦb (-1) le_rfl)
    norm_num at this
    exact this
  set G : ℝ → ℝ := fun x => 2 * K0 / 33 * (-x) ^ (-33 / 2 : ℝ) with hG
  have hGd : ∀ x < 0, HasDerivAt G (K0 * (-x) ^ (-35 / 2 : ℝ)) x := fun x hx => by
    have := (hasDerivAt_neg_rpow hx (-33 / 2)).const_mul (2 * K0 / 33)
    refine this.congr_deriv ?_
    rw [show (-33 / 2 : ℝ) - 1 = -35 / 2 by norm_num]; ring
  have hcont : ∀ {f f' : ℝ → ℝ}, (∀ x < 0, HasDerivAt f (f' x) x) →
      ContinuousOn f (Iic (-1)) := fun hd x hx =>
    (hd x (by simp at hx; linarith)).continuousAt.continuousWithinAt
  have hdiff : ∀ {f f' : ℝ → ℝ}, (∀ x < 0, HasDerivAt f (f' x) x) →
      DifferentiableOn ℝ f (interior (Iic (-1))) := fun hd x hx => by
    rw [interior_Iic] at hx
    exact (hd x (by simp at hx; linarith)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (fun x => Φ x + G x) (Iic (-1)) := by
    have hd : ∀ x < 0, HasDerivAt (fun x => Φ x + G x)
        ((-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)) +
          K0 * (-x) ^ (-35 / 2 : ℝ)) x := fun x hx => (hΦd x hx).add (hGd x hx)
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) (hcont hd) (hdiff hd) fun x hx => ?_
    rw [interior_Iic] at hx
    have hx' : x < -1 := hx
    rw [(hd x (by linarith)).deriv]
    have := (abs_le.1 (hΦb x hx'.le)).1
    linarith
  have hanti : AntitoneOn (fun x => Φ x - G x) (Iic (-1)) := by
    have hd : ∀ x < 0, HasDerivAt (fun x => Φ x - G x)
        ((-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)) -
          K0 * (-x) ^ (-35 / 2 : ℝ)) x := fun x hx => (hΦd x hx).sub (hGd x hx)
    refine antitoneOn_of_deriv_nonpos (convex_Iic _) (hcont hd) (hdiff hd) fun x hx => ?_
    rw [interior_Iic] at hx
    have hx' : x < -1 := hx
    rw [(hd x (by linarith)).deriv]
    have := (abs_le.1 (hΦb x hx'.le)).2
    linarith
  have hGn : ∀ x ≤ -1, 0 ≤ G x := fun x hx => by
    simp only [hG]; have : (0 : ℝ) < -x := by linarith
    positivity
  -- the limit
  set f : ℝ → ℝ := fun x => Φ (min x (-1)) + G (min x (-1)) with hf
  have hfm : Monotone f := fun a b hab =>
    hmono (min_le_right a (-1)) (min_le_right b (-1)) (min_le_min_right _ hab)
  have hfb : BddBelow (Set.range f) := by
    refine ⟨Φ (-1) - G (-1), ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := hanti (min_le_right x (-1)) (show (-1 : ℝ) ∈ Set.Iic (-1 : ℝ) from le_rfl)
      (min_le_right _ _)
    have h2 := hGn (min x (-1)) (min_le_right _ _)
    simp only [hf] at *
    linarith
  have hfl := tendsto_atBot_ciInf hfm hfb
  set L := ⨅ x, f x with hL
  have hGt : Tendsto G atBot (𝓝 0) := by
    simpa using (tendsto_neg_rpow_atBot (p := -33 / 2) (by norm_num)).const_mul (2 * K0 / 33)
  have hΦt : Tendsto Φ atBot (𝓝 L) := by
    have := hfl.sub hGt
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_le_atBot (-1)] with x hx
    simp only [hf, min_eq_left hx]
    ring
  have hZt : Tendsto (fun x => Z x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)) atBot (𝓝 0) := by
    have t1 := (tendsto_neg_rpow_atBot (p := -3 / 2) (by norm_num)).const_mul (2 / 3 * b1)
    have t2 := (tendsto_neg_rpow_atBot (p := -9 / 2) (by norm_num)).const_mul (2 / 9 * b2)
    have t3 := (tendsto_neg_rpow_atBot (p := -15 / 2) (by norm_num)).const_mul (2 / 15 * b3)
    have t4 := (tendsto_neg_rpow_atBot (p := -21 / 2) (by norm_num)).const_mul (2 / 21 * b4)
    have t5 := (tendsto_neg_rpow_atBot (p := -27 / 2) (by norm_num)).const_mul (2 / 27 * b5)
    have := ((((t1.add t2).add t3).add t4).add t5).neg
    simp only [mul_zero, add_zero, neg_zero] at this
    refine this.congr fun x => ?_
    simp only [hZ]
    ring
  refine ⟨L, ?_, 2 * K0 / 33, fun x hx => ?_⟩
  · have := hΦt.add hZt
    rw [add_zero] at this
    refine this.congr fun x => ?_
    simp only [hΦ]
    ring
  · have h1 : L ≤ Φ x + G x := by
      have hlim := hΦt.add hGt
      rw [add_zero] at hlim
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_le_atBot x] with x' hx'
      exact hmono (show x' ∈ Set.Iic (-1 : ℝ) from hx'.trans hx) hx hx'
    have h2 : Φ x - G x ≤ L := by
      have hlim := hΦt.sub hGt
      rw [sub_zero] at hlim
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_le_atBot x] with x' hx'
      exact hanti (show x' ∈ Set.Iic (-1 : ℝ) from hx'.trans hx) hx hx'
    have e : ψ x - (L + Z x) = Φ x - L := by simp only [hΦ]; ring
    rw [e, abs_le]
    simp only [hG] at h1 h2
    constructor <;> linarith

/-! ### `θ` to five terms -/

theorem airyMCoeff_five : airyMCoeff 5 = 1698294472875 / 268435456 := by
  norm_num [airyMCoeff, Nat.doubleFactorial, Nat.factorial]

/-- `W = π|x|^{1/2}M²` to `O(u⁶)` (9.8.20, `n = 6`). -/
theorem airyW_theta_approx6 {x : ℝ} (hx : x ≤ -1) :
    |π * Real.sqrt (-x) * airyM x ^ 2 - (1 + -5 / 32 * (1 / (-x) ^ 3) +
      1155 / 2048 * (1 / (-x) ^ 3) ^ 2 + -425425 / 65536 * (1 / (-x) ^ 3) ^ 3 +
      1301375075 / 8388608 * (1 / (-x) ^ 3) ^ 4 + -1698294472875 / 268435456 * (1 / (-x) ^ 3) ^ 5)| ≤
      airyMCoeff 6 * (1 / (-x) ^ 3) ^ 6 := by
  have hx0 : x < 0 := by linarith
  have hx' : x ≠ 0 := hx0.ne
  have h := dlmf_9_8_20 hx0 6
  obtain ⟨h0, h1, h2, h3, h4⟩ := airyMCoeff_vals
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2, h3, h4,
    airyMCoeff_five] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hp := Real.pi_pos
  have hy : 0 < -x := by linarith
  have hS : (1 : ℝ) / x ^ (3 * 0) + 5 / 32 / x ^ (3 * 1) + 1155 / 2048 / x ^ (3 * 2) +
      425425 / 65536 / x ^ (3 * 3) + 1301375075 / 8388608 / x ^ (3 * 4) +
      1698294472875 / 268435456 / x ^ (3 * 5) =
      1 + -5 / 32 * (1 / (-x) ^ 3) + 1155 / 2048 * (1 / (-x) ^ 3) ^ 2 +
        -425425 / 65536 * (1 / (-x) ^ 3) ^ 3 + 1301375075 / 8388608 * (1 / (-x) ^ 3) ^ 4 +
        -1698294472875 / 268435456 * (1 / (-x) ^ 3) ^ 5 := by
    field_simp
    ring
  rw [hS] at h
  set P := 1 + -5 / 32 * (1 / (-x) ^ 3) + 1155 / 2048 * (1 / (-x) ^ 3) ^ 2 +
    -425425 / 65536 * (1 / (-x) ^ 3) ^ 3 + 1301375075 / 8388608 * (1 / (-x) ^ 3) ^ 4 +
    -1698294472875 / 268435456 * (1 / (-x) ^ 3) ^ 5
  have e : π * Real.sqrt (-x) * airyM x ^ 2 - P =
      π * Real.sqrt (-x) * ((-1) ^ 6 * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * P)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity), abs_of_nonneg h.1]
  calc π * Real.sqrt (-x) * ((-1) ^ 6 * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * P))
      ≤ π * Real.sqrt (-x) * (1 / (π * Real.sqrt (-x)) * (airyMCoeff 6 / (-x) ^ (3 * 6))) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = airyMCoeff 6 * (1 / (-x) ^ 3) ^ 6 := by field_simp; ring

theorem airyTheta_expansion5 : ∃ L, Tendsto (fun x => airyTheta x - 2 / 3 * (-x) ^ (3 / 2 : ℝ))
    atBot (𝓝 L) ∧ ∃ K, ∀ x ≤ -1,
      |airyTheta x - (L + (2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * (5 / 32) * (-x) ^ (-3 / 2 : ℝ) -
        2 / 9 * (-1105 / 2048) * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * (414125 / 65536) *
        (-x) ^ (-15 / 2 : ℝ) - 2 / 21 * (-1282031525 / 8388608) * (-x) ^ (-21 / 2 : ℝ) -
        2 / 27 * (1683480621875 / 268435456) * (-x) ^ (-27 / 2 : ℝ)))| ≤
        K * (-x) ^ (-33 / 2 : ℝ) :=
  airy_phase_expansion5 (α1 := -5 / 32) (α2 := 1155 / 2048) (α3 := -425425 / 65536)
    (α4 := 1301375075 / 8388608) (α5 := -1698294472875 / 268435456) (C := airyMCoeff 6)
    (ω := 27 / 32) (W := fun x => π * Real.sqrt (-x) * airyM x ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by
      refine (hasDerivAt_airyTheta x).congr_deriv ?_
      have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
      have := (airyM_pos x).ne'
      have := Real.pi_pos.ne'
      field_simp)
    (fun x hx => airyW_theta_approx6 hx)
    (fun x hx => by
      have h := (airyW_theta_bounds (by linarith : x < 0)).1
      have hu : 1 / (-x) ^ 3 ≤ 1 := by
        rw [div_le_one (pow_pos (by linarith) 3)]; exact one_le_pow₀ (by linarith)
      linarith)

theorem phase_poly_eq5 {x : ℝ} (hx : x < 0) (c1 c2 c3 c4 c5 : ℝ) :
    2 / 3 * (-x) ^ (3 / 2 : ℝ) * (1 + c1 / x ^ 3 + c2 / x ^ 6 + c3 / x ^ 9 + c4 / x ^ 12 +
      c5 / x ^ 15) =
      2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * c1 * (-x) ^ (-3 / 2 : ℝ) +
        2 / 3 * c2 * (-x) ^ (-9 / 2 : ℝ) - 2 / 3 * c3 * (-x) ^ (-15 / 2 : ℝ) +
        2 / 3 * c4 * (-x) ^ (-21 / 2 : ℝ) - 2 / 3 * c5 * (-x) ^ (-27 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = ((3 : ℤ) : ℝ) / 2 by norm_num,
    show (-3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num,
    show (-9 / 2 : ℝ) = ((-9 : ℤ) : ℝ) / 2 by norm_num,
    show (-15 / 2 : ℝ) = ((-15 : ℤ) : ℝ) / 2 by norm_num,
    show (-21 / 2 : ℝ) = ((-21 : ℤ) : ℝ) / 2 by norm_num,
    show (-27 / 2 : ℝ) = ((-27 : ℤ) : ℝ) / 2 by norm_num]
  simp only [neg_rpow_half_eq hx]
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hy : x = -Real.sqrt (-x) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; ring
  generalize Real.sqrt (-x) = s at hs hy ⊢
  subst hy
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- **9.8.22 to five terms**: `θ(x) = π/4 + ⅔(−x)^{3/2}(1 + ⋯ + c₅x^{−15}) + O((−x)^{−33/2})` with
`c₅ = 1683480621875/2415919104`. -/
theorem airyTheta_five :
    ∃ K, ∀ x ≤ -1, |airyTheta x - (π / 4 + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + 5 / 32 / x ^ 3 + 1105 / 6144 / x ^ 6 + 82825 / 65536 / x ^ 9 +
          1282031525 / 58720256 / x ^ 12 + 1683480621875 / 2415919104 / x ^ 15))| ≤
        K * (-x) ^ (-33 / 2 : ℝ) := by
  obtain ⟨L, hL, K, hK⟩ := airyTheta_expansion5
  have hLe : L = π / 4 := tendsto_nhds_unique hL tendsto_airyThetaD
  subst hLe
  refine ⟨K, fun x hx => ?_⟩
  rw [phase_poly_eq5 (by linarith : x < 0)]
  convert hK x hx using 3
  ring

theorem neg_nemesX_rpow_33 {ξ : ℝ} (hξ : 0 < ξ) :
    (-nemesX ξ) ^ (-33 / 2 : ℝ) = (2 / 3) ^ 11 / ξ ^ 11 := by
  rw [nemesX, neg_neg, ← Real.rpow_mul (by positivity)]
  rw [show (2 / 3 : ℝ) * (-33 / 2) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  field_simp

/-- The five coefficients of `θ`. -/
noncomputable def airyThetaCoeff5 : ℕ → ℝ
  | 0 => 5 / 32
  | 1 => 1105 / 6144
  | 2 => 82825 / 65536
  | 3 => 1282031525 / 58720256
  | 4 => 1683480621875 / 2415919104
  | _ => 0

theorem airyThetaCoeff_eq5 : ∀ k < 5, airyThetaCoeff k = airyThetaCoeff5 k := by
  obtain ⟨K, hK⟩ := airyTheta_five
  set e : ℕ → ℝ := fun k =>
    (-1) ^ (k + 1) * (4 / 9) ^ (k + 1) * (airyThetaCoeff5 k - airyThetaCoeff k) with hedef
  have hb : ∀ ξ, 2 / 3 ≤ ξ → |∑ j ∈ Finset.range 5, e j / ξ ^ (2 * j + 1)| ≤
      (|K| * (2 / 3) ^ 11 + nemesMoment 5 / π) / ξ ^ (2 * 5 + 1) := by
    intro ξ hξ
    have hξp : 0 < ξ := by linarith
    have hp := Real.pi_pos
    have hB := hK (nemesX ξ) (nemesX_le_neg_one hξ)
    rw [nemesX_rpow hξp.le, neg_nemesX_rpow_33 hξp] at hB
    have hA := nemes_theta_bound hξp 5
    have hx3 : nemesX ξ ^ 3 = -(9 / 4 * ξ ^ 2) := by rw [← neg_nemesX_cube hξp.le]; ring
    have hθ : airyTheta (nemesX ξ) = airyThetaD (nemesX ξ) + ξ := by
      rw [airyThetaD, nemesX_rpow hξp.le]; ring
    set EA := airyThetaD (nemesX ξ) - π / 4 +
      ∑ k ∈ Finset.range 5, (-1) ^ k * nemesMoment k / (π * ξ ^ (2 * k + 1)) with hEA
    set EB := airyTheta (nemesX ξ) - (π / 4 + ξ * (1 + 5 / 32 / nemesX ξ ^ 3 +
      1105 / 6144 / nemesX ξ ^ 6 + 82825 / 65536 / nemesX ξ ^ 9 +
      1282031525 / 58720256 / nemesX ξ ^ 12 + 1683480621875 / 2415919104 / nemesX ξ ^ 15))
      with hEB
    have hS : ∑ j ∈ Finset.range 5, e j / ξ ^ (2 * j + 1) = EA - EB := by
      rw [hEA, hEB, hθ, hedef]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, airyThetaCoeff5, airyThetaCoeff]
      rw [show nemesX ξ ^ 6 = (nemesX ξ ^ 3) ^ 2 by ring, show nemesX ξ ^ 9 = (nemesX ξ ^ 3) ^ 3 by ring,
        show nemesX ξ ^ 12 = (nemesX ξ ^ 3) ^ 4 by ring,
        show nemesX ξ ^ 15 = (nemesX ξ ^ 3) ^ 5 by ring, hx3]
      field_simp
      ring
    rw [hS]
    have hEA' : |EA| ≤ nemesMoment 5 / (π * ξ ^ (2 * 5 + 1)) := by
      rw [abs_le]; norm_num at hA ⊢; constructor <;> linarith [hA.1, hA.2]
    have hEB' : |EB| ≤ |K| * ((2 / 3) ^ 11 / ξ ^ 11) :=
      hB.trans (by gcongr; exact le_abs_self K)
    calc |EA - EB| ≤ |EA| + |EB| := abs_sub _ _
      _ ≤ nemesMoment 5 / (π * ξ ^ (2 * 5 + 1)) + |K| * ((2 / 3) ^ 11 / ξ ^ 11) :=
          add_le_add hEA' hEB'
      _ = (|K| * (2 / 3) ^ 11 + nemesMoment 5 / π) / ξ ^ (2 * 5 + 1) := by field_simp; ring
  have hz := odd_coeffs_eq_zero 5 e _ (2 / 3) (by norm_num) hb
  intro k hk
  have := hz k hk
  simp only [hedef, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    false_or] at this
  rcases this with h | h
  · norm_num at h
  · linarith

/-- **The fifth coefficient of 9.8.22**: `c₅ = 1683480621875/2415919104`. -/
theorem airyThetaCoeff_four : airyThetaCoeff 4 = 1683480621875 / 2415919104 :=
  airyThetaCoeff_eq5 4 (by norm_num)

/-! ### `ϕ` to five terms -/

/-- `W = πN²/|x|^{1/2}` to `O(u⁶)` (9.8.21, `n = 6`). -/
theorem airyW_phi_approx6 {x : ℝ} (hx : x ≤ -1) :
    |π * airyN x ^ 2 / Real.sqrt (-x) - (1 + 7 / 32 * (1 / (-x) ^ 3) +
      -1365 / 2048 * (1 / (-x) ^ 3) ^ 2 + 475475 / 65536 * (1 / (-x) ^ 3) ^ 3 +
      -1414538125 / 8388608 * (1 / (-x) ^ 3) ^ 4 +
      1815418229625 / 268435456 * (1 / (-x) ^ 3) ^ 5)| ≤
      airyMCoeff 6 * (37 / 35) * (1 / (-x) ^ 3) ^ 6 := by
  have hx0 : x < 0 := by linarith
  have hx' : x ≠ 0 := hx0.ne
  have h := dlmf_9_8_21 hx0 (n := 6) (by norm_num)
  obtain ⟨c0, c1, c2, c3, c4⟩ := airyMCoeff_vals
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, c0, c1, c2, c3, c4,
    airyMCoeff_five] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hp := Real.pi_pos
  set P := 1 + 7 / 32 * (1 / (-x) ^ 3) + -1365 / 2048 * (1 / (-x) ^ 3) ^ 2 +
    475475 / 65536 * (1 / (-x) ^ 3) ^ 3 + -1414538125 / 8388608 * (1 / (-x) ^ 3) ^ 4 +
    1815418229625 / 268435456 * (1 / (-x) ^ 3) ^ 5 with hP
  have hS : 1 * ((1 + 6 * ((0 : ℕ) : ℝ)) / (1 - 6 * ((0 : ℕ) : ℝ))) / x ^ (3 * 0) +
      5 / 32 * ((1 + 6 * ((1 : ℕ) : ℝ)) / (1 - 6 * ((1 : ℕ) : ℝ))) / x ^ (3 * 1) +
      1155 / 2048 * ((1 + 6 * ((2 : ℕ) : ℝ)) / (1 - 6 * ((2 : ℕ) : ℝ))) / x ^ (3 * 2) +
      425425 / 65536 * ((1 + 6 * ((3 : ℕ) : ℝ)) / (1 - 6 * ((3 : ℕ) : ℝ))) / x ^ (3 * 3) +
      1301375075 / 8388608 * ((1 + 6 * ((4 : ℕ) : ℝ)) / (1 - 6 * ((4 : ℕ) : ℝ))) / x ^ (3 * 4) +
      1698294472875 / 268435456 * ((1 + 6 * ((5 : ℕ) : ℝ)) / (1 - 6 * ((5 : ℕ) : ℝ))) /
        x ^ (3 * 5) = P := by
    simp only [hP]
    push_cast
    field_simp
    ring
  rw [hS] at h
  have e : π * airyN x ^ 2 / Real.sqrt (-x) - P =
      -(π / Real.sqrt (-x)) * ((-1) ^ (6 + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π * P)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg h.1]
  calc π / Real.sqrt (-x) * ((-1) ^ (6 + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π * P))
      ≤ π / Real.sqrt (-x) * (Real.sqrt (-x) / π * (airyMCoeff 6 *
          ((6 * ((6 : ℕ) : ℝ) + 1) / (6 * ((6 : ℕ) : ℝ) - 1)) / (-x) ^ (3 * 6))) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = airyMCoeff 6 * (37 / 35) * (1 / (-x) ^ 3) ^ 6 := by
        push_cast
        field_simp
        ring

theorem airyPhi_expansion5 : ∃ L, Tendsto (fun x => airyPhi x - 2 / 3 * (-x) ^ (3 / 2 : ℝ))
    atBot (𝓝 L) ∧ ∃ K, ∀ x ≤ -1,
      |airyPhi x - (L + (2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * (-7 / 32) * (-x) ^ (-3 / 2 : ℝ) -
        2 / 9 * (1463 / 2048) * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * (-495271 / 65536) *
        (-x) ^ (-15 / 2 : ℝ) - 2 / 21 * (1445713003 / 8388608) * (-x) ^ (-21 / 2 : ℝ) -
        2 / 27 * (-1838183317201 / 268435456) * (-x) ^ (-27 / 2 : ℝ)))| ≤
        K * (-x) ^ (-33 / 2 : ℝ) :=
  airy_phase_expansion5 (α1 := 7 / 32) (α2 := -1365 / 2048) (α3 := 475475 / 65536)
    (α4 := -1414538125 / 8388608) (α5 := 1815418229625 / 268435456)
    (C := airyMCoeff 6 * (37 / 35)) (ω := 1)
    (W := fun x => π * airyN x ^ 2 / Real.sqrt (-x))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by
      refine (hasDerivAt_airyPhi x).congr_deriv ?_
      have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
      have hs2 : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
      have := (airyN_pos x).ne'
      have := Real.pi_pos.ne'
      field_simp
      linarith)
    (fun x hx => airyW_phi_approx6 hx)
    (fun x hx => (airyW_phi_bounds (by linarith : x < 0)).1)

/-- **9.8.23 to five terms** with `c̃₅ = −1838183317201/2415919104`. -/
theorem airyPhi_five :
    ∃ K, ∀ x ≤ -1, |airyPhi x - (-(π / 4) + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + -(7 / 32) / x ^ 3 + -(1463 / 6144) / x ^ 6 + -(495271 / 327680) / x ^ 9 +
          -(206530429 / 8388608) / x ^ 12 + -(1838183317201 / 2415919104) / x ^ 15))| ≤
        K * (-x) ^ (-33 / 2 : ℝ) := by
  obtain ⟨L, hL, K, hK⟩ := airyPhi_expansion5
  have hLe : L = -(π / 4) := tendsto_nhds_unique hL tendsto_airyPhiD
  subst hLe
  refine ⟨K, fun x hx => ?_⟩
  rw [phase_poly_eq5 (by linarith : x < 0)]
  convert hK x hx using 3
  ring

/-- The five coefficients of `ϕ`. -/
noncomputable def airyPhiCoeff5 : ℕ → ℝ
  | 0 => -(7 / 32)
  | 1 => -(1463 / 6144)
  | 2 => -(495271 / 327680)
  | 3 => -(206530429 / 8388608)
  | 4 => -(1838183317201 / 2415919104)
  | _ => 0

theorem airyPhiCoeff_eq5 : ∀ k < 5, airyPhiCoeff k = airyPhiCoeff5 k := by
  obtain ⟨K, hK⟩ := airyPhi_five
  set e : ℕ → ℝ := fun k =>
    (-1) ^ (k + 1) * (4 / 9) ^ (k + 1) * (airyPhiCoeff5 k - airyPhiCoeff k) with hedef
  have hb : ∀ ξ, 2 / 3 ≤ ξ → |∑ j ∈ Finset.range 5, e j / ξ ^ (2 * j + 1)| ≤
      (|K| * (2 / 3) ^ 11 + nemesMomentD 5 / π) / ξ ^ (2 * 5 + 1) := by
    intro ξ hξ
    have hξp : 0 < ξ := by linarith
    have hp := Real.pi_pos
    have hB := hK (nemesX ξ) (nemesX_le_neg_one hξ)
    rw [nemesX_rpow hξp.le, neg_nemesX_rpow_33 hξp] at hB
    have hA := nemes_phi_bound hξp 5
    have hx3 : nemesX ξ ^ 3 = -(9 / 4 * ξ ^ 2) := by rw [← neg_nemesX_cube hξp.le]; ring
    have hθ : airyPhi (nemesX ξ) = airyPhiD (nemesX ξ) + ξ := by
      rw [airyPhiD, nemesX_rpow hξp.le]; ring
    set EA := airyPhiD (nemesX ξ) + π / 4 -
      ∑ k ∈ Finset.range 5, (-1) ^ k * nemesMomentD k / (π * ξ ^ (2 * k + 1)) with hEA
    set EB := airyPhi (nemesX ξ) - (-(π / 4) + ξ * (1 + -(7 / 32) / nemesX ξ ^ 3 +
      -(1463 / 6144) / nemesX ξ ^ 6 + -(495271 / 327680) / nemesX ξ ^ 9 +
      -(206530429 / 8388608) / nemesX ξ ^ 12 + -(1838183317201 / 2415919104) / nemesX ξ ^ 15))
      with hEB
    have hS : ∑ j ∈ Finset.range 5, e j / ξ ^ (2 * j + 1) = EA - EB := by
      rw [hEA, hEB, hθ, hedef]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, airyPhiCoeff5, airyPhiCoeff]
      rw [show nemesX ξ ^ 6 = (nemesX ξ ^ 3) ^ 2 by ring,
        show nemesX ξ ^ 9 = (nemesX ξ ^ 3) ^ 3 by ring,
        show nemesX ξ ^ 12 = (nemesX ξ ^ 3) ^ 4 by ring,
        show nemesX ξ ^ 15 = (nemesX ξ ^ 3) ^ 5 by ring, hx3]
      field_simp
      ring
    rw [hS]
    have hEA' : |EA| ≤ nemesMomentD 5 / (π * ξ ^ (2 * 5 + 1)) := by
      rw [abs_le]; norm_num at hA ⊢; constructor <;> linarith [hA.1, hA.2]
    have hEB' : |EB| ≤ |K| * ((2 / 3) ^ 11 / ξ ^ 11) :=
      hB.trans (by gcongr; exact le_abs_self K)
    calc |EA - EB| ≤ |EA| + |EB| := abs_sub _ _
      _ ≤ nemesMomentD 5 / (π * ξ ^ (2 * 5 + 1)) + |K| * ((2 / 3) ^ 11 / ξ ^ 11) :=
          add_le_add hEA' hEB'
      _ = (|K| * (2 / 3) ^ 11 + nemesMomentD 5 / π) / ξ ^ (2 * 5 + 1) := by field_simp; ring
  have hz := odd_coeffs_eq_zero 5 e _ (2 / 3) (by norm_num) hb
  intro k hk
  have := hz k hk
  simp only [hedef, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and,
    false_or] at this
  rcases this with h | h
  · norm_num at h
  · linarith

/-- **The fifth coefficient of 9.8.23**: `c̃₅ = −1838183317201/2415919104`. -/
theorem airyPhiCoeff_four : airyPhiCoeff 4 = -(1838183317201 / 2415919104) :=
  airyPhiCoeff_eq5 4 (by norm_num)

end Azurite.DLMF
