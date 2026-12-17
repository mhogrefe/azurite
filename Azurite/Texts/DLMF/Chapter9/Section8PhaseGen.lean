/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8AsymN

@[expose] public section

/-!
# DLMF §9.8(iv): a phase expansion lemma

Both phases satisfy `ψ′(x) = −|x|^{1/2}/W(x)` with `W = π|x|^{1/2}M²` (for `θ`) or
`W = πN²/|x|^{1/2}` (for `ϕ`), and `W = P(u) + O(u⁵)`, `u = |x|^{−3}`, by 9.8.20, 9.8.21.
If `B = 1 + b₁u + ⋯ + b₄u⁴` inverts `P` to order `u⁴`, then

  `ψ(x) = L + ⅔|x|^{3/2} − ⅔b₁|x|^{−3/2} − (2/9)b₂|x|^{−9/2} − (2/15)b₃|x|^{−15/2}
          − (2/21)b₄|x|^{−21/2} + O(|x|^{−27/2})`

for some constant `L` (`airy_phase_expansion`): the difference `Φ` of the two sides has
`|Φ′| ≤ K₀|x|^{−29/2}`, so `Φ ± (2K₀/27)|x|^{−27/2}` are monotone on `x ≤ −1` and `Φ`
converges.
-/

open Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

theorem hasDerivAt_neg_rpow {x : ℝ} (hx : x < 0) (p : ℝ) :
    HasDerivAt (fun x : ℝ => (-x) ^ p) (-(p * (-x) ^ (p - 1))) x := by
  have h := (Real.hasDerivAt_rpow_const (x := -x) (p := p) (Or.inl (by linarith))).comp x
    (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  ring

/-- `|x|^{m/2} = √|x|^m`. -/
theorem neg_rpow_half_eq {x : ℝ} (hx : x < 0) (m : ℤ) :
    (-x) ^ ((m : ℝ) / 2) = Real.sqrt (-x) ^ m := by
  rw [Real.rpow_div_two_eq_sqrt _ (by linarith), Real.rpow_intCast]

theorem tendsto_neg_rpow_atBot {p : ℝ} (hp : p < 0) :
    Tendsto (fun x : ℝ => (-x) ^ p) atBot (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -p)).comp tendsto_neg_atBot_atTop
  refine h.congr fun x => ?_
  simp only [Function.comp, neg_neg]

theorem abs_poly3_le {a b c d u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |a + b * u + c * u ^ 2 + d * u ^ 3| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |b * u| ≤ |b| := by
    rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_right (abs_nonneg _) hu1
  have h2 : |c * u ^ 2| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
  have h3 : |d * u ^ 3| ≤ |d| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
  have e1 := abs_add_le (a + b * u + c * u ^ 2) (d * u ^ 3)
  have e2 := abs_add_le (a + b * u) (c * u ^ 2)
  have e3 := abs_add_le a (b * u)
  linarith

theorem abs_poly4_le {b1 b2 b3 b4 u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4| ≤ 1 + |b1| + |b2| + |b3| + |b4| := by
  have h := abs_poly3_le (a := 1 + b1 * u) (b := b2 * u) (c := b3 * u) (d := b4 * u) hu0 hu1
  have h0 : |1 + b1 * u| ≤ 1 + |b1| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hu0]
    linarith [mul_le_of_le_one_right (abs_nonneg b1) hu1]
  have hb : ∀ b : ℝ, |b * u| ≤ |b| := fun b => by
    rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_of_le_one_right (abs_nonneg _) hu1
  have e : 1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 =
      (1 + b1 * u) + b2 * u * u + b3 * u * u ^ 2 + b4 * u * u ^ 3 := by ring
  rw [e]
  linarith [hb b2, hb b3, hb b4]

/-- The pointwise bound behind the expansion lemma: `|−s/W + sB(u)| ≤ K₀ s u⁵`. -/
theorem phase_deriv_bound {α1 α2 α3 α4 b1 b2 b3 b4 C ω s Wv u : ℝ}
    (hb1 : b1 = -α1) (hb2 : b2 = -α2 - α1 * b1) (hb3 : b3 = -α3 - α2 * b1 - α1 * b2)
    (hb4 : b4 = -α4 - α3 * b1 - α2 * b2 - α1 * b3) (hω : 0 < ω) (hs : 0 < s) (hu0 : 0 < u)
    (hu1 : u ≤ 1)
    (hW : |Wv - (1 + α1 * u + α2 * u ^ 2 + α3 * u ^ 3 + α4 * u ^ 4)| ≤ C * u ^ 5)
    (hWω : ω ≤ Wv) :
    |-s / Wv + s * (1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4)| ≤
      (C * (1 + |b1| + |b2| + |b3| + |b4|) + (|α1 * b4 + α2 * b3 + α3 * b2 + α4 * b1| +
        |α2 * b4 + α3 * b3 + α4 * b2| + |α3 * b4 + α4 * b3| + |α4 * b4|)) / ω * (s * u ^ 5) := by
  set P := 1 + α1 * u + α2 * u ^ 2 + α3 * u ^ 3 + α4 * u ^ 4 with hP
  set B := 1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 with hB
  set Bm := 1 + |b1| + |b2| + |b3| + |b4|
  set Q := (α1 * b4 + α2 * b3 + α3 * b2 + α4 * b1) + (α2 * b4 + α3 * b3 + α4 * b2) * u +
    (α3 * b4 + α4 * b3) * u ^ 2 + α4 * b4 * u ^ 3 with hQ
  set Qm := |α1 * b4 + α2 * b3 + α3 * b2 + α4 * b1| + |α2 * b4 + α3 * b3 + α4 * b2| +
    |α3 * b4 + α4 * b3| + |α4 * b4|
  have hWp : 0 < Wv := lt_of_lt_of_le hω hWω
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans hW
    exact nonneg_of_mul_nonneg_left this (pow_pos hu0 5)
  have hPB : P * B - 1 = u ^ 5 * Q := by
    simp only [hP, hB, hQ]
    linear_combination u * hb1 + u ^ 2 * hb2 + u ^ 3 * hb3 + u ^ 4 * hb4
  have hBb : |B| ≤ Bm := abs_poly4_le hu0.le hu1
  have hQb : |Q| ≤ Qm := abs_poly3_le hu0.le hu1
  have hWB : |Wv * B - 1| ≤ (C * Bm + Qm) * u ^ 5 := by
    have e : Wv * B - 1 = (Wv - P) * B + u ^ 5 * Q := by rw [← hPB]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0.le _)]
    have h1 := mul_le_mul hW hBb (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hQb (pow_nonneg hu0.le 5)
    linarith
  have e : -s / Wv + s * B = s * (Wv * B - 1) / Wv := by field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hWp, div_le_iff₀ hWp]
  have hK : 0 ≤ (C * Bm + Qm) * u ^ 5 := (abs_nonneg _).trans hWB
  calc s * |Wv * B - 1| ≤ s * ((C * Bm + Qm) * u ^ 5) := mul_le_mul_of_nonneg_left hWB hs.le
    _ = (C * Bm + Qm) * u ^ 5 / ω * ω * s := by field_simp
    _ ≤ (C * Bm + Qm) * u ^ 5 / ω * Wv * s := by gcongr
    _ = (C * Bm + Qm) / ω * (s * u ^ 5) * Wv := by ring

/-- The expansion lemma. -/
theorem airy_phase_expansion {ψ W : ℝ → ℝ} {α1 α2 α3 α4 b1 b2 b3 b4 C ω : ℝ}
    (hb1 : b1 = -α1) (hb2 : b2 = -α2 - α1 * b1) (hb3 : b3 = -α3 - α2 * b1 - α1 * b2)
    (hb4 : b4 = -α4 - α3 * b1 - α2 * b2 - α1 * b3) (hω : 0 < ω)
    (hψ : ∀ x < 0, HasDerivAt ψ (-Real.sqrt (-x) / W x) x)
    (hW : ∀ x ≤ -1, |W x - (1 + α1 * (1 / (-x) ^ 3) + α2 * (1 / (-x) ^ 3) ^ 2 +
      α3 * (1 / (-x) ^ 3) ^ 3 + α4 * (1 / (-x) ^ 3) ^ 4)| ≤ C * (1 / (-x) ^ 3) ^ 5)
    (hWω : ∀ x ≤ -1, ω ≤ W x) :
    ∃ L, Tendsto (fun x => ψ x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)) atBot (𝓝 L) ∧ ∃ K, ∀ x ≤ -1,
      |ψ x - (L + (2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * b1 * (-x) ^ (-3 / 2 : ℝ) -
        2 / 9 * b2 * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * b3 * (-x) ^ (-15 / 2 : ℝ) -
        2 / 21 * b4 * (-x) ^ (-21 / 2 : ℝ)))| ≤ K * (-x) ^ (-27 / 2 : ℝ) := by
  -- the correction `Z` and its derivative
  set Z : ℝ → ℝ := fun x => 2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * b1 * (-x) ^ (-3 / 2 : ℝ) -
    2 / 9 * b2 * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * b3 * (-x) ^ (-15 / 2 : ℝ) -
    2 / 21 * b4 * (-x) ^ (-21 / 2 : ℝ) with hZ
  set Bf : ℝ → ℝ := fun u => 1 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 with hBf
  have hZd : ∀ x < 0, HasDerivAt Z (-(Real.sqrt (-x) * Bf (1 / (-x) ^ 3))) x := fun x hx => by
    have h := (((((hasDerivAt_neg_rpow hx (3 / 2)).const_mul (2 / 3)).sub
      ((hasDerivAt_neg_rpow hx (-3 / 2)).const_mul (2 / 3 * b1))).sub
      ((hasDerivAt_neg_rpow hx (-9 / 2)).const_mul (2 / 9 * b2))).sub
      ((hasDerivAt_neg_rpow hx (-15 / 2)).const_mul (2 / 15 * b3))).sub
      ((hasDerivAt_neg_rpow hx (-21 / 2)).const_mul (2 / 21 * b4))
    refine h.congr_deriv ?_
    have hs := Real.sqrt_pos.2 (by linarith : 0 < -x)
    have hy : -x = Real.sqrt (-x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    simp only [hBf]
    generalize hsd : Real.sqrt (-x) = s at hs hy
    rw [show (3 / 2 : ℝ) - 1 = ((1 : ℤ) : ℝ) / 2 by norm_num,
      show (-3 / 2 : ℝ) - 1 = ((-5 : ℤ) : ℝ) / 2 by norm_num,
      show (-9 / 2 : ℝ) - 1 = ((-11 : ℤ) : ℝ) / 2 by norm_num,
      show (-15 / 2 : ℝ) - 1 = ((-17 : ℤ) : ℝ) / 2 by norm_num,
      show (-21 / 2 : ℝ) - 1 = ((-23 : ℤ) : ℝ) / 2 by norm_num]
    simp only [neg_rpow_half_eq hx, hsd]
    rw [hy]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  set Φ : ℝ → ℝ := fun x => ψ x - Z x with hΦ
  have hΦd : ∀ x < 0, HasDerivAt Φ (-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)) x :=
    fun x hx => ((hψ x hx).sub (hZd x hx)).congr_deriv (by ring)
  set K0 := (C * (1 + |b1| + |b2| + |b3| + |b4|) + (|α1 * b4 + α2 * b3 + α3 * b2 + α4 * b1| +
    |α2 * b4 + α3 * b3 + α4 * b2| + |α3 * b4 + α4 * b3| + |α4 * b4|)) / ω with hK0
  have hΦb : ∀ x ≤ -1, |-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)| ≤
      K0 * (-x) ^ (-29 / 2 : ℝ) := by
    intro x hx
    have hy : 1 ≤ -x := by linarith
    have hu0 : 0 < 1 / (-x) ^ 3 := by positivity
    have hu1 : 1 / (-x) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hy
    have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
    have h := phase_deriv_bound hb1 hb2 hb3 hb4 hω hs hu0 hu1 (hW x hx) (hWω x hx)
    have hpow : Real.sqrt (-x) * (1 / (-x) ^ 3) ^ 5 = (-x) ^ (-29 / 2 : ℝ) := by
      rw [show (-29 / 2 : ℝ) = ((-29 : ℤ) : ℝ) / 2 by norm_num, neg_rpow_half_eq (by linarith)]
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
  set G : ℝ → ℝ := fun x => 2 * K0 / 27 * (-x) ^ (-27 / 2 : ℝ) with hG
  have hGd : ∀ x < 0, HasDerivAt G (K0 * (-x) ^ (-29 / 2 : ℝ)) x := fun x hx => by
    have := (hasDerivAt_neg_rpow hx (-27 / 2)).const_mul (2 * K0 / 27)
    refine this.congr_deriv ?_
    rw [show (-27 / 2 : ℝ) - 1 = -29 / 2 by norm_num]; ring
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
          K0 * (-x) ^ (-29 / 2 : ℝ)) x := fun x hx => (hΦd x hx).add (hGd x hx)
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) (hcont hd) (hdiff hd) fun x hx => ?_
    rw [interior_Iic] at hx
    have hx' : x < -1 := hx
    rw [(hd x (by linarith)).deriv]
    have := (abs_le.1 (hΦb x hx'.le)).1
    linarith
  have hanti : AntitoneOn (fun x => Φ x - G x) (Iic (-1)) := by
    have hd : ∀ x < 0, HasDerivAt (fun x => Φ x - G x)
        ((-Real.sqrt (-x) / W x + Real.sqrt (-x) * Bf (1 / (-x) ^ 3)) -
          K0 * (-x) ^ (-29 / 2 : ℝ)) x := fun x hx => (hΦd x hx).sub (hGd x hx)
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
    simpa using (tendsto_neg_rpow_atBot (p := -27 / 2) (by norm_num)).const_mul (2 * K0 / 27)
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
    have := (((t1.add t2).add t3).add t4).neg
    simp only [mul_zero, add_zero, neg_zero] at this
    refine this.congr fun x => ?_
    simp only [hZ]
    ring
  refine ⟨L, ?_, 2 * K0 / 27, fun x hx => ?_⟩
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
