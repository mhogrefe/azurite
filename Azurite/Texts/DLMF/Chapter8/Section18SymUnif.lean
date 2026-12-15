/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18SymExp

@[expose] public section

/-!
# DLMF 8.18.9 uniformly in `x₀ ∈ (0, 1)`

In the scaled variable `z = (x − x₀)/S`, `S = x₀(1 − x₀)`, and with `y = ηs/(x − x₀)` (`s = √S`):
`y² = αℓ(αz) + pℓ(−pz)` (`p = x₀`, `α = 1 − p`, `ℓ(u) = 2(u − ln(1 + u))/u²`), a convex
combination, and the coefficient bounds read `|1 − y| ≤ M|z|y`, `|T̃y³ − 1| ≤ M|z|³y³` with
`T̃ = 1 + tz − (13S − 1)z²/12`. Both hold with an absolute constant: near `z = 0` by the
polynomial identity `symH_eq` (all quantities are bounded independently of `p`), elsewhere from
`y² ≥ 1/(1 + |z|)`.

* **`symC0_bound_unif`**: `|c₀| ≤ M/s` and `|c₀′ − β(1 − ηc₀)| ≤ (M/s³)|η|` for all
  `x₀, x ∈ (0, 1)`.
* **`dlmf_8_18_9_uniform`**: 8.18.9 (`k = 0`) with remainder `≤ C E m^{−3/2}`, `m = ab/(a + b)`,
  for all `a, b` with `m ≥ A₀` and all `x ∈ (0, 1)`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Logarithm bounds -/

/-- `ln(1 + u) ≤ u − u²/2` for `−1 < u ≤ 0`. -/
theorem log_one_add_le_of_nonpos {u : ℝ} (hu1 : -1 < u) (hu0 : u ≤ 0) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 := by
  set f : ℝ → ℝ := fun w => w - w ^ 2 / 2 - Real.log (1 + w)
  have hd : ∀ w ∈ Ioc (-1 : ℝ) 0, HasDerivAt f (-(w ^ 2) / (1 + w)) w := by
    intro w hw
    have h1 : (1 + w) ≠ 0 := by linarith [hw.1]
    have h := ((hasDerivAt_id w).sub (((hasDerivAt_id w).pow 2).div_const 2)).sub
      (((hasDerivAt_id w).const_add 1).log h1)
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    field_simp
    ring
  have hanti : AntitoneOn f (Ioc (-1 : ℝ) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun w hw => (hd w hw).continuousAt.continuousWithinAt) ?_ ?_
    · intro w hw; rw [interior_Ioc] at hw
      exact (hd w ⟨hw.1, hw.2.le⟩).differentiableAt.differentiableWithinAt
    · intro w hw; rw [interior_Ioc] at hw
      rw [(hd w ⟨hw.1, hw.2.le⟩).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg w]) (by linarith [hw.1])
  have := hanti ⟨hu1, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
  simp only [f] at this
  norm_num at this
  linarith

/-- `ln(1 + u) ≤ u − u²/(2(1 + u))` for `u ≥ 0`. -/
theorem log_one_add_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have hL : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have h := Real.self_le_sinh_iff.2 hL
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log h1] at h
  have e : u - u ^ 2 / (2 * (1 + u)) = ((1 + u) - (1 + u)⁻¹) / 2 := by field_simp; ring
  rw [e]; exact h

theorem inv_add_le_aux {P Q w : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hPQ : P + Q = 1) (hw : 0 ≤ w) :
    1 / (P * Q + w) ≤ 1 / (P + w) + 1 / Q := by
  have h1 : 0 < P * Q + w := by positivity
  have h2 : 0 < P + w := by positivity
  rw [div_add_div _ _ h2.ne' hQ.ne', div_le_div_iff₀ h1 (by positivity)]
  have hQ1 : Q ≤ 1 := by linarith
  nlinarith [mul_nonneg hw (by linarith : (0 : ℝ) ≤ 1 - Q), mul_nonneg hw hw,
    mul_nonneg hw h1.le, mul_pos hP hQ]

/-- `−ψ ≥ v²/(2(S + |v|))`, i.e. `y² ≥ 1/(1 + |z|)`. -/
theorem symPsi_le_scaled {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    symPsi p x ≤ -((x - p) ^ 2 / (2 * (p * (1 - p) + |x - p|))) := by
  have hp0 := hp.1
  have hq0 : 0 < 1 - p := by linarith [hp.2]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  obtain ⟨v, hv⟩ : ∃ v, v = x - p := ⟨_, rfl⟩
  have e1 : x / p = 1 + v / p := by rw [hv]; field_simp; ring
  have e2 : (1 - x) / (1 - p) = 1 + -v / (1 - p) := by rw [hv]; field_simp; ring
  rw [symPsi, e1, e2, ← hv]
  rcases le_total 0 v with h | h
  · have a1 := log_one_add_le_of_nonneg (u := v / p) (div_nonneg h hp0.le)
    have a2 := log_one_add_le_of_nonpos (u := -v / (1 - p))
      (by rw [lt_div_iff₀ hq0]; rw [hv]; linarith)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le)
    have key := inv_add_le_aux hp0 hq0 (by ring) h
    have hb : p * Real.log (1 + v / p) + (1 - p) * Real.log (1 + -v / (1 - p)) ≤
        -(v ^ 2 / 2 * (1 / (p + v) + 1 / (1 - p))) := by
      have b1 := mul_le_mul_of_nonneg_left a1 hp0.le
      have b2 := mul_le_mul_of_nonneg_left a2 hq0.le
      have hpv : p + v ≠ 0 := by positivity
      have e : p * (v / p - (v / p) ^ 2 / (2 * (1 + v / p))) +
          (1 - p) * (-v / (1 - p) - (-v / (1 - p)) ^ 2 / 2) =
          -(v ^ 2 / 2 * (1 / (p + v) + 1 / (1 - p))) := by
        field_simp
        ring
      linarith
    rw [abs_of_nonneg h]
    have hv2 : 0 ≤ v ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left key hv2
    have e3 : v ^ 2 / (2 * (p * (1 - p) + v)) = v ^ 2 / 2 * (1 / (p * (1 - p) + v)) := by
      rw [mul_one_div, div_div]
    rw [e3]; linarith
  · have hw : 0 ≤ -v := by linarith
    have a1 := log_one_add_le_of_nonpos (u := v / p)
      (by rw [lt_div_iff₀ hp0]; rw [hv]; linarith [hx.1])
      (div_nonpos_of_nonpos_of_nonneg h hp0.le)
    have a2 := log_one_add_le_of_nonneg (u := -v / (1 - p)) (div_nonneg hw hq0.le)
    have key := inv_add_le_aux hq0 hp0 (by ring) hw
    have hb : p * Real.log (1 + v / p) + (1 - p) * Real.log (1 + -v / (1 - p)) ≤
        -(v ^ 2 / 2 * (1 / (1 - p + -v) + 1 / p)) := by
      have b1 := mul_le_mul_of_nonneg_left a1 hp0.le
      have b2 := mul_le_mul_of_nonneg_left a2 hq0.le
      have hpv : 1 - p + -v ≠ 0 := by positivity
      have hpv' : 1 - p - v ≠ 0 := by rw [sub_eq_add_neg]; exact hpv
      have e : p * (v / p - (v / p) ^ 2 / 2) +
          (1 - p) * (-v / (1 - p) - (-v / (1 - p)) ^ 2 / (2 * (1 + -v / (1 - p)))) =
          -(v ^ 2 / 2 * (1 / (1 - p + -v) + 1 / p)) := by
        field_simp
        ring
      linarith
    rw [abs_of_nonpos h]
    have hv2 : 0 ≤ v ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left key hv2
    have e3 : v ^ 2 / (2 * (p * (1 - p) + -v)) = v ^ 2 / 2 * (1 / ((1 - p) * p + -v)) := by
      rw [mul_one_div, div_div, mul_comm p]
    rw [e3]; linarith

/-! ### The scaled estimates -/

set_option maxHeartbeats 1000000 in
/-- Near `z = 0`. -/
theorem symScaled_core {t S z w w0 y MA : ℝ} (hS0 : 0 < S) (hS4 : S ≤ 1 / 4) (ht1 : |t| ≤ 1)
    (ht2 : t ^ 2 = 1 - 4 * S) (hz : |z| ≤ 1 / 8) (hMA : |symA3 t S z| ≤ MA)
    (hw0 : w0 = -(2 / 3) * t * z + (1 - 3 * S) * z ^ 2 / 2) (hε : |w - w0| ≤ 4 * |z| ^ 3)
    (hy0 : 0 < y) (hy2 : y ^ 2 = 1 + w) :
    |1 - y| ≤ 2 * |z| * y ∧
      |(1 + t * z - (13 * S - 1) * z ^ 2 / 12) * y ^ 3 - 1| ≤ 8 * (MA + 108) * |z| ^ 3 * y ^ 3 := by
  have hza : 0 ≤ |z| := abs_nonneg z
  have hz2 : |z| ^ 2 ≤ |z| / 8 := by nlinarith
  have hz3 : |z| ^ 3 ≤ |z| / 64 := by nlinarith
  have htz : |t * z| ≤ |z| := by
    rw [abs_mul]; exact mul_le_of_le_one_left hza ht1
  have hw0a : |w0| ≤ 3 / 4 * |z| := by
    rw [hw0]
    have h1 : |-(2 / 3) * t * z| ≤ 2 / 3 * |z| := by
      rw [show -(2 / 3) * t * z = -(2 / 3 * (t * z)) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    have h2 : |(1 - 3 * S) * z ^ 2 / 2| ≤ 1 / 16 * |z| := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : |1 - 3 * S| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h5 : |1 - 3 * S| * |z| ^ 2 ≤ 1 * (|z| / 8) :=
        mul_le_mul h3 hz2 (by positivity) zero_le_one
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hwa : |w| ≤ |z| := by
    have h := abs_sub_abs_le_abs_sub w w0
    linarith
  have hw8 : |w| ≤ 1 / 8 := hwa.trans hz
  have hw08 : |w0| ≤ 1 / 8 := by linarith
  have hwb := abs_le.1 hw8
  have hyhalf : 1 / 2 ≤ y := by nlinarith
  have hy32 : y ≤ 3 / 2 := by nlinarith
  constructor
  · have e : (1 - y) * (1 + y) = -w := by
      rw [show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, hy2]; ring
    have h1 : |1 - y| * (1 + y) = |w| := by
      rw [← abs_of_pos (show (0 : ℝ) < 1 + y by linarith), ← abs_mul, e, abs_neg]
    have h2 : |1 - y| ≤ |w| := by
      calc |1 - y| = |1 - y| * 1 := (mul_one _).symm
        _ ≤ |1 - y| * (1 + y) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |w| := h1
    calc |1 - y| ≤ |z| := h2.trans hwa
      _ = 2 * |z| * (1 / 2) := by ring
      _ ≤ 2 * |z| * y := mul_le_mul_of_nonneg_left hyhalf (by positivity)
  · obtain ⟨T, hT⟩ : ∃ T, T = 1 + t * z - (13 * S - 1) * z ^ 2 / 12 := ⟨_, rfl⟩
    rw [← hT]
    have hq : |t * z - (13 * S - 1) * z ^ 2 / 12| ≤ 1 / 2 := by
      have h2 : |(13 * S - 1) * z ^ 2 / 12| ≤ 1 / 8 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        have h3 : |13 * S - 1| ≤ 12 := by rw [abs_le]; constructor <;> linarith
        have h4 : |z| ^ 2 ≤ 1 / 8 := by nlinarith
        have h5 : |13 * S - 1| * |z| ^ 2 ≤ 12 * (1 / 8) :=
          mul_le_mul h3 h4 (by positivity) (by norm_num)
        linarith
      exact (abs_sub _ _).trans (by linarith)
    have hTb := abs_le.1 hq
    have hT0 : 0 ≤ T := by rw [hT]; linarith
    have hT2 : T ≤ 2 := by rw [hT]; linarith
    have hprod : (T * y ^ 3 - 1) * (T * y ^ 3 + 1) = T ^ 2 * (1 + w) ^ 3 - 1 := by
      rw [← hy2]; ring
    have hpoly : T ^ 2 * (1 + w0) ^ 3 - 1 = z ^ 3 * symA3 t S z := by
      have h := symH_eq t S z
      rw [ht2] at h
      rw [hT, hw0]
      linear_combination h
    have hpolyb : |T ^ 2 * (1 + w0) ^ 3 - 1| ≤ MA * |z| ^ 3 := by
      rw [hpoly, abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right hMA (by positivity)
    have hdiffb : |T ^ 2 * ((1 + w) ^ 3 - (1 + w0) ^ 3)| ≤ 108 * |z| ^ 3 := by
      have hfac : (1 + w) ^ 3 - (1 + w0) ^ 3 =
          (w - w0) * ((1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2) := by ring
      have hb : |(1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2| ≤ 27 / 4 := by
        have a2 := abs_le.1 hw08
        rw [abs_le]; constructor <;> nlinarith
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ T ^ 2)]
      have hT4 : T ^ 2 ≤ 4 := by nlinarith
      have hp1 : |w - w0| * |(1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2| ≤
          4 * |z| ^ 3 * (27 / 4) := mul_le_mul hε hb (abs_nonneg _) (by positivity)
      have hp2 : T ^ 2 * (|w - w0| * |(1 + w) ^ 2 + (1 + w) * (1 + w0) + (1 + w0) ^ 2|) ≤
          4 * (4 * |z| ^ 3 * (27 / 4)) := mul_le_mul hT4 hp1 (by positivity) (by norm_num)
      linarith
    have htot : |T ^ 2 * (1 + w) ^ 3 - 1| ≤ (MA + 108) * |z| ^ 3 := by
      have : T ^ 2 * (1 + w) ^ 3 - 1 =
          (T ^ 2 * (1 + w0) ^ 3 - 1) + T ^ 2 * ((1 + w) ^ 3 - (1 + w0) ^ 3) := by ring
      rw [this, add_mul]
      exact (abs_add_le _ _).trans (add_le_add hpolyb hdiffb)
    have hTy : 0 ≤ T * y ^ 3 := by positivity
    have h1 : |T * y ^ 3 - 1| ≤ (MA + 108) * |z| ^ 3 := by
      calc |T * y ^ 3 - 1| = |T * y ^ 3 - 1| * 1 := (mul_one _).symm
        _ ≤ |T * y ^ 3 - 1| * (T * y ^ 3 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |T ^ 2 * (1 + w) ^ 3 - 1| := by
            rw [← hprod, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < T * y ^ 3 + 1)]
        _ ≤ _ := htot
    have hy3 : 1 / 8 ≤ y ^ 3 := by
      calc (1 : ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
        _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hyhalf 3
    have hK : 0 ≤ (MA + 108) * |z| ^ 3 := (abs_nonneg _).trans h1
    calc |T * y ^ 3 - 1| ≤ (MA + 108) * |z| ^ 3 := h1
      _ = 8 * ((MA + 108) * |z| ^ 3) * (1 / 8) := by ring
      _ ≤ 8 * ((MA + 108) * |z| ^ 3) * y ^ 3 := mul_le_mul_of_nonneg_left hy3 (by positivity)
      _ = _ := by ring

/-- Away from `z = 0`. -/
theorem symScaled_far {z y T : ℝ} (hz : 1 / 8 ≤ |z|) (hy0 : 0 < y)
    (hy : 1 ≤ y ^ 2 * (1 + |z|)) (hT : |T| ≤ 1 + |z| + z ^ 2) :
    |1 - y| ≤ 8 * |z| * y ∧ |T * y ^ 3 - 1| ≤ 1313 * |z| ^ 3 * y ^ 3 := by
  have hza : 0 < |z| := by linarith
  constructor
  · rcases le_total 1 y with h | h
    · rw [abs_of_nonpos (by linarith)]
      have : 1 * y ≤ 8 * |z| * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
      linarith
    · rw [abs_of_nonneg (by linarith)]
      have hyy : y ^ 2 ≤ y := by nlinarith
      have h1 : 1 ≤ y * (1 + |z|) := hy.trans (mul_le_mul_of_nonneg_right hyy (by positivity))
      nlinarith [mul_pos hza hy0]
  · have hzy : 1 / 9 ≤ |z| * y := by
      have h1 : 1 / 72 * (1 + |z|) ≤ |z| ^ 2 := by nlinarith
      have h2 : 1 / 72 ≤ (|z| * y) ^ 2 := by
        have : 1 / 72 * (1 + |z|) ≤ |z| ^ 2 * (y ^ 2 * (1 + |z|)) := by
          calc 1 / 72 * (1 + |z|) ≤ |z| ^ 2 * 1 := by linarith
            _ ≤ |z| ^ 2 * (y ^ 2 * (1 + |z|)) := mul_le_mul_of_nonneg_left hy (by positivity)
        have h3 : 0 < 1 + |z| := by positivity
        have : 1 / 72 ≤ |z| ^ 2 * y ^ 2 := by
          by_contra hc; push Not at hc
          nlinarith [mul_lt_mul_of_pos_right hc h3]
        rw [mul_pow]; exact this
      by_contra hc; push Not at hc
      have : (|z| * y) ^ 2 < (1 / 9) ^ 2 := by
        have h0 : 0 ≤ |z| * y := by positivity
        nlinarith
      norm_num at this; linarith
    have h729 : 1 ≤ 729 * (|z| ^ 3 * y ^ 3) := by
      have : (1 / 9 : ℝ) ^ 3 ≤ (|z| * y) ^ 3 := pow_le_pow_left₀ (by norm_num) hzy 3
      rw [mul_pow] at this; norm_num at this; linarith
    have hz1 : 1 ≤ 512 * |z| ^ 3 := by
      have : (1 / 8 : ℝ) ^ 3 ≤ |z| ^ 3 := pow_le_pow_left₀ (by norm_num) hz 3
      norm_num at this; linarith
    have hsq : 1 / 64 ≤ |z| ^ 2 := by nlinarith
    have hz1' : |z| ≤ 64 * |z| ^ 3 := by
      calc |z| = 64 * |z| * (1 / 64) := by ring
        _ ≤ 64 * |z| * |z| ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
    have hz2' : z ^ 2 ≤ 8 * |z| ^ 3 := by
      rw [← sq_abs]
      calc |z| ^ 2 = 8 * |z| ^ 2 * (1 / 8) := by ring
        _ ≤ 8 * |z| ^ 2 * |z| := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = _ := by ring
    have hTb : |T| ≤ 584 * |z| ^ 3 := by linarith
    have hy3 : 0 < y ^ 3 := by positivity
    calc |T * y ^ 3 - 1| ≤ |T| * y ^ 3 + 1 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos hy3, abs_one]
      _ ≤ 584 * |z| ^ 3 * y ^ 3 + 729 * (|z| ^ 3 * y ^ 3) := by
          have := mul_le_mul_of_nonneg_right hTb hy3.le
          linarith
      _ = _ := by ring

/-- The remainder of `y² − 1` after its quadratic part, near `x₀`. -/
theorem symEps_bound {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hxp : x ≠ p)
    (hz : |x - p| ≤ p * (1 - p) / 8) :
    |p * (1 - p) * (-2 * symPsi p x) / (x - p) ^ 2 - 1 -
        (-(2 / 3) * (1 - 2 * p) * ((x - p) / (p * (1 - p))) +
          (1 - 3 * (p * (1 - p))) * ((x - p) / (p * (1 - p))) ^ 2 / 2)| ≤
      4 * |(x - p) / (p * (1 - p))| ^ 3 := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hS0 : 0 < p * (1 - p) := mul_pos hp0 hp1
  have hv1 : |x - p| ≤ p / 2 := by nlinarith
  have hv2 : |x - p| ≤ (1 - p) / 2 := by nlinarith
  have hexp := symPsi_expand4 hp hv1 hv2
  rw [show p + (x - p) = x by ring] at hexp
  obtain ⟨v, hvv⟩ : ∃ v, v = x - p := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = symPsi p x := ⟨_, rfl⟩
  rw [← hvv, ← hψ] at hexp ⊢
  have hv0 : v ≠ 0 := by rw [hvv]; exact sub_ne_zero.2 hxp
  have hv2pos : 0 < v ^ 2 := by positivity
  have hεeq : p * (1 - p) * (-2 * ψ) / v ^ 2 - 1 -
      (-(2 / 3) * (1 - 2 * p) * (v / (p * (1 - p))) +
        (1 - 3 * (p * (1 - p))) * (v / (p * (1 - p))) ^ 2 / 2) =
      2 * (p * (1 - p)) * (-ψ - v ^ 2 / (2 * (p * (1 - p))) - symKappa p * v ^ 3 -
        symLam p * v ^ 4) / v ^ 2 := by
    rw [symKappa, symLam]
    have := hp0.ne'; have := hp1.ne'
    field_simp
    ring
  have hC : p * (1 - p) * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ≤ 1 / (p * (1 - p)) ^ 3 := by
    have e : p * (1 - p) * (1 / p ^ 4 + 1 / (1 - p) ^ 4) =
        ((1 - p) ^ 4 + p ^ 4) / (p * (1 - p)) ^ 3 := by
      have := hp0.ne'; have := hp1.ne'
      field_simp
    rw [e]
    have h4 : (1 - p) ^ 4 + p ^ 4 ≤ 1 := by
      have a1 : (1 - p) ^ 4 ≤ 1 - p := by
        calc (1 - p) ^ 4 = (1 - p) * (1 - p) ^ 3 := by ring
          _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp1.le (by linarith)) hp1.le
          _ = 1 - p := mul_one _
      have a2 : p ^ 4 ≤ p := by
        calc p ^ 4 = p * p ^ 3 := by ring
          _ ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp.2.le) hp0.le
          _ = p := mul_one _
      linarith
    exact div_le_div_of_nonneg_right h4 (by positivity)
  rw [hεeq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p * (1 - p))),
    abs_of_pos hv2pos, div_le_iff₀ hv2pos, abs_div, abs_of_pos hS0, div_pow]
  have hv5 : 0 ≤ |v| ^ 5 := by positivity
  calc 2 * (p * (1 - p)) * |-ψ - v ^ 2 / (2 * (p * (1 - p))) - symKappa p * v ^ 3 -
        symLam p * v ^ 4|
      ≤ 2 * (p * (1 - p)) * (2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) * |v| ^ 5) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 4 * (p * (1 - p) * (1 / p ^ 4 + 1 / (1 - p) ^ 4)) * |v| ^ 5 := by ring
    _ ≤ 4 * (1 / (p * (1 - p)) ^ 3) * |v| ^ 5 := by gcongr
    _ = 4 * (|v| ^ 3 / (p * (1 - p)) ^ 3) * v ^ 2 := by rw [← sq_abs v]; ring

/-! ### The representation through `y = ηs/(x − x₀)` -/

theorem symRepr {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hxp : x ≠ p) :
    ∃ y : ℝ, 0 < y ∧ y ^ 2 = p * (1 - p) * (-2 * symPsi p x) / (x - p) ^ 2 ∧
      symEta p x = (x - p) * y / Real.sqrt (p * (1 - p)) ∧
      symC0 p x = Real.sqrt (p * (1 - p)) * (1 - y) / ((x - p) * y) ∧
      symD p x = p * (1 - p) * ((1 + (1 - 2 * p) * ((x - p) / (p * (1 - p))) -
        (13 * (p * (1 - p)) - 1) * ((x - p) / (p * (1 - p))) ^ 2 / 12) * y ^ 3 - 1) /
        ((x - p) ^ 2 * y ^ 2) := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  obtain ⟨S, hS⟩ : ∃ S, S = p * (1 - p) := ⟨_, rfl⟩
  obtain ⟨v, hvv⟩ : ∃ v, v = x - p := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - 2 * p := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (p * (1 - p)) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = symPsi p x := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hs0 : 0 < s := by rw [hs, ← hS]; exact Real.sqrt_pos.2 hS0
  have hs2 : s ^ 2 = S := by rw [hs, ← hS]; exact Real.sq_sqrt hS0.le
  have hv0 : v ≠ 0 := by rw [hvv]; exact sub_ne_zero.2 hxp
  have hv2pos : 0 < v ^ 2 := by positivity
  have hψneg : ψ < 0 := by rw [hψ]; exact symPsi_neg hp hx hxp
  have hG : 0 < S * (-2 * ψ) / v ^ 2 := div_pos (mul_pos hS0 (by linarith)) hv2pos
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (S * (-2 * ψ) / v ^ 2) := ⟨_, rfl⟩
  have hy2 : y ^ 2 = S * (-2 * ψ) / v ^ 2 := by rw [hy]; exact Real.sq_sqrt hG.le
  have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hG
  have hψeq : -2 * ψ = (|v| * y / s) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs, hy2, hs2]
    field_simp
  have hη : symEta p x = v * y / s := by
    have hsq : Real.sqrt (-2 * symPsi p x) = |v| * y / s := by
      rw [← hψ, hψeq, Real.sqrt_sq (by positivity)]
    unfold symEta
    rw [hsq]
    split_ifs with h
    · rw [abs_of_neg (by rw [hvv]; linarith)]; ring
    · have hgt : 0 < v := by
        rw [hvv]; rcases lt_or_gt_of_ne hxp with h' | h'
        · exact absurd h' h
        · linarith
      rw [abs_of_pos hgt]
  have hc0 : symC0 p x = s * (1 - y) / (v * y) := by
    rw [symC0, hη, ← hs, ← hvv]
    field_simp
  have hηc0 : 1 - symEta p x * symC0 p x = y := by
    rw [hη, hc0]; field_simp; ring
  have hc0D : symC0D p x = (-S + (S + t * v - v ^ 2) * y ^ 3) / (v ^ 2 * y ^ 2) := by
    rw [symC0D, hη, ← hs, ← hvv, show x * (1 - x) = S + t * v - v ^ 2 by
      rw [hS, ht, hvv]; ring]
    field_simp
    rw [hs2]
  have hβ : symBeta p = 1 / 12 - 1 / (12 * S) := by rw [symBeta, hS]
  refine ⟨y, hy0, ?_, ?_, ?_, ?_⟩
  · rw [← hS, ← hvv, ← hψ]; exact hy2
  · rw [← hs, ← hvv]; exact hη
  · rw [← hs, ← hvv]; exact hc0
  · rw [symD, hηc0, hc0D, hβ, ← hS, ← hvv, ← ht]
    field_simp
    ring

theorem symConv {s S v z y M c0 D η T : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 = S) (hv : v ≠ 0)
    (hz : z = v / S) (hy0 : 0 < y) (hc0 : c0 = s * (1 - y) / (v * y))
    (hD : D = S * (T * y ^ 3 - 1) / (v ^ 2 * y ^ 2)) (hη : η = v * y / s)
    (h1 : |1 - y| ≤ M * |z| * y) (h2 : |T * y ^ 3 - 1| ≤ M * |z| ^ 3 * y ^ 3) :
    |c0| ≤ M / s ∧ |D| ≤ M / s ^ 3 * |η| := by
  subst hs2 hz
  have hva : 0 < |v| := abs_pos.2 hv
  have hs2 : 0 < s ^ 2 := by positivity
  rw [abs_div, abs_of_pos hs2] at h1 h2
  constructor
  · rw [hc0, abs_div, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hy0,
      div_le_div_iff₀ (by positivity) hs0]
    calc s * |1 - y| * s = s ^ 2 * |1 - y| := by ring
      _ ≤ s ^ 2 * (M * (|v| / s ^ 2) * y) := mul_le_mul_of_nonneg_left h1 hs2.le
      _ = M * (|v| * y) := by field_simp
  · have hd : 0 < v ^ 2 * y ^ 2 := by positivity
    rw [hD, hη, abs_div, abs_mul, abs_of_pos hs2, abs_of_pos hd, abs_div, abs_mul,
      abs_of_pos hs0, abs_of_pos hy0, div_le_iff₀ hd]
    calc s ^ 2 * |T * y ^ 3 - 1| ≤ s ^ 2 * (M * (|v| / s ^ 2) ^ 3 * y ^ 3) :=
          mul_le_mul_of_nonneg_left h2 hs2.le
      _ = M / s ^ 3 * (|v| * y / s) * (|v| ^ 2 * y ^ 2) := by field_simp
      _ = _ := by rw [sq_abs]

/-- **Uniform coefficient bounds**: `|c₀| ≤ M/s` and `|c₀′ − β(1 − ηc₀)| ≤ (M/s³)|η|`,
`s = √(x₀(1 − x₀))`, for all `x₀, x ∈ (0, 1)`, `x ≠ x₀`. -/
theorem symC0_bound_unif : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ p →
    |symC0 p x| ≤ M / Real.sqrt (p * (1 - p)) ∧
      |symD p x| ≤ M / Real.sqrt (p * (1 - p)) ^ 3 * |symEta p x| := by
  obtain ⟨MA, hMA0, hMA⟩ := exists_bound_symA3
  refine ⟨8 * (MA + 108) + 1313, by positivity, fun p hp x hx hxp => ?_⟩
  obtain ⟨y, hy0, hy2, hη, hc0, hD⟩ := symRepr hp hx hxp
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hS0 : 0 < p * (1 - p) := mul_pos hp0 hp1
  have hS4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hs0 : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hS0
  have hs2 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hS0.le
  have hv0 : x - p ≠ 0 := sub_ne_zero.2 hxp
  have ht1 : |1 - 2 * p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.2]
  have ht2 : (1 - 2 * p) ^ 2 = 1 - 4 * (p * (1 - p)) := by ring
  have hzdef : |(x - p) / (p * (1 - p))| = |x - p| / (p * (1 - p)) := by
    rw [abs_div, abs_of_pos hS0]
  have hM1 : (8 : ℝ) ≤ 8 * (MA + 108) + 1313 := by linarith
  have hM2 : 8 * (MA + 108) ≤ 8 * (MA + 108) + 1313 := by linarith
  have hM3 : (1313 : ℝ) ≤ 8 * (MA + 108) + 1313 := by linarith
  have key : |1 - y| ≤ (8 * (MA + 108) + 1313) * |(x - p) / (p * (1 - p))| * y ∧
      |(1 + (1 - 2 * p) * ((x - p) / (p * (1 - p))) -
        (13 * (p * (1 - p)) - 1) * ((x - p) / (p * (1 - p))) ^ 2 / 12) * y ^ 3 - 1| ≤
      (8 * (MA + 108) + 1313) * |(x - p) / (p * (1 - p))| ^ 3 * y ^ 3 := by
    have hzy : 0 ≤ |(x - p) / (p * (1 - p))| * y := by positivity
    have hzy3 : 0 ≤ |(x - p) / (p * (1 - p))| ^ 3 * y ^ 3 := by positivity
    by_cases hz : |(x - p) / (p * (1 - p))| ≤ 1 / 8
    · have hzv : |x - p| ≤ p * (1 - p) / 8 := by
        rw [hzdef, div_le_iff₀ hS0] at hz; linarith
      have hε := symEps_bound hp hxp hzv
      rw [← hy2] at hε
      obtain ⟨a1, a2⟩ := symScaled_core hS0 hS4 ht1 ht2 hz
        (hMA _ _ _ ht1 hS0.le (by linarith) (by linarith)) rfl
        (w := y ^ 2 - 1) hε hy0 (by ring)
      refine ⟨a1.trans ?_, a2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hzy
      · have := mul_le_mul_of_nonneg_right hM2 hzy3
        linarith
    · push Not at hz
      have hyl : 1 ≤ y ^ 2 * (1 + |(x - p) / (p * (1 - p))|) := by
        have h := symPsi_le_scaled hp hx
        have hva : 0 ≤ |x - p| := abs_nonneg _
        have hd : 0 < p * (1 - p) + |x - p| := by positivity
        have hv2 : 0 < (x - p) ^ 2 := by positivity
        have h' : (x - p) ^ 2 ≤ -2 * symPsi p x * (p * (1 - p) + |x - p|) := by
          have := mul_le_mul_of_nonneg_right
            (show (x - p) ^ 2 / (2 * (p * (1 - p) + |x - p|)) ≤ -symPsi p x by linarith) hd.le
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
          nlinarith
        rw [hy2, hzdef, show 1 + |x - p| / (p * (1 - p)) = (p * (1 - p) + |x - p|) / (p * (1 - p))
          by field_simp, div_mul_div_comm, le_div_iff₀ (by positivity)]
        nlinarith
      have hT : |1 + (1 - 2 * p) * ((x - p) / (p * (1 - p))) -
          (13 * (p * (1 - p)) - 1) * ((x - p) / (p * (1 - p))) ^ 2 / 12| ≤
          1 + |(x - p) / (p * (1 - p))| + ((x - p) / (p * (1 - p))) ^ 2 := by
        generalize (x - p) / (p * (1 - p)) = z
        have h1 : |(1 - 2 * p) * z| ≤ |z| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
        have h2 : |(13 * (p * (1 - p)) - 1) * z ^ 2 / 12| ≤ z ^ 2 := by
          rw [abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          have h3 : |13 * (p * (1 - p)) - 1| ≤ 12 := by rw [abs_le]; constructor <;> linarith
          have := mul_le_mul_of_nonneg_right h3 (sq_nonneg z)
          linarith
        calc |1 + (1 - 2 * p) * z - (13 * (p * (1 - p)) - 1) * z ^ 2 / 12|
            ≤ |1 + (1 - 2 * p) * z| + |(13 * (p * (1 - p)) - 1) * z ^ 2 / 12| := abs_sub _ _
          _ ≤ |(1 : ℝ)| + |(1 - 2 * p) * z| + z ^ 2 := by
              gcongr; exact abs_add_le _ _
          _ ≤ 1 + |z| + z ^ 2 := by rw [abs_one]; linarith
      obtain ⟨a1, a2⟩ := symScaled_far hz.le hy0 hyl hT
      refine ⟨a1.trans ?_, a2.trans ?_⟩
      · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hM1 hzy
      · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hM3 hzy3
  exact symConv hs0 hs2 hv0 rfl hy0 hc0 hD hη key.1 key.2

/-! ### DLMF 8.18.9, uniformly -/

theorem rpow_neg_three_halves {a : ℝ} (ha : 0 < a) :
    a ^ (-(3 / 2 : ℝ)) = 1 / (a * Real.sqrt a) := by
  rw [Real.rpow_neg ha.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add ha, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem symUnif_arith {τ K u c β' M : ℝ} (hu1 : 1 ≤ u) (hu4 : 4 * M ≤ u) (hc2 : 2 ≤ c)
    (hc3 : c ≤ 3) (hM0 : 0 ≤ M) (hK : K = τ + u / c + β') (hβ' : |β'| ≤ 1 / (12 * c * u))
    (hτ : |τ| ≤ 2 * (M / (c * u ^ 3)) * K) :
    |τ| * (c / u) / 2 + (|τ| * (M / u ^ 2) + M / (c * u ^ 3)) ≤ (4 * M + 2 * M ^ 2) / u ^ 3 := by
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := by linarith
  have hu3 : u ≤ u ^ 3 := by nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu1)]
  have hQ : 2 * (M / (c * u ^ 3)) ≤ 1 / 2 := by
    rw [show 2 * (M / (c * u ^ 3)) = 2 * M / (c * u ^ 3) by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hQ0 : 0 ≤ 2 * (M / (c * u ^ 3)) := by positivity
  have hX : u / c + |β'| ≤ 2 * u / c := by
    have : 1 / (12 * c * u) ≤ u / c := by
      rw [div_le_div_iff₀ (by positivity) hc0]; nlinarith
    have e : 2 * u / c = u / c + u / c := by ring
    rw [e]; linarith
  have hK0 : K ≤ |τ| + (u / c + |β'|) := by
    rw [hK]; linarith [le_abs_self τ, le_abs_self β']
  have h1 : |τ| ≤ 2 * (M / (c * u ^ 3)) * (|τ| + 2 * u / c) :=
    hτ.trans (mul_le_mul_of_nonneg_left (hK0.trans (by linarith)) hQ0)
  have h2 : |τ| ≤ 2 * (2 * (M / (c * u ^ 3))) * (2 * u / c) := by
    generalize 2 * (M / (c * u ^ 3)) = q at h1 hQ hQ0 ⊢
    generalize 2 * u / c = X at h1 ⊢
    have hqτ : q * |τ| ≤ 1 / 2 * |τ| := mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    have : |τ| ≤ q * |τ| + q * X := by rw [← mul_add]; exact h1
    linarith
  have h3 : |τ| ≤ 2 * M / u ^ 2 := by
    refine h2.trans ?_
    have e : 2 * (2 * (M / (c * u ^ 3))) * (2 * u / c) = 8 * M / (c ^ 2 * u ^ 2) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc4 : 4 ≤ c ^ 2 := by nlinarith
    have hMu : 0 ≤ M * u ^ 2 := by positivity
    nlinarith
  have hτ0 := abs_nonneg τ
  have t1 : |τ| * (c / u) / 2 ≤ 3 * M / u ^ 3 := by
    calc |τ| * (c / u) / 2 ≤ 2 * M / u ^ 2 * (3 / u) / 2 := by gcongr
      _ = 3 * M / u ^ 3 := by field_simp
  have t2 : |τ| * (M / u ^ 2) ≤ 2 * M ^ 2 / u ^ 3 := by
    calc |τ| * (M / u ^ 2) ≤ 2 * M / u ^ 2 * (M / u ^ 2) := by gcongr
      _ = 2 * M ^ 2 / u ^ 4 := by field_simp
      _ ≤ 2 * M ^ 2 / u ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hu1 (by norm_num))
  have t3 : M / (c * u ^ 3) ≤ M / u ^ 3 :=
    div_le_div_of_nonneg_left hM0 (by positivity) (by nlinarith [pow_pos hu0 3])
  have e : (4 * M + 2 * M ^ 2) / u ^ 3 = 3 * M / u ^ 3 + (2 * M ^ 2 / u ^ 3 + M / u ^ 3) := by
    ring
  rw [e]
  exact add_le_add t1 (add_le_add t2 t3)

theorem two_le_sqrt_two_pi : 2 ≤ Real.sqrt (2 * π) := by
  rw [Real.le_sqrt' (by norm_num)]; nlinarith [Real.pi_gt_three]

theorem sqrt_two_pi_le_three : Real.sqrt (2 * π) ≤ 3 := by
  rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [Real.pi_lt_d2]⟩

/-- **DLMF 8.18.9** (`k = 0`), uniformly in `x₀ ∈ (0, 1)`: with `m = ab/(a + b)`, for `m ≥ A₀`
and all `x ∈ (0, 1)`,
`|I_x(a, b) − ½erfc(−η√((a + b)/2)) − (2π(a + b))^{−1/2} E c₀(η)| ≤ C E m^{−3/2}`,
`E = (x/x₀)^a((1 − x)/(1 − x₀))^b`. -/
theorem dlmf_8_18_9_uniform :
    ∃ C A₀ : ℝ, 0 < A₀ ∧ ∀ a b : ℝ, 0 < a → 0 < b → A₀ ≤ a * b / (a + b) →
      ∀ x ∈ Ioo (0 : ℝ) 1,
      |regIncBeta a b x - (BZ.erfc (-(symEta (symX0 a b) x * Real.sqrt ((a + b) / 2))) / 2 +
          (x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b /
            Real.sqrt (2 * π * (a + b)) * symC0f (symX0 a b) x)| ≤
        C * ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
          (a * b / (a + b)) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := symC0_bound_unif
  refine ⟨4 * M + 2 * M ^ 2, max 1 (16 * M ^ 2), by positivity, ?_⟩
  intro a b ha hb hm x hx
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  have hm1 : 1 ≤ a * b / (a + b) := le_trans (le_max_left _ _) hm
  have hm16 : 16 * M ^ 2 ≤ a * b / (a + b) := le_trans (le_max_right _ _) hm
  have hEr := symE_eq_rpow ha hb hx
  have hgoal : regIncBeta a b x - (BZ.erfc (-(symEta (symX0 a b) x *
      Real.sqrt ((a + b) / 2))) / 2 + (x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b /
      Real.sqrt (2 * π * (a + b)) * symC0f (symX0 a b) x) = symR a b x := by
    rw [symR, ← hEr]; ring
  rw [hgoal, ← hEr]
  have hS : symX0 a b * (1 - symX0 a b) = a * b / (a + b) ^ 2 := by
    unfold symX0; field_simp; ring
  have hS0 : 0 < symX0 a b * (1 - symX0 a b) := mul_pos hpI.1 (by linarith [hpI.2])
  have hKeq : symK a b = symTau a b +
      Real.sqrt (symX0 a b * (1 - symX0 a b)) * (a + b) / Real.sqrt (2 * π * (a + b)) +
      symBeta (symX0 a b) * Real.sqrt (symX0 a b * (1 - symX0 a b)) /
        Real.sqrt (2 * π * (a + b)) := by
    rw [symTau]; ring
  have hβ : |symBeta (symX0 a b)| ≤ 1 / (12 * (symX0 a b * (1 - symX0 a b))) := by
    have hS4 : symX0 a b * (1 - symX0 a b) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (symX0 a b - 1 / 2)]
    have h1 : (1 : ℝ) / 12 ≤ 1 / (12 * (symX0 a b * (1 - symX0 a b))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 0 < 1 / (12 * (symX0 a b * (1 - symX0 a b))) := by positivity
    rw [symBeta, abs_le]; constructor <;> linarith
  have hMc : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ symX0 a b → |symC0 (symX0 a b) y| ≤
      M / Real.sqrt (symX0 a b * (1 - symX0 a b)) := fun y hy hyp => (hM _ hpI y hy hyp).1
  have hMD : ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ symX0 a b → |symD (symX0 a b) y| ≤
      M / Real.sqrt (symX0 a b * (1 - symX0 a b)) ^ 3 * |symEta (symX0 a b) y| :=
    fun y hy hyp => (hM _ hpI y hy hyp).2
  have hs0 : 0 < Real.sqrt (symX0 a b * (1 - symX0 a b)) := Real.sqrt_pos.2 hS0
  have hτ := symTau_bound ha hb hMc hMD
  have hRb := symR_bound ha hb (by positivity) (by positivity) hMc hMD x hx
  have hr : Real.sqrt (2 * π * (a + b)) = Real.sqrt (2 * π) * Real.sqrt (a + b) :=
    Real.sqrt_mul (by positivity) _
  have hn2 : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt hN.le
  have hn0 : 0 < Real.sqrt (a + b) := Real.sqrt_pos.2 hN
  have hs2 : Real.sqrt (symX0 a b * (1 - symX0 a b)) ^ 2 = a * b / (a + b) ^ 2 := by
    rw [Real.sq_sqrt hS0.le, hS]
  have hc0 : 0 < Real.sqrt (2 * π) := by positivity
  have hc2 := two_le_sqrt_two_pi
  have hc3 := sqrt_two_pi_le_three
  have hE0 := symE_pos (a + b) (symX0 a b) x
  rw [hr] at hτ hRb hKeq
  rw [← Real.sq_sqrt hS0.le] at hβ
  generalize symTau a b = τ at *
  generalize symK a b = K at *
  generalize symBeta (symX0 a b) = β at *
  generalize symE (a + b) (symX0 a b) x = E at *
  generalize symR a b x = R at *
  generalize Real.sqrt (symX0 a b * (1 - symX0 a b)) = s at *
  generalize Real.sqrt (2 * π) = c at *
  generalize Real.sqrt (a + b) = n at *
  have hu2 : (s * n) ^ 2 = a * b / (a + b) := by
    rw [mul_pow, hs2, hn2]; field_simp
  have hu0 : 0 < s * n := by positivity
  have hu1 : 1 ≤ s * n := by
    by_contra hc; push Not at hc
    have : (s * n) ^ 2 < 1 := by nlinarith
    linarith
  have hu4 : 4 * M ≤ s * n := by
    by_contra hc; push Not at hc
    have : (s * n) ^ 2 < (4 * M) ^ 2 := by nlinarith
    nlinarith
  have hτ' : |τ| ≤ 2 * (M / (c * (s * n) ^ 3)) * K := by
    refine hτ.trans (le_of_eq ?_)
    rw [← hn2]; field_simp
  have hK' : K = τ + (s * n) / c + β * s / (c * n) := by
    rw [hKeq, ← hn2]; field_simp
  have hβ' : |β * s / (c * n)| ≤ 1 / (12 * c * (s * n)) := by
    rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by positivity : (0 : ℝ) < c * n)]
    calc |β| * s / (c * n) ≤ 1 / (12 * s ^ 2) * s / (c * n) := by gcongr
      _ = _ := by field_simp
  have harith := symUnif_arith hu1 hu4 hc2 hc3 hM0 hK' hβ' hτ'
  have hbr : |τ| * (c * n) / (s * (a + b)) / 2 +
      (|τ| * (M / s) / s + M / s ^ 3 / (c * n)) / (a + b) =
      |τ| * (c / (s * n)) / 2 + (|τ| * (M / (s * n) ^ 2) + M / (c * (s * n) ^ 3)) := by
    rw [← hn2]; field_simp
  have hpow : (a * b / (a + b)) ^ (-(3 / 2 : ℝ)) = 1 / (s * n) ^ 3 := by
    rw [rpow_neg_three_halves (by positivity), ← hu2, Real.sqrt_sq hu0.le]; ring
  rw [hbr] at hRb
  rw [hpow]
  calc |R| ≤ _ := hRb
    _ ≤ (4 * M + 2 * M ^ 2) / (s * n) ^ 3 * E := mul_le_mul_of_nonneg_right harith hE0.le
    _ = _ := by ring

end Azurite.DLMF
