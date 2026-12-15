/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.HypotRat
public import Azurite.AzBigExpFloat.Equiv.Hypot
public import Azurite.AzBigExpFloat.Equiv.SqrtRat
public import Azurite.AzBigExpFloat.Equiv.RoundToInteger
public import Azurite.AzRat.Equiv.Construct
public import Azurite.AzRat.Equiv.LogBase
public import Azurite.AzInt.Equiv.DivMod

@[expose] public section

/-!
# Correctness of the hypotenuse with rational arguments

* `hypotRatPrecRound_eq`: the rounding of `Spec.hypot a b`;
* `hypotFloatRatPrecRound_eq`, `hypotRatFloatPrecRound_eq`: the lift of `v ↦ Spec.hypot v q`
  (resp. `Spec.hypot q v`) over the float.
-/

namespace Azurite.AzBigExpFloat

open RoundingTarget

theorem Spec.hypot_comm (a b : EReal) : Spec.hypot a b = Spec.hypot b a := by
  unfold Spec.hypot
  by_cases h : a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥
  · have h' : b = ⊤ ∨ b = ⊥ ∨ a = ⊤ ∨ a = ⊥ := by tauto
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  · have h' : ¬ (b = ⊤ ∨ b = ⊥ ∨ a = ⊤ ∨ a = ⊥) := by tauto
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      add_comm]

/-- The square of a rational is that of `num / den`. -/
theorem sq_toRat (q : AzRat) :
    (AzRat.toRat q : ℝ) ^ 2 = (q.num.toNat : ℝ) ^ 2 / (q.den.toNat : ℝ) ^ 2 := by
  rw [← sq_abs, AzRat.abs_toRat_eq, div_pow]

theorem hypotRatPrecRound_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypotRatPrecRound a b p mode
      = roundVal p mode
          (Spec.hypot ((AzRat.toRat a : ℝ) : EReal) ((AzRat.toRat b : ℝ) : EReal)) := by
  unfold hypotRatPrecRound
  rw [Spec.hypot_coe_coe]
  by_cases h : a.num = 0 ∧ b.num = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), (AzRat.toRat_eq_zero_iff a).mpr h.1,
      (AzRat.toRat_eq_zero_iff b).mpr h.2]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hda : (0 : ℝ) < a.den.toNat := by exact_mod_cast AzRat.den_toNat_pos a
    have hdb : (0 : ℝ) < b.den.toNat := by exact_mod_cast AzRat.den_toNat_pos b
    have hN : (AzNat.square a.num * AzNat.square b.den + AzNat.square b.num * AzNat.square a.den)
        ≠ 0 := by
      rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_add, AzNat.toNat_mul, AzNat.toNat_mul,
        AzNat.toNat_square, AzNat.toNat_square, AzNat.toNat_square, AzNat.toNat_square]
      have ha := AzRat.den_toNat_pos a
      have hb := AzRat.den_toNat_pos b
      rcases not_and_or.mp h with h1 | h1
      · have := AzRat.num_toNat_pos a h1
        positivity
      · have := AzRat.num_toNat_pos b h1
        positivity
    have hD : AzNat.square a.den * AzNat.square b.den ≠ 0 := by
      rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_mul, AzNat.toNat_square, AzNat.toNat_square]
      have ha := AzRat.den_toNat_pos a
      have hb := AzRat.den_toNat_pos b
      positivity
    rw [sqrtRatCore_eq _ _ hN hD, sq_toRat, sq_toRat]
    congr 4
    simp only [AzNat.toNat_add, AzNat.toNat_mul, AzNat.toNat_square]
    push_cast
    field_simp

/-- `|q| < 2^(|num| − |den| + 1)`. -/
theorem abs_toRat_lt_two_pow (q : AzRat) :
    |(AzRat.toRat q : ℝ)| <
      (2 : ℝ) ^ ((AzNat.ofNat q.num.size).toAzInt - (AzNat.ofNat q.den.size).toAzInt +
        (AzNat.ofNat 1).toAzInt).toInt := by
  rw [AzInt.toInt_add, AzInt.toInt_sub, toInt_toAzInt, toInt_toAzInt, toInt_toAzInt,
    AzNat.toNat_ofNat, AzNat.toNat_ofNat, AzNat.toNat_ofNat, AzRat.abs_toRat_eq]
  have hd0 := AzRat.den_toNat_pos q
  have hdR : (0 : ℝ) < q.den.toNat := by exact_mod_cast hd0
  have hn : (q.num.toNat : ℝ) < 2 ^ q.num.size := by
    have := Nat.lt_size_self q.num.toNat
    rw [AzNat.size_toNat] at this
    exact_mod_cast this
  have hd : (2 : ℝ) ^ (q.den.size - 1) ≤ q.den.toNat := by
    have hs : 0 < q.den.size := by
      rw [← AzNat.size_toNat]; exact Nat.size_pos.mpr hd0
    have := Nat.lt_size.mp (show q.den.size - 1 < q.den.toNat.size by
      rw [AzNat.size_toNat]; omega)
    exact_mod_cast this
  rw [div_lt_iff₀ hdR]
  have hs : 0 < q.den.size := by
    rw [← AzNat.size_toNat]; exact Nat.size_pos.mpr hd0
  calc (q.num.toNat : ℝ) < 2 ^ q.num.size := hn
    _ = (2 : ℝ) ^ (((q.num.size : ℤ) - q.den.size + 1)) * 2 ^ (q.den.size - 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ q.den.size)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem hypotFloatRatExact_eq (c : AzNat) (hc : c ≠ 0) (w : AzInt) (n d : AzNat) (hd : d ≠ 0)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypotFloatRatExact c w n d p mode
      = roundVal p mode (some ((Real.sqrt (((c.toNat : ℝ) * 2 ^ w.toInt) ^ 2 +
          (n.toNat : ℝ) ^ 2 / (d.toNat : ℝ) ^ 2) : ℝ) : EReal)) := by
  unfold hypotFloatRatExact
  simp only
  have habs : (w.abs.toNat : ℤ) = |w.toInt| := AzInt.abs_toNat_eq w
  have hc0 : 0 < c.toNat := Nat.pos_of_ne_zero (fun h => hc ((AzNat.eq_zero_iff_toNat c).mpr h))
  have hd0 : 0 < d.toNat := Nat.pos_of_ne_zero (fun h => hd ((AzNat.eq_zero_iff_toNat d).mpr h))
  have hdR : (0 : ℝ) < d.toNat := by exact_mod_cast hd0
  have h2 : (0 : ℝ) < 2 ^ w.toInt := zpow_pos (by norm_num) _
  by_cases hsg : w.sign = true
  · have hg0 : 0 ≤ w.toInt := (AzInt.sign_eq_true_iff w).mp hsg
    have hk : (2 : ℝ) ^ (2 * w.abs.toNat) = (2 ^ w.toInt) ^ 2 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; rw [habs, abs_of_nonneg hg0]; ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsg)]
    have hN : (AzNat.square c * AzNat.square d).shiftLeft (2 * w.abs.toNat) + AzNat.square n
        ≠ 0 := by
      rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_add, AzNat.toNat_shiftLeft, AzNat.toNat_mul,
        AzNat.toNat_square, AzNat.toNat_square]
      positivity
    have hD : AzNat.square d ≠ 0 := by
      rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_square]; positivity
    rw [sqrtRatCore_eq _ _ hN hD]
    congr 4
    rw [AzNat.toNat_add, AzNat.toNat_shiftLeft, AzNat.toNat_mul, AzNat.toNat_square,
      AzNat.toNat_square, AzNat.toNat_square]
    push_cast
    rw [hk]
    field_simp
  · have hg0 : w.toInt < 0 := by
      have := (AzInt.sign_eq_true_iff w).not.mp hsg; push Not at this; exact this
    have hk : (2 : ℝ) ^ (2 * w.abs.toNat) * (2 ^ w.toInt) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
      rw [show (((2 * w.abs.toNat : ℕ) : ℤ) + w.toInt * ((2 : ℕ) : ℤ)) = 0 by
        push_cast; rw [habs, abs_of_neg hg0]; ring]
      rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false hsg)]
    have hN : AzNat.square c * AzNat.square d + (AzNat.square n).shiftLeft (2 * w.abs.toNat)
        ≠ 0 := by
      rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_add, AzNat.toNat_shiftLeft, AzNat.toNat_mul,
        AzNat.toNat_square, AzNat.toNat_square]
      positivity
    have hD : (AzNat.square d).shiftLeft (2 * w.abs.toNat) ≠ 0 := by
      rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_shiftLeft, AzNat.toNat_square]; positivity
    rw [sqrtRatCore_eq _ _ hN hD]
    congr 4
    rw [AzNat.toNat_add, AzNat.toNat_shiftLeft, AzNat.toNat_shiftLeft, AzNat.toNat_mul,
      AzNat.toNat_square, AzNat.toNat_square, AzNat.toNat_square]
    push_cast
    have hK : (0 : ℝ) < 2 ^ (2 * w.abs.toNat) := by positivity
    have hu : ((c.toNat : ℝ) * 2 ^ w.toInt) ^ 2 = (c.toNat : ℝ) ^ 2 / 2 ^ (2 * w.abs.toNat) := by
      rw [eq_div_iff hK.ne']
      linear_combination (c.toNat : ℝ) ^ 2 * hk
    rw [hu]
    field_simp

/-! ### The far-below shortcut -/

/-- No float of precision `p + 1` lies in `(r, r + 2^(s − D))` for `r = n/d > 2^(f−1)`,
`s = min(0, f − (p + 1))`, `d < 2^D`: every such float above `r` is a multiple of `2^s`. -/
theorem farBelow_le_of_float (p : ℕ) [NeZero p] {n d : ℕ} (hd : 0 < d) (hn : 0 < n) {f : ℤ}
    (hf : (2 : ℝ) ^ (f - 1) < (n : ℝ) / d) {D : ℕ} (hD : (d : ℝ) < 2 ^ D) {c : ℝ}
    (hc : ((c : ℝ) : EReal) ∈ floatSet (p + 1)) (h1 : (n : ℝ) / d < c) :
    (n : ℝ) / d + (2 : ℝ) ^ (min 0 (f - (p + 1)) - D) ≤ c := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < (n : ℝ) / d := by positivity
  rw [floatSet_eq] at hc
  rcases hc with hc | hc
  · rcases hc with h0 | ⟨M, k, hM0, hMlt, hMk⟩
    · have : c = 0 := by exact_mod_cast h0
      linarith
    have hck : (M : ℝ) * 2 ^ k = c := by
      have := EReal.coe_eq_coe_iff.mp hMk
      rw [← this]; norm_num
    have h2k : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) _
    have hMpos : 0 < M := by
      by_contra hM
      have : (M : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hM
      nlinarith
    have hMlt' : (M : ℝ) < 2 ^ (p + 1) := by
      have := lt_of_abs_lt hMlt
      exact_mod_cast this
    set s : ℤ := min 0 (f - (p + 1)) with hs
    have hk : s ≤ k := by
      by_contra hk
      have hk' : k + (p + 1) ≤ f - 1 := by omega
      have : c < (2 : ℝ) ^ (f - 1) := by
        calc c = (M : ℝ) * 2 ^ k := hck.symm
          _ < 2 ^ (p + 1) * 2 ^ k := mul_lt_mul_of_pos_right hMlt' h2k
          _ = (2 : ℝ) ^ (k + (p + 1)) := by
              rw [zpow_add₀ (by norm_num),
                show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; ring
          _ ≤ 2 ^ (f - 1) := zpow_le_zpow_right₀ (by norm_num) hk'
      linarith
    have hs0 : s ≤ 0 := min_le_left _ _
    -- `c = N/P` with `N = M 2^(k−s)`, `P = 2^(−s)`
    set P : ℕ := 2 ^ (-s).toNat with hP
    have hPpos : (0 : ℝ) < P := by positivity
    have hsP : (2 : ℝ) ^ s = 1 / P := by
      rw [hP, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
        zpow_neg, one_div, inv_inv]
    set N : ℤ := M * 2 ^ (k - s).toNat with hN
    have hcN : c = (N : ℝ) / P := by
      rw [← hck, hN]
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k - s)]
      have : (2 : ℝ) ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← zpow_add₀ (by norm_num)]; ring_nf
      rw [this, hsP]; field_simp
    have hK : 0 < N * d - n * P := by
      have : (n : ℝ) / d < (N : ℝ) / P := hcN ▸ h1
      rw [div_lt_div_iff₀ hdR hPpos] at this
      have : (n : ℝ) * P < N * d := by linarith
      exact_mod_cast (by linarith : (0 : ℝ) < N * d - n * P)
    have hK1 : (1 : ℝ) ≤ (N * d - n * P : ℤ) := by exact_mod_cast hK
    have hdiff : c - (n : ℝ) / d = ((N * d - n * P : ℤ) : ℝ) / (P * d) := by
      rw [hcN]; push_cast; field_simp
    have hb : (2 : ℝ) ^ (s - D) ≤ 1 / (P * d) := by
      rw [zpow_sub₀ (by norm_num), hsP, zpow_natCast, div_div, one_div_le_one_div
        (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left hD.le hPpos.le
    have : 1 / ((P : ℝ) * d) ≤ ((N * d - n * P : ℤ) : ℝ) / (P * d) :=
      div_le_div_of_nonneg_right hK1 (by positivity)
    linarith
  · exfalso
    rcases hc with h | h <;> simp at h

/-- For `A ≠ 0`, `|A| < 2^e`, `2^(f−1) < r` and `2e − f ≤ b`: `r < √(A² + r²) < r + 2^b`. -/
theorem farBelow_sqrt_bounds {A r : ℝ} {e f b : ℤ} (hA0 : A ≠ 0) (hA : |A| < (2 : ℝ) ^ e)
    (hf : (2 : ℝ) ^ (f - 1) < r) (he : 2 * e - f ≤ b) :
    r < Real.sqrt (A ^ 2 + r ^ 2) ∧ Real.sqrt (A ^ 2 + r ^ 2) < r + 2 ^ b := by
  have hr0 : 0 < r := lt_trans (zpow_pos (by norm_num) _) hf
  have hA2 : 0 < A ^ 2 := by positivity
  have h2b : (0 : ℝ) < 2 ^ b := zpow_pos (by norm_num) _
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt hr0.le]; linarith
  · rw [Real.sqrt_lt' (by positivity)]
    have h1 : A ^ 2 < (2 : ℝ) ^ (2 * e) := by
      have h := pow_lt_pow_left₀ hA (abs_nonneg A) two_ne_zero
      rw [sq_abs] at h
      calc A ^ 2 < ((2 : ℝ) ^ e) ^ 2 := h
        _ = 2 ^ (2 * e) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ (2 * e) ≤ 2 ^ b * 2 ^ f := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ f = 2 * 2 ^ (f - 1) := by
      rw [show f = f - 1 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring_nf
    nlinarith

/-- The far-below congruence: under the shortcut condition the rounding of `√(A² + r²)` does not
depend on `A`. -/
theorem hypot_far_below (p : ℕ) [NeZero p] (mode : RoundingMode) {n d : ℕ} (hd : 0 < d)
    (hn : 0 < n) {f : ℤ} (hf : (2 : ℝ) ^ (f - 1) < (n : ℝ) / d) {D : ℕ} (hD : (d : ℝ) < 2 ^ D)
    {A A' : ℝ} {e e' : ℤ} (hA0 : A ≠ 0) (hA : |A| < (2 : ℝ) ^ e) (hA0' : A' ≠ 0)
    (hA' : |A'| < (2 : ℝ) ^ e') (he : 2 * e - f ≤ min 0 (f - (p + 1)) - D)
    (he' : 2 * e' - f ≤ min 0 (f - (p + 1)) - D) :
    roundVal p mode (some ((Real.sqrt (A ^ 2 + ((n : ℝ) / d) ^ 2) : ℝ) : EReal))
      = roundVal p mode (some ((Real.sqrt (A' ^ 2 + ((n : ℝ) / d) ^ 2) : ℝ) : EReal)) := by
  obtain ⟨l1, u1⟩ := farBelow_sqrt_bounds hA0 hA hf he
  obtain ⟨l2, u2⟩ := farBelow_sqrt_bounds hA0' hA' hf he'
  refine roundVal_congr_of_no_boundary_Ioo p mode _ _ _ _ l1 u1 l2 u2 fun c hc ⟨h1, h2⟩ => ?_
  have := farBelow_le_of_float p hd hn hf hD hc h1
  linarith

theorem hypotFarBelowData_toInt (n d : AzNat) (p : ℕ) :
    (hypotFarBelowData n d p).1.toInt = (n.size : ℤ) - d.size ∧
      (hypotFarBelowData n d p).2.toInt = min 0 ((n.size : ℤ) - d.size - (p + 1)) - d.size := by
  unfold hypotFarBelowData
  simp only
  refine ⟨by rw [AzInt.toInt_sub, toInt_toAzInt, toInt_toAzInt, AzNat.toNat_ofNat,
    AzNat.toNat_ofNat], ?_⟩
  split_ifs with h
  · have h' := (AzInt.le_iff_toInt_le _ _).mp h
    simp only [AzInt.toInt_sub, toInt_toAzInt, AzNat.toNat_ofNat] at h' ⊢
    push_cast at h' ⊢
    omega
  · have h' := (AzInt.le_iff_toInt_le _ _).not.mp h
    simp only [AzInt.toInt_sub, toInt_toAzInt, AzNat.toNat_ofNat] at h' ⊢
    push_cast at h' ⊢
    omega

/-- `n/d > 2^(|n| − |d| − 1)` for `n, d > 0`. -/
theorem two_pow_size_lt_div {n d : AzNat} (hn : 0 < n.toNat) (hd : 0 < d.toNat) :
    (2 : ℝ) ^ ((n.size : ℤ) - d.size - 1) < (n.toNat : ℝ) / d.toNat := by
  have hdR : (0 : ℝ) < d.toNat := by exact_mod_cast hd
  have hn1 : (2 : ℝ) ^ (n.size - 1) ≤ n.toNat := by
    have hs : 0 < n.size := by rw [← AzNat.size_toNat]; exact Nat.size_pos.mpr hn
    have := Nat.lt_size.mp (show n.size - 1 < n.toNat.size by rw [AzNat.size_toNat]; omega)
    exact_mod_cast this
  have hd1 : (d.toNat : ℝ) < 2 ^ d.size := by
    have := Nat.lt_size_self d.toNat
    rw [AzNat.size_toNat] at this
    exact_mod_cast this
  have hs : 0 < n.size := by rw [← AzNat.size_toNat]; exact Nat.size_pos.mpr hn
  rw [lt_div_iff₀ hdR]
  calc (2 : ℝ) ^ ((n.size : ℤ) - d.size - 1) * d.toNat
      < 2 ^ ((n.size : ℤ) - d.size - 1) * 2 ^ d.size :=
        mul_lt_mul_of_pos_left hd1 (zpow_pos (by norm_num) _)
    _ = 2 ^ (n.size - 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ n.size)]; ring
    _ ≤ n.toNat := hn1

/-- **`hypotFloatRatPrecRound` is the lift of `v ↦ Spec.hypot v q`.** -/
theorem hypotFloatRatPrecRound_eq (x : AzBigExpFloat) (q : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    hypotFloatRatPrecRound x q p mode
      = liftVal (fun v => Spec.hypot v ((AzRat.toRat q : ℝ) : EReal)) x p mode := by
  unfold liftVal
  cases x with
  | nan => rfl
  | infinity s =>
    cases s <;> simp [hypotFloatRatPrecRound, Spec.hypot_top_left, Spec.hypot_bot_left]
  | zero =>
    simp only [hypotFloatRatPrecRound, toVal_zero, Option.bind_some]
    rw [hypotRatPrecRound_eq, AzRat.toRat_zero, Rat.cast_zero, EReal.coe_zero]
  | finite s e q' m hv =>
    simp only [hypotFloatRatPrecRound, toVal_finite, Option.bind_some]
    by_cases hq0 : q.num = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq0), hypotPrecRound_eq_liftVal₂,
        (AzRat.toRat_eq_zero_iff q).mpr hq0]
      unfold liftVal₂
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq0), Spec.hypot_coe_coe]
      have hc := coreSignificand_ne_zero hv
      have hsq : finiteVal s e m ^ 2 = finiteVal true e (coreSignificand q' m) ^ 2 :=
        finiteVal_sq_core s e hv
      by_cases hfar : (AzNat.ofNat (max (coreSignificand q' m).size p + 2)).toAzInt ≤
          (e - ((AzNat.ofNat q.num.size).toAzInt - (AzNat.ofNat q.den.size).toAzInt +
            (AzNat.ofNat 1).toAzInt)) +
          (e - ((AzNat.ofNat q.num.size).toAzInt - (AzNat.ofNat q.den.size).toAzInt +
            (AzNat.ofNat 1).toAzInt))
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfar)]
        have hB0 : 0 < |(AzRat.toRat q : ℝ)| :=
          abs_pos.mpr (fun h => hq0 ((AzRat.toRat_eq_zero_iff q).mp h))
        rw [hypot_far e _ hc _ |(AzRat.toRat q : ℝ)| hB0 (abs_toRat_lt_two_pow q) p mode hfar,
          sq_abs, hsq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hfar)]
        obtain ⟨hf1, hf2⟩ := hypotFarBelowData_toInt q.num q.den p
        by_cases hbelow : (e + e) - (hypotFarBelowData q.num q.den p).1 ≤
            (hypotFarBelowData q.num q.den p).2
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbelow)]
          have hone : AzNat.ofNat 1 ≠ 0 := by
            rw [Ne, AzNat.eq_zero_iff_toNat, AzNat.toNat_ofNat]; norm_num
          rw [hypotFloatRatExact_eq _ hone _ _ _ q.den_nz, sq_toRat, hsq]
          have hb := (AzInt.le_iff_toInt_le _ _).mp hbelow
          rw [AzInt.toInt_sub, AzInt.toInt_add, hf1, hf2] at hb
          have hn := AzRat.num_toNat_pos q hq0
          have hd := AzRat.den_toNat_pos q
          have hD : (q.den.toNat : ℝ) < 2 ^ q.den.size := by
            have := Nat.lt_size_self q.den.toNat
            rw [AzNat.size_toNat] at this
            exact_mod_cast this
          have hfl := two_pow_size_lt_div hn hd
          set k : ℤ := ((q.num.size : ℤ) - q.den.size + (min 0 ((q.num.size : ℤ) - q.den.size -
            (p + 1)) - q.den.size)) / 2 with hk
          have hw : (((hypotFarBelowData q.num q.den p).1 +
              (hypotFarBelowData q.num q.den p).2).ediv (AzNat.ofNat 2).toAzInt -
              (AzNat.ofNat 1).toAzInt).toInt = k - 1 := by
            rw [AzInt.toInt_sub, AzInt.toInt_ediv, AzInt.toInt_add, hf1, hf2, toInt_toAzInt,
              toInt_toAzInt, AzNat.toNat_ofNat, AzNat.toNat_ofNat]
            push_cast; rfl
          rw [hw, AzNat.toNat_ofNat, Nat.cast_one, one_mul]
          have hA0 : finiteVal true e (coreSignificand q' m) ≠ 0 :=
            (finiteVal_true_pos' e _ hc).ne'
          have hA := (abs_finiteVal_bounds' true e _ hc).2
          have hA0' : (2 : ℝ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
          have hA' : |(2 : ℝ) ^ (k - 1)| < 2 ^ k := by
            rw [abs_of_pos (zpow_pos (by norm_num) _)]
            exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
          rw [← div_pow]
          refine (hypot_far_below p mode hd hn (f := (q.num.size : ℤ) - q.den.size) ?_ hD hA0' hA'
            hA0 hA ?_ ?_)
          · convert hfl using 2
          · omega
          · omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbelow),
            hypotFloatRatExact_eq _ hc _ _ _ q.den_nz, sq_toRat, finiteVal_eq_core_mul s e hv]
          congr 4
          rw [AzInt.toInt_sub, toInt_toAzInt, AzNat.toNat_ofNat]
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- `hypotRatFloatPrecRound` is the lift of `v ↦ Spec.hypot q v`. -/
theorem hypotRatFloatPrecRound_eq (q : AzRat) (x : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    hypotRatFloatPrecRound q x p mode
      = liftVal (fun v => Spec.hypot ((AzRat.toRat q : ℝ) : EReal) v) x p mode := by
  rw [hypotRatFloatPrecRound, hypotFloatRatPrecRound_eq]
  simp only [Spec.hypot_comm _ ((AzRat.toRat q : ℝ) : EReal)]

end Azurite.AzBigExpFloat
