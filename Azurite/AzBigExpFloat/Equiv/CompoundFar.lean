/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.CompoundFar
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.SciBracket

@[expose] public section

/-!
# The bracket of `(1 + x)^n` for a huge positive `x`, and Ziv's certificate

* `compoundFarBracket_spec`: for `x > 0` the bracket encloses `(1 + x)^n` (`n ≠ 0`), with width
  at most `(1 + x)^n · sciWidthFactor (|n| − 1) w` at working precision `w ≥ 2`.
* `compoundFar_not_mem_floatSet`: for `x = m 2^(e − size m)` with `e > size m + p + 64`, `1 + x`
  is an odd integer above `2^(p+1)`, so `(1 + x)^n` is no float of precision `p + 1`
  (`not_mem_floatSet_of_odd_mul`, `not_mem_floatSet_of_div_odd`).
* `compoundFarApprox_isSome_exists`: so Ziv's loop on `compoundFarApprox` terminates;
  `compoundFar_eq`: and it returns the correct rounding.
-/

namespace Azurite.AzBigExpFloat

/-! ### Directed integer powers -/

theorem powFloor_err {z : AzBigExpFloat} {zv : ℝ} (hz : z.toVal = some (zv : EReal))
    (hz0 : 0 < zv) {n : AzInt} (hn : n.toInt ≠ 0) (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (powIntLimPrecRound z n w .Floor).1.toVal = some (r : EReal) ∧
      FloorOf w (zv ^ n.toInt) r := by
  rw [powIntLimPrecRound_eq_liftVal, liftVal, hz, Option.bind_some, Spec.powInt_coe,
    ite_eq_right hn, ite_eq_right (fun h => hz0.ne' h.1)]
  exact roundVal_floor_err w (zpow_nonneg hz0.le _)

theorem powCeil_err {z : AzBigExpFloat} {zv : ℝ} (hz : z.toVal = some (zv : EReal))
    (hz0 : 0 < zv) {n : AzInt} (hn : n.toInt ≠ 0) (w : ℕ) [NeZero w] :
    ∃ r : ℝ, (powIntLimPrecRound z n w .Ceiling).1.toVal = some (r : EReal) ∧
      CeilOf w (zv ^ n.toInt) r := by
  rw [powIntLimPrecRound_eq_liftVal, liftVal, hz, Option.bind_some, Spec.powInt_coe,
    ite_eq_right hn, ite_eq_right (fun h => hz0.ne' h.1)]
  exact roundVal_ceiling_err w (zpow_nonneg hz0.le _)

/-- The width inequalities for `a ≤ 1 ≤ b`, `ab ≤ 1`. -/
theorem compound_width_ineqs {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (hab : a * b ≤ 1) (k : ℕ) :
    a ^ (k + 1) ≤ a / b ^ k ∧ b / a ^ k ≤ b ^ (k + 1) / a ^ (k + 1) ∧
      b ^ (k + 1) ≤ b ^ (k + 1) / a ^ (k + 1) := by
  have hbk : 0 < b ^ k := pow_pos (by linarith) k
  have hak : 0 < a ^ k := pow_pos ha0 k
  refine ⟨?_, ?_, le_div_self (by positivity) (pow_pos ha0 _) (pow_le_one₀ ha0.le ha1)⟩
  · rw [le_div_iff₀ hbk]
    have h1 : (a * b) ^ k ≤ 1 := pow_le_one₀ (by positivity) hab
    calc a ^ (k + 1) * b ^ k = a * (a * b) ^ k := by rw [mul_pow, pow_succ]; ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left h1 ha0.le
      _ = a := mul_one a
  · rw [div_le_div_iff₀ hak (pow_pos ha0 _)]
    have h1 : a ≤ b ^ k := ha1.trans (one_le_pow₀ hb1)
    calc b * a ^ (k + 1) = b * a ^ k * a := by ring
      _ ≤ b * a ^ k * b ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = b ^ (k + 1) * a ^ k := by ring

/-! ### The bracket -/

/-- **The bracket of `(1 + x)^n`** for `x > 0`, `n ≠ 0`: two reals around it, at most
`(1 + x)^n · sciWidthFactor (|n| − 1) w` apart, for `w ≥ 2`. -/
theorem compoundFarBracket_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hx0 : 0 < xv) {n : AzInt} (hn : n ≠ 0) {w : ℕ} (hw : 2 ≤ w) :
    ∃ lv hv : ℝ, (compoundFarBracket x n w).1.toVal = some (lv : EReal) ∧
      (compoundFarBracket x n w).2.toVal = some (hv : EReal) ∧
      lv ≤ (1 + xv) ^ n.toInt ∧ (1 + xv) ^ n.toInt ≤ hv ∧
      hv - lv ≤ (1 + xv) ^ n.toInt * sciWidthFactor (n.abs.toNat - 1) w := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨ha1, ha2⟩ := one_sub_two_half_pow_bounds hw
  set a : ℝ := 1 - 2 * (1 / 2 : ℝ) ^ w with ha
  set b : ℝ := 1 + 2 * (1 / 2 : ℝ) ^ w with hb
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ w := by positivity
  have hb1 : 1 ≤ b := by linarith
  have ha0 : 0 < a := by linarith
  have hab : a * b ≤ 1 := by
    have h : a * b = 1 - (2 * (1 / 2 : ℝ) ^ w) ^ 2 := by rw [ha, hb]; ring
    rw [h]; linarith [sq_nonneg (2 * (1 / 2 : ℝ) ^ w)]
  set N : ℝ := 1 + xv with hNdef
  have hN : 0 < N := by linarith
  obtain ⟨zl, hzl, hzlF⟩ := addFloor_err toVal_one' hx w (by linarith)
  obtain ⟨zh, hzh, hzhC⟩ := addCeiling_err toVal_one' hx w (by linarith)
  have hzl1 : N * a ≤ zl := hzlF.mul_ge
  have hzl2 : zl ≤ N := hzlF.le
  have hzh1 : N ≤ zh := hzhC.ge
  have hzh2 : zh ≤ N * b := hzhC.le_mul
  have hzl0 : 0 < zl := (mul_pos hN ha0).trans_le hzl1
  have hzh0 : 0 < zh := hN.trans_le hzh1
  have hn0 := toInt_ne_zero_of_ne_zero hn
  set k := n.abs.toNat with hk_def
  have hk : (k : ℤ) = |n.toInt| := AzInt.abs_toNat_eq n
  have hk0 : 0 < k := by have := abs_pos.mpr hn0; omega
  obtain ⟨hw1, hw2, hw3⟩ := compound_width_ineqs ha0 ha2 hb1 hab k
  have hfac : sciWidthFactor (k - 1) w = b ^ (k + 1) / a ^ (k + 1) - a ^ (k + 1) := by
    rw [sciWidthFactor, show k - 1 + 2 = k + 1 by omega]
  have hNk : 0 < N ^ k := pow_pos hN k
  unfold compoundFarBracket
  rw [max_eq_left hw, hfac]
  by_cases hs : n.sign = true
  · have hnk : n.toInt = k := by unfold AzInt.toInt; simp [hs, hk_def]
    simp only [hs, ↓reduceIte]
    obtain ⟨r1, hr1, hr1F⟩ := powFloor_err hzl hzl0 hn0 w
    obtain ⟨r2, hr2, hr2C⟩ := powCeil_err hzh hzh0 hn0 w
    rw [hnk, zpow_natCast] at hr1F hr2C
    rw [hnk, zpow_natCast]
    refine ⟨r1, r2, hr1, hr2, hr1F.le.trans (pow_le_pow_left₀ hzl0.le hzl2 k),
      (pow_le_pow_left₀ hN.le hzh1 k).trans hr2C.ge, ?_⟩
    have hlo : N ^ k * a ^ (k + 1) ≤ r1 := by
      calc N ^ k * a ^ (k + 1) = (N * a) ^ k * a := by ring_nf
        _ ≤ zl ^ k * a :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hzl1 k) ha0.le
        _ ≤ r1 := hr1F.mul_ge
    have hhi : r2 ≤ N ^ k * b ^ (k + 1) := by
      calc r2 ≤ zh ^ k * b := hr2C.le_mul
        _ ≤ (N * b) ^ k * b :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hzh0.le hzh2 k) (by linarith)
        _ = N ^ k * b ^ (k + 1) := by ring_nf
    have := mul_le_mul_of_nonneg_left hw3 hNk.le
    rw [mul_sub]
    linarith
  · have hs' : n.sign = false := by simpa using hs
    have hnk : n.toInt = -k := by unfold AzInt.toInt; simp [hs', hk_def]
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r1, hr1, hr1F⟩ := powFloor_err hzh hzh0 hn0 w
    obtain ⟨r2, hr2, hr2C⟩ := powCeil_err hzl hzl0 hn0 w
    rw [hnk, zpow_neg, zpow_natCast] at hr1F hr2C
    rw [hnk, zpow_neg, zpow_natCast]
    refine ⟨r1, r2, hr1, hr2,
      hr1F.le.trans (inv_anti₀ hNk (pow_le_pow_left₀ hN.le hzh1 k)),
      (inv_anti₀ (pow_pos hzl0 k) (pow_le_pow_left₀ hzl0.le hzl2 k)).trans hr2C.ge, ?_⟩
    have hlo : (N ^ k)⁻¹ * a ^ (k + 1) ≤ r1 := by
      calc (N ^ k)⁻¹ * a ^ (k + 1) ≤ (N ^ k)⁻¹ * (a / b ^ k) :=
            mul_le_mul_of_nonneg_left hw1 (inv_nonneg.mpr hNk.le)
        _ = ((N * b) ^ k)⁻¹ * a := by rw [mul_pow, mul_inv, div_eq_mul_inv]; ring
        _ ≤ (zh ^ k)⁻¹ * a := mul_le_mul_of_nonneg_right
            (inv_anti₀ (pow_pos hzh0 k) (pow_le_pow_left₀ hzh0.le hzh2 k)) ha0.le
        _ ≤ r1 := hr1F.mul_ge
    have hhi : r2 ≤ (N ^ k)⁻¹ * (b ^ (k + 1) / a ^ (k + 1)) := by
      calc r2 ≤ (zl ^ k)⁻¹ * b := hr2C.le_mul
        _ ≤ ((N * a) ^ k)⁻¹ * b := mul_le_mul_of_nonneg_right
            (inv_anti₀ (pow_pos (mul_pos hN ha0) k) (pow_le_pow_left₀ (by positivity) hzl1 k))
            (by linarith)
        _ = (N ^ k)⁻¹ * (b / a ^ k) := by
            rw [mul_pow, mul_inv, div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hw2 (inv_nonneg.mpr hNk.le)
    calc r2 - r1 ≤ (N ^ k)⁻¹ * (b ^ (k + 1) / a ^ (k + 1)) - (N ^ k)⁻¹ * a ^ (k + 1) := by
          linarith
      _ = _ := by ring

/-! ### The value is not a rounding boundary -/

/-- **`(1 + x)^n` is no rounding boundary** for `x = m 2^(e − size m)` with
`e > size m + p + 64` and `n ≠ 0`: `1 + x` is an odd integer above `2^(p+1)`. -/
theorem compoundFar_not_mem_floatSet (p : ℕ) [NeZero p] (e : AzInt) (m : AzNat) (hm : m ≠ 0)
    (hbig : (m.size : ℤ) + p + 64 < e.toInt) {n : AzInt} (hn : n ≠ 0) {σ : ℝ} (hσ : |σ| = 1) :
    ((σ * (1 + finiteVal true e m) ^ n.toInt : ℝ) : EReal) ∉ floatSet (p + 1) := by
  set D := (e.toInt - m.size).toNat with hD
  have hDz : ((D : ℕ) : ℤ) = e.toInt - m.size := by rw [hD]; omega
  have hm1 : 1 ≤ m.toNat :=
    Nat.pos_of_ne_zero fun h => hm (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
  set N : ℕ := 1 + m.toNat * 2 ^ D with hN
  have hval : 1 + finiteVal true e m = (N : ℝ) := by
    rw [finiteVal, ← hDz, zpow_natCast, hN]; push_cast; simp
  have hD1 : 1 ≤ D := by omega
  have hodd : Odd N := by
    rw [hN]
    refine Even.one_add ?_
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left _
  have hNp : 2 ^ (p + 1) ≤ N := by
    have h1 : 2 ^ (p + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ D ≤ m.toNat * 2 ^ D := Nat.le_mul_of_pos_left _ hm1
    omega
  have hn0 := toInt_ne_zero_of_ne_zero hn
  set k := n.abs.toNat with hk_def
  have hk : (k : ℤ) = |n.toInt| := AzInt.abs_toNat_eq n
  have hk0 : 0 < k := by have := abs_pos.mpr hn0; omega
  have hNk : 2 ^ (p + 1) ≤ N ^ k :=
    hNp.trans (Nat.le_self_pow hk0.ne' N)
  rw [hval]
  rcases le_or_gt 0 n.toInt with hpos | hneg
  · have hnk : n.toInt = k := by rw [hk, abs_of_nonneg hpos]
    rw [hnk, zpow_natCast]
    have h := not_mem_floatSet_of_odd_mul p (hodd.pow (n := k)) hNk 0 hσ
    simpa using h
  · have hnk : n.toInt = -k := by rw [hk, abs_of_neg hneg]; ring
    rw [hnk, zpow_neg, zpow_natCast]
    have h3 : 3 ≤ N ^ k := by
      have : 4 ≤ 2 ^ (p + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num)
            (by have := NeZero.ne p; omega)
      omega
    have h := not_mem_floatSet_of_div_odd p (hodd.pow (n := k)) h3 0 hσ
    simpa [div_eq_mul_inv] using h

/-! ### Ziv's certificate -/

/-- The sign `σ` of the value Ziv's loop on `compoundFarApprox` approximates: `σ (1 + x)^n`. -/
def compoundFarSign (n : AzInt) : ℝ := if n.sign then 1 else -1

theorem abs_compoundFarSign (n : AzInt) : |compoundFarSign n| = 1 := by
  unfold compoundFarSign; split <;> simp

theorem compoundFarApprox_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hx0 : 0 < xv) {n : AzInt} (hn : n ≠ 0) {w : ℕ} (hw : 2 ≤ w) :
    ∃ lv hv : ℝ, Rounds (compoundFarApprox x n w).1 lv ∧ Rounds (compoundFarApprox x n w).2 hv ∧
      lv ≤ compoundFarSign n * (1 + xv) ^ n.toInt ∧
      compoundFarSign n * (1 + xv) ^ n.toInt ≤ hv ∧
      hv - lv ≤ (1 + xv) ^ n.toInt * sciWidthFactor (n.abs.toNat - 1) w := by
  obtain ⟨lv, hv, hl, hh, h1, h2, h3⟩ := compoundFarBracket_spec hx hx0 hn hw
  unfold compoundFarApprox compoundFarSign
  by_cases hs : n.sign = true
  · simp only [hs, ↓reduceIte, one_mul]
    exact ⟨lv, hv, fun q _ m => setPrecRound_eq_roundVal hl q m,
      fun q _ m => setPrecRound_eq_roundVal hh q m, h1, h2, h3⟩
  · have hs' : n.sign = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    have hl' : (-(compoundFarBracket x n w).1).toVal = some ((-lv : ℝ) : EReal) := by
      rw [toVal_neg, hl]; rfl
    have hh' : (-(compoundFarBracket x n w).2).toVal = some ((-hv : ℝ) : EReal) := by
      rw [toVal_neg, hh]; rfl
    exact ⟨-hv, -lv, fun q _ m => setPrecRound_eq_roundVal hh' q m,
      fun q _ m => setPrecRound_eq_roundVal hl' q m, neg_le_neg h2, neg_le_neg h1,
      by linarith⟩

theorem toInt_far_of_lt {e : AzInt} {m : AzNat} {p : ℕ}
    (hbig : (AzNat.ofNat (m.size + p + 64)).toAzInt < e) :
    (m.size : ℤ) + p + 64 < e.toInt := by
  have := (AzInt.lt_iff_toInt_lt _ _).mp hbig
  rw [toInt_toAzInt, AzNat.toNat_ofNat] at this
  push_cast at this
  exact this

/-- **Ziv's loop on `compoundFarApprox` terminates** for a positive float `x` with exponent
beyond `size m + p + 64`, `n ≠ 0`. -/
theorem compoundFarApprox_isSome_exists (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    {n : AzInt} (hn : n ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hbig : (AzNat.ofNat (m.size + p + 64)).toAzInt < e) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (compoundFarApprox (finite true e q m hv) n (w₀ * 2 ^ f)).1
      (compoundFarApprox (finite true e q m hv) n (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hm : m ≠ 0 := ne_zero_of_finiteValid 0 hv
  have hx0 : 0 < finiteVal true e m := by
    rw [finiteVal_eq_core true e hv]
    exact finiteVal_true_pos' e _ (coreSignificand_ne_zero hv)
  have hv0 : compoundFarSign n * (1 + finiteVal true e m) ^ n.toInt ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) (zpow_ne_zero _ (by linarith))
    have := abs_compoundFarSign n
    rw [h, abs_zero] at this
    exact zero_ne_one this
  refine exists_isSome_of_not_mem_threshold p mode _ hv0
    (compoundFar_not_mem_floatSet p e m hm (toInt_far_of_lt hbig) hn (abs_compoundFarSign n))
    (fun w => (1 + finiteVal true e m) ^ n.toInt * sciWidthFactor (n.abs.toNat - 1) w) ?_ 2
    (fun w hw => compoundFarApprox_spec (toVal_finite true e q m hv) hx0 hn hw) w₀ hw₀
  simpa using (tendsto_sciWidthFactor _).const_mul ((1 + finiteVal true e m) ^ n.toInt)

/-- **Ziv's loop on `compoundFarApprox` returns the correctly rounded `σ (1 + x)^n`.** -/
theorem compoundFar_eq (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    {n : AzInt} (hn : n ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hbig : (AzNat.ofNat (m.size + p + 64)).toAzInt < e)
    (h : ∃ f : ℕ, (roundingPossible
      (compoundFarApprox (finite true e q m hv) n ((p + zivGuardBits) * 2 ^ f)).1
      (compoundFarApprox (finite true e q m hv) n ((p + zivGuardBits) * 2 ^ f)).2 p
        mode).isSome = true) :
    zivLoopCertified (compoundFarApprox (finite true e q m hv) n) p mode (p + zivGuardBits) h
      = roundVal p mode
        (some ((compoundFarSign n * (1 + finiteVal true e m) ^ n.toInt : ℝ) : EReal)) := by
  have hm : m ≠ 0 := ne_zero_of_finiteValid 0 hv
  have hx0 : 0 < finiteVal true e m := by
    rw [finiteVal_eq_core true e hv]
    exact finiteVal_true_pos' e _ (coreSignificand_ne_zero hv)
  refine zivLoopCertified_eq_threshold' p mode _ _
    (compoundFar_not_mem_floatSet p e m hm (toInt_far_of_lt hbig) hn (abs_compoundFarSign n))
    (p + zivGuardBits) (by unfold zivGuardBits; omega) (fun w hw => ?_) h
  obtain ⟨lv, hv', hl, hh, h1, h2, -⟩ :=
    compoundFarApprox_spec (toVal_finite true e q m hv) hx0 hn (w := w)
      (by unfold zivGuardBits at hw; omega)
  exact ⟨lv, hv', hl, hh, h1, h2⟩

end Azurite.AzBigExpFloat
