/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.SciBracket
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.InfiniteToNaN
public import Azurite.AzBigExpFloat.Equiv.DirectedRounding

@[expose] public section

/-!
# The bracket of `n · 10^e`, and Ziv's certificate

* `sciBracket_spec`, `sciApprox_spec`: the bracket encloses `± n · 10^e`, with width at most
  `8 · n · 10^e · 2^(−w)` at working precision `w`.
* `sci_ne_dyadic`, `sci_not_mem_floatSet`: when `|e|` exceeds `p` plus the bit length of `n`,
  the value `± n · 10^e` is no float of precision `p + 1` (no rounding boundary at precision
  `p`): written as `M · 2^k` with `|M| < 2^(p+1)`, the power `5^|e|` would divide `M` (for
  `e > 0`) or `n` (for `e < 0`), and it is larger than both.
* `sciApprox_isSome_exists`: so Ziv's loop on `sciApprox` terminates
  (`exists_isSome_of_not_mem_threshold`), which makes `ofSciBigRound` free of fuel.
-/

namespace Azurite.AzBigExpFloat

/-- A finite float's precision is positive. -/
theorem pos_of_precision?_eq_some (x : AzBigExpFloat) (P : ℕ) (hP : x.precision? = some P) :
    0 < P := by
  cases x with
  | finite s e p m hv => simp only [precision?, Option.some.injEq] at hP; subst hP; exact hv.pos
  | _ => simp [precision?] at hP

/-! ### Exponents of any size -/

open RoundingTarget in
/-- Rounding a real gives a real, the value of the rounding in `floatSet`. -/
theorem roundVal_real (w : ℕ) [NeZero w] (mode : RoundingMode) (x : ℝ) :
    ∃ y : ℝ, (roundVal w mode (some (x : EReal))).1.toVal = some (y : EReal) ∧
      (y : EReal) = (RoundingTarget.round (floatSet w) mode x).val := by
  have hv := (roundVal_coe w mode x).1
  cases hr : (roundVal w mode (some (x : EReal))).1 with
  | nan => rw [hr] at hv; simp [toVal] at hv
  | infinity s => exact absurd hr (roundVal_coe_not_infinity w mode x s)
  | zero =>
    refine ⟨0, by simp [toVal], ?_⟩
    rw [hr] at hv
    simp only [toVal_zero, Option.some.injEq] at hv
    rw [EReal.coe_zero, hv]
  | finite s e q m h =>
    refine ⟨finiteVal s e m, rfl, ?_⟩
    rw [hr] at hv
    simpa [toVal] using hv

/-! ### The bracket -/

/-- **The bracket of `n · 10^e`**: both ends are reals around the value, at most
`8 · n · 10^e · 2^(−w)` apart. -/
theorem sciBracket_spec (n : AzNat) (e : AzInt) (w : ℕ) [NeZero w] :
    ∃ lv hv : ℝ, (sciBracket n e w).1.toVal = some (lv : EReal) ∧
      (sciBracket n e w).2.toVal = some (hv : EReal) ∧
      lv ≤ (n.toNat : ℝ) * 10 ^ e.toInt ∧ (n.toNat : ℝ) * 10 ^ e.toInt ≤ hv ∧
      hv - lv ≤ 8 * ((n.toNat : ℝ) * 10 ^ e.toInt) * (1 / 2 : ℝ) ^ w := by
  set T : ℝ := 10 ^ e.toInt with hT
  set N : ℝ := (n.toNat : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := by positivity
  have hpow : ∀ mode, powIntLimPrecRound (ofAzNat (AzNat.ofNat 10)) e w mode
      = roundVal w mode (some (T : EReal)) := by
    intro mode
    rw [powIntLimPrecRound_eq_liftVal, liftVal, toVal_ofAzNat, AzNat.toNat_ofNat, Option.bind_some,
      Spec.powInt_coe]
    by_cases h0 : e.toInt = 0
    · rw [ite_eq_left h0, hT, h0, zpow_zero, EReal.coe_one]
    · rw [ite_eq_right h0, ite_eq_right (fun h => by norm_num at h)]
      norm_num [hT]
  obtain ⟨tl, htl, hfl⟩ := roundVal_floor_err w hT0
  obtain ⟨th, hth, hcl⟩ := roundVal_ceiling_err w hT0
  rw [← hpow] at htl hth
  have htl0 : 0 ≤ tl := hfl.nonneg
  have hth0 : 0 ≤ th := hT0.trans hcl.ge
  obtain ⟨lv, hlv, hL⟩ := mulFloor_err (toVal_ofAzNat n) htl w (mul_nonneg hN0 htl0)
  obtain ⟨hv, hhv, hH⟩ := mulCeiling_err (toVal_ofAzNat n) hth w (mul_nonneg hN0 hth0)
  refine ⟨lv, hv, hlv, hhv, ?_, ?_, ?_⟩
  · exact hL.le.trans (mul_le_mul_of_nonneg_left hfl.le hN0)
  · exact (mul_le_mul_of_nonneg_left hcl.ge hN0).trans hH.ge
  · set δ : ℝ := 2 * (1 / 2 : ℝ) ^ w with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := by
      have : (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.pos_of_ne_zero (NeZero.ne w))
      rw [hδ]; linarith
    have h1 : th ≤ T * (1 + δ) := by have := hcl.le; rw [hδ]; linarith
    have h2 : T * (1 - δ) ≤ tl := by have := hfl.ge; rw [hδ]; linarith
    have h3 : hv ≤ N * th * (1 + δ) := by have := hH.le; rw [hδ]; linarith
    have h4 : N * tl * (1 - δ) ≤ lv := by have := hL.ge; rw [hδ]; linarith
    have h5 : N * th * (1 + δ) ≤ N * (T * (1 + δ)) * (1 + δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN0) (by linarith)
    have h6 : N * (T * (1 - δ)) * (1 - δ) ≤ N * tl * (1 - δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hN0) (by linarith)
    have h7 : N * (T * (1 + δ)) * (1 + δ) - N * (T * (1 - δ)) * (1 - δ)
        = 8 * (N * T) * (1 / 2 : ℝ) ^ w := by rw [hδ]; ring
    linarith

/-- **The bracket of `± n · 10^e` for Ziv's loop**: two exact reals around the value, at most
`8 · n · 10^e · 2^(−w)` apart. -/
theorem sciApprox_spec (nonneg : Bool) (n : AzNat) (e : AzInt) (w : ℕ) (hw : 0 < w) :
    ∃ lv hv : ℝ, Rounds (sciApprox nonneg n e w).1 lv ∧ Rounds (sciApprox nonneg n e w).2 hv ∧
      lv ≤ (if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e.toInt ∧
      (if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e.toInt ≤ hv ∧
      hv - lv ≤ 8 * ((n.toNat : ℝ) * 10 ^ e.toInt) * (1 / 2 : ℝ) ^ w := by
  have : NeZero w := ⟨hw.ne'⟩
  obtain ⟨lv, hv, hl, hh, h₁, h₂, h₃⟩ := sciBracket_spec n e w
  cases nonneg with
  | true =>
    refine ⟨lv, hv, fun q _ m => setPrecRound_eq_roundVal hl q m,
      fun q _ m => setPrecRound_eq_roundVal hh q m, ?_, ?_, h₃⟩ <;>
      simp only [↓reduceIte, one_mul]
    · exact h₁
    · exact h₂
  | false =>
    have hl' : (-(sciBracket n e w).1).toVal = some ((-lv : ℝ) : EReal) := by
      rw [toVal_neg, hl]; rfl
    have hh' : (-(sciBracket n e w).2).toVal = some ((-hv : ℝ) : EReal) := by
      rw [toVal_neg, hh]; rfl
    refine ⟨-hv, -lv, fun q _ m => setPrecRound_eq_roundVal hh' q m,
      fun q _ m => setPrecRound_eq_roundVal hl' q m, ?_, ?_, by linarith⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff]
    · exact h₂
    · exact h₁

/-! ### The value is not a rounding boundary -/

theorem padicValRat_five_ten : padicValRat 5 (10 : ℚ) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show (10 : ℚ) = 2 * 5 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValRat.of_nat, Nat.Prime.multiplicity_self,
    multiplicity_primes (by decide)]
  norm_num

theorem padicValRat_five_two : padicValRat 5 (2 : ℚ) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    multiplicity_primes (by decide)]
  rfl

/-- `N · 10^e` with `|e|` beyond `p` and the bit length of `N` is not `M · 2^k` with
`|M| < 2^(p+1)`: the power `5^|e|` would divide `M` (for `e > 0`) or `N` (for `e < 0`). -/
theorem sci_ne_dyadic (N : ℕ) (hN : 0 < N) (L p : ℕ) (hL : N < 2 ^ L) (e : ℤ)
    (hbig : p + L < e.natAbs) (M k : ℤ) (hM : M.natAbs < 2 ^ (p + 1)) :
    (N : ℚ) * 10 ^ e ≠ M * 2 ^ k := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro h
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at h
    exact (mul_ne_zero hNq (zpow_ne_zero _ (by norm_num))) h
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM0
  have hv := congrArg (padicValRat 5) h
  rw [padicValRat.mul hNq (zpow_ne_zero _ (by norm_num)),
    padicValRat.mul hMq (zpow_ne_zero _ (by norm_num)), padicValRat.zpow, padicValRat.zpow,
    padicValRat_five_ten, padicValRat_five_two, padicValRat.of_nat, padicValRat.of_int,
    mul_one, mul_zero, add_zero] at hv
  have h25 : ∀ a : ℕ, 2 ^ a ≤ 5 ^ a := fun a => Nat.pow_le_pow_left (by norm_num) a
  have hMn : M.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM0
  rcases Int.natAbs_eq e with he | he
  · -- `e > 0`: `5^|e|` divides `M`
    have hle : e.natAbs ≤ multiplicity 5 M.natAbs := by
      have : (e.natAbs : ℤ) ≤ (padicValInt 5 M : ℤ) := by rw [← hv, ← he]; omega
      exact_mod_cast (show ((e.natAbs : ℕ) : ℤ) ≤ ((multiplicity 5 M.natAbs : ℕ) : ℤ) from this)
    have hdvd := (multiplicity_dvd_iff_le hMn).mpr hle
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hMn) hdvd
    have h2 : 2 ^ (p + 1) ≤ 2 ^ e.natAbs := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := h25 e.natAbs
    omega
  · -- `e < 0`: `5^|e|` divides `N`
    have hle : e.natAbs ≤ multiplicity 5 N := by
      have : (e.natAbs : ℤ) ≤ (multiplicity 5 N : ℤ) := by
        have : (0 : ℤ) ≤ (padicValInt 5 M : ℤ) := Int.natCast_nonneg _
        omega
      exact_mod_cast this
    have hdvd := (multiplicity_dvd_iff_le hN.ne').mpr hle
    have h1 := Nat.le_of_dvd hN hdvd
    have h2 : 2 ^ L ≤ 2 ^ e.natAbs := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := h25 e.natAbs
    omega

/-- **`± n · 10^e` is not a rounding boundary** at precision `p` when `|e|` exceeds `p` plus
the bit length of `n`. -/
theorem sci_not_mem_floatSet (nonneg : Bool) (n : AzNat) (hn : n ≠ 0) (e : ℤ) (p : ℕ) [NeZero p]
    (hbig : p + n.size < e.natAbs) :
    ((((if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e : ℝ)) : EReal) ∉ floatSet (p + 1) := by
  have hNpos : 0 < n.toNat :=
    Nat.pos_of_ne_zero fun h => hn (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
  have hNr : (0 : ℝ) < (n.toNat : ℝ) := by exact_mod_cast hNpos
  have hT : (0 : ℝ) < (10 : ℝ) ^ e := by positivity
  set v : ℝ := (if nonneg then 1 else -1) * (n.toNat : ℝ) * 10 ^ e with hv
  have hv0 : v ≠ 0 := by
    have h : (n.toNat : ℝ) * 10 ^ e ≠ 0 := (mul_pos hNr hT).ne'
    rw [hv]
    cases nonneg
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; exact neg_ne_zero.mpr h
    · simp only [↓reduceIte, one_mul]; exact h
  intro hB
  obtain ⟨M, k, hMk, hlog⟩ := boundary_repr p v hB hv0
  -- `|M| < 2^(p+1)`
  have hlt : |v| < (2 : ℝ) ^ (Int.log 2 |v| + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |v|
    exact_mod_cast this
  have hle : (2 : ℝ) ^ (Int.log 2 |v| + 1) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ ((p : ℤ) + 1) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have habs : |v| = |(M : ℝ)| * (2 : ℝ) ^ k := by
    rw [hMk, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)]
  have hMlt : |(M : ℝ)| < (2 : ℝ) ^ ((p : ℤ) + 1) := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have : |(M : ℝ)| * (2 : ℝ) ^ k < (2 : ℝ) ^ ((p : ℤ) + 1) * (2 : ℝ) ^ k := by
      rw [← habs]; linarith
    exact lt_of_mul_lt_mul_right this h2k.le
  have hMn : M.natAbs < 2 ^ (p + 1) := by
    have h : ((M.natAbs : ℕ) : ℝ) < ((2 ^ (p + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      exact_mod_cast hMlt
    exact_mod_cast h
  have hsize : n.toNat < 2 ^ n.size := by
    rw [← AzNat.size_toNat]; exact Nat.lt_size_self _
  -- the equation over `ℚ`, with the sign moved into `M`
  refine sci_ne_dyadic n.toNat hNpos n.size p hsize e hbig (if nonneg then M else -M) k
    (by cases nonneg <;> simpa using hMn) ?_
  apply Rat.cast_injective (α := ℝ)
  rw [hv] at hMk
  cases nonneg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMk ⊢ <;> push_cast <;> linarith

/-! ### Ziv's certificate -/

/-- **Ziv's loop on the bracket of `± n · 10^e` terminates** when `|e|` exceeds `p` plus the bit
length of `n`: the value is no rounding boundary, and the bracket shrinks to it. -/
theorem sciApprox_isSome_exists (nonneg : Bool) (n : AzNat) (hn : n ≠ 0) (e : ℤ) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (hbig : p + n.size < e.natAbs) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (sciApprox nonneg n (AzInt.ofInt e) (w₀ * 2 ^ f)).1
      (sciApprox nonneg n (AzInt.ofInt e) (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hNr : (0 : ℝ) < (n.toNat : ℝ) := by
    have : 0 < n.toNat :=
      Nat.pos_of_ne_zero fun h => hn (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))
    exact_mod_cast this
  have hv0 : (if nonneg then 1 else -1) * (n.toNat : ℝ) * (10 : ℝ) ^ e ≠ 0 := by
    have h : (n.toNat : ℝ) * 10 ^ e ≠ 0 := (mul_pos hNr (by positivity)).ne'
    cases nonneg
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; exact neg_ne_zero.mpr h
    · simp only [↓reduceIte, one_mul]; exact h
  refine exists_isSome_of_not_mem_threshold p mode _ hv0
    (sci_not_mem_floatSet nonneg n hn e p hbig)
    (fun w => 8 * ((n.toNat : ℝ) * 10 ^ e) * (1 / 2 : ℝ) ^ w) ?_ 1 (fun w hw => ?_) w₀ hw₀
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (8 * ((n.toNat : ℝ) * 10 ^ e))
  · have h := sciApprox_spec nonneg n (AzInt.ofInt e) w (by omega)
    rw [AzInt.toInt_ofInt] at h
    exact h

end Azurite.AzBigExpFloat
