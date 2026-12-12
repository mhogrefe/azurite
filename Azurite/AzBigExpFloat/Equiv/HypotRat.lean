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
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hfar),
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
