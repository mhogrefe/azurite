/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.CompoundRat
public import Azurite.AzBigExpFloat.Equiv.RatPow
public import Azurite.AzBigExpFloat.Equiv.Compound
public import Azurite.AzRat.Equiv.Add
public import Azurite.AzRat.Equiv.Order

@[expose] public section

/-!
# Correctness of the rational compound function

* `Spec.pow_some_intCast`: at an integer exponent the general power `Spec.pow` is the integer
  power `Spec.powInt`, for every real base.
* `compoundRatPrecRound_eq`: `compoundRatPrecRound q n` is the correctly rounded
  `Spec.compoundOpt n q`, the same specification as `compoundPrecRound`.
-/

namespace Azurite.AzBigExpFloat

/-- At an integer exponent `Spec.pow` is `Spec.powInt`. -/
theorem Spec.pow_some_intCast (r : ℝ) (n : ℤ) :
    Spec.pow (some (r : EReal)) (some ((n : ℝ) : EReal)) = Spec.powInt n (r : EReal) := by
  rw [Spec.powInt_coe]
  by_cases hn : n = 0
  · subst hn
    simp [Spec.pow_some_zero]
  by_cases h1 : r = 1
  · subst h1
    rw [EReal.coe_one, Spec.pow_one_left, ite_eq_right hn,
      ite_eq_right (fun h => one_ne_zero h.1), one_zpow, EReal.coe_one]
  have hn' : ((n : ℝ) : EReal) ≠ 0 := by exact_mod_cast hn
  have h1' : (r : EReal) ≠ 1 := by exact_mod_cast h1
  rw [Spec.pow_some_some hn' h1', ite_eq_right hn]
  unfold Spec.powVal
  rw [ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _),
    ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _)]
  by_cases h0 : r = 0
  · subst h0
    rw [EReal.coe_zero, ite_eq_left rfl]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · rw [ite_eq_right (by exact_mod_cast (show ¬ (0 : ℝ) < n by exact_mod_cast hlt.not_gt)),
        ite_eq_left ⟨rfl, hlt⟩]
    · rw [ite_eq_left (by exact_mod_cast (show (0 : ℝ) < n by exact_mod_cast hgt)),
        ite_eq_right (fun h => hgt.not_gt h.2), zero_zpow n hn, EReal.coe_zero]
  · rw [ite_eq_right (by exact_mod_cast h0), ite_eq_left (Or.inr ⟨n, rfl⟩),
      ite_eq_right (fun h => h0 h.1), EReal.toReal_coe, EReal.toReal_coe, Real.rpow_intCast]

/-- **`compoundRatPrecRound` is the correctly rounded `(1 + q)^n`.** -/
theorem compoundRatPrecRound_eq (q : AzRat) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    compoundRatPrecRound q n p mode
      = roundVal p mode (Spec.compoundOpt n.toInt (some ((AzRat.toRat q : ℝ) : EReal))) := by
  have hr : ((AzRat.toRat (q + 1) : ℚ) : ℝ) = (AzRat.toRat q : ℝ) + 1 := by
    rw [AzRat.toRat_add, AzRat.toRat_one]; push_cast; ring
  unfold compoundRatPrecRound
  simp only [Spec.compoundOpt]
  by_cases h : q + 1 < 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have h' : ((AzRat.toRat q : ℝ) : EReal) < -1 := by
      have := (AzRat.lt_iff_toRat_lt _ _).mp h
      rw [AzRat.toRat_add, AzRat.toRat_one, AzRat.toRat_zero] at this
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      have : (AzRat.toRat q : ℝ) < -1 := by exact_mod_cast (by linarith : AzRat.toRat q < -1)
      exact this
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), roundVal_none]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have h' : ¬ ((AzRat.toRat q : ℝ) : EReal) < -1 := by
      have := (AzRat.lt_iff_toRat_lt _ _).not.mp h
      rw [AzRat.toRat_add, AzRat.toRat_one, AzRat.toRat_zero] at this
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      have : ¬ (AzRat.toRat q : ℝ) < -1 := by
        intro hc
        exact this (by exact_mod_cast (by linarith : (AzRat.toRat q : ℝ) + 1 < 0))
      exact this
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ratPowLimPrecRound_eq, toVal_ofAzInt,
      hr, Spec.pow_some_intCast, ← EReal.coe_one, ← EReal.coe_add]

end Azurite.AzBigExpFloat
