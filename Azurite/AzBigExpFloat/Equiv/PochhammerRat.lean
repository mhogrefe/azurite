/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PochhammerRat
public import Azurite.AzBigExpFloat.Equiv.PochhammerRatCertificate
public import Azurite.AzBigExpFloat.Equiv.PochhammerRatCertificate
import all Init.Data.Nat.Power2.Basic

@[expose] public section

/-!
# Equivalence: Pochhammer's symbol of a rational

`pochhammerRatPrecRound_eq`: `pochhammerRatPrecRound q n p mode` is the correct rounding of
`Spec.pochhammer n q` (`Equiv/Pochhammer.lean`).  The steps: `pochRatHasZero_spec`,
`pochRatSplit_le`, `pochRatCore_spec`, `toVal_dyadicFloat`.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-- A denominator that is a power of two. -/
theorem den_eq_of_not_special {q : AzRat} (h : ¬ pochRatSpecial q = true) :
    q.den.toNat = 2 ^ (q.den.size - 1) := by
  have h1 : q.den.isPowerOfTwo = true := by simpa [pochRatSpecial] using h
  obtain ⟨k, hk⟩ := (AzNat.isPowerOfTwo_iff _).mp h1
  rw [← AzNat.size_toNat, hk, Nat.size_pow, Nat.add_sub_cancel]

/-- `dyadicFloat q` has the value of `q`. -/
theorem toVal_dyadicFloat {q : AzRat} (h : ¬ pochRatSpecial q = true) :
    (dyadicFloat q).toVal = some ((((AzRat.toRat q : ℚ) : ℝ) : ℝ) : EReal) := by
  unfold dyadicFloat
  rw [toVal_shiftLeft_of_toVal (toVal_ofAzInt _), AzInt.toInt_ofInt, zpow_neg, zpow_natCast,
    ← mkNorm_div_den_eq q, AzRat.toInt_toAzInt', den_eq_of_not_special h, div_eq_mul_inv]
  push_cast
  rfl

/-- **Pochhammer's symbol of a rational is correctly rounded**, at every fuel. -/
theorem pochhammerRatPrecRoundFuel_eq (fuel : ℕ) (q : AzRat) (n p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    pochhammerRatPrecRoundFuel fuel q n p mode
      = roundVal p mode (Spec.pochhammer n (((AzRat.toRat q : ℚ) : ℝ) : EReal)) := by
  have hp := NeZero.ne p
  unfold pochhammerRatPrecRoundFuel
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_right hp, hn, Spec.pochhammer_zero,
      setPrecRound_eq_roundVal toVal_one', EReal.coe_one]
  rw [ite_eq_right hn, Spec.pochhammer_coe hn]
  by_cases hz : pochRatHasZero q n = true
  · rw [ite_eq_left hz, pochRatHasZero_spec hz, EReal.coe_zero, roundVal_zero]
  rw [ite_eq_right hz, ite_eq_right hp]
  have hquot := pochIntQuot_eq (by rw [AzRat.toInt_toAzInt']; exact_mod_cast den_pos_real q)
    (mkNorm_div_den_eq q) n p mode
  split
  · next r hr =>
    unfold pochRatExact? at hr
    split_ifs at hr
    rw [Option.some.injEq] at hr
    subst hr
    exact hquot
  · by_cases hc : pochRatSpecial q = true
    · rw [ite_eq_left hc]
      exact nanOrElse_eq (zivLoop_eq_or_nan_of_not_boundary p mode _
        (not_mem_floatSet_of_not_isDyadic p (not_isDyadic_pochRat hc hn)) 64
        (fun w hw => (gammaApproxOf_valid_or_none
          (fun _ _ hcw => pochRatCore_spec q hw hcw) w p mode).imp_left
            fun ⟨lv, hv', h1, h2, h3, h4, _⟩ => ⟨lv, hv', h1, h2, h3, h4⟩) _ _
        (le_max_left _ _)) hquot
    · rw [ite_eq_right hc]
      exact pochRealFuel_eq fuel (toVal_dyadicFloat hc) n p mode

/-- **Pochhammer's symbol of a rational is correctly rounded.** -/
theorem pochhammerRatPrecRound_eq (q : AzRat) (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    pochhammerRatPrecRound q n p mode
      = roundVal p mode (Spec.pochhammer n (((AzRat.toRat q : ℚ) : ℝ) : EReal)) :=
  pochhammerRatPrecRoundFuel_eq (gammaFuel p) q n p mode

/-- A specification with more arguments known to have non-dyadic values: those where the
function is correct at every fuel. -/
theorem ZivSpec.withN {α : Type*} {val : α → Option EReal}
    {f : ℕ → α → ℕ → RoundingMode → AzBigExpFloat × Ordering} {D N : Set α}
    (h : ZivSpec val f D ∅) (hN : ∀ x ∈ N, ∃ v : ℝ, val x = some (v : EReal) ∧ ¬ IsDyadic v)
    (hcorr : ∀ x ∈ N, ∀ (fuel : ℕ) (p : ℕ) [NeZero p] (mode : RoundingMode),
      f fuel x p mode = roundVal p mode (val x)) : ZivSpec val f D N where
  sound := h.sound
  complete := h.complete
  dyadic := h.dyadic
  nondyadic := hN
  correct := fun x hx fuel p _ mode => by
    rcases hx with hx | hx
    · exact h.correct x (Or.inl hx) fuel p mode
    · exact hcorr x hx fuel p mode

/-- **The specification of Pochhammer's symbol of a rational** (`ZivSpec`): correct at every
fuel; the value is dyadic for `n = 0` and where the denominator of `q` is a power of two, and
not dyadic elsewhere. -/
theorem pochhammerRatPrecRoundFuel_zivSpec :
    ZivSpec (fun qn : AzRat × ℕ =>
        Spec.pochhammer qn.2 ((((AzRat.toRat qn.1 : ℚ) : ℝ) : ℝ) : EReal))
      (fun fuel qn p mode => pochhammerRatPrecRoundFuel fuel qn.1 qn.2 p mode)
      {qn | qn.2 = 0 ∨ pochRatSpecial qn.1 = false}
      {qn | qn.2 ≠ 0 ∧ pochRatSpecial qn.1 = true} where
  sound := fun fuel qn p _ mode => Or.inl (pochhammerRatPrecRoundFuel_eq fuel qn.1 qn.2 p mode)
  complete := fun qn p _ mode _ =>
    ⟨0, fun fuel _ => pochhammerRatPrecRoundFuel_eq fuel qn.1 qn.2 p mode⟩
  dyadic := fun qn hqn v hv => by
    by_cases hn : qn.2 = 0
    · rw [hn, Spec.pochhammer_zero, Option.some.injEq] at hv
      have : v = 1 := by exact_mod_cast hv.symm
      rw [this]
      exact isDyadic_one
    · rw [Spec.pochhammer_coe hn, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
      have hs : ¬ pochRatSpecial qn.1 = true := by rw [hqn.resolve_left hn]; simp
      rw [← hv]
      exact isDyadic_prod_range
        (fun j => (isDyadic_of_toVal (toVal_dyadicFloat hs)).add (isDyadic_natCast j)) _
  nondyadic := fun _ hqn => ⟨_, Spec.pochhammer_coe hqn.1 _, not_isDyadic_pochRat hqn.2 hqn.1⟩
  correct := fun qn _ fuel p _ mode => pochhammerRatPrecRoundFuel_eq fuel qn.1 qn.2 p mode

end Azurite.AzBigExpFloat
