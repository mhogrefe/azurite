/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.OfSci
public import Azurite.AzRat.Equiv.FromSci

@[expose] public section

/-!
# Correctness of `ofSciRound`

`ofSciRound_eq`: `± n · 10^e`, with an exponent of any size, is correctly rounded in every
mode, with the exact comparison, and without fuel.  `ofSciRound_eq_ofAzRatRound` states it
against the exact rational (also for `p = 0`).  Used by the parser (`Equiv/OfString.lean`) and
by the round-trip test of the decimal writer (`Equiv/ToString.lean`).
-/

namespace Azurite.AzBigExpFloat

/-- The value of `AzRat.ofSciParts` in base `10`, as a real. -/
theorem toRat_ofSciParts_ten (nonneg : Bool) (n : AzNat) (e : ℤ) :
    ((AzRat.toRat (AzRat.ofSciParts 10 nonneg n e) : ℚ) : ℝ)
      = (if nonneg then 1 else -1) * (n.toNat : ℝ) * (10 : ℝ) ^ e := by
  rw [AzRat.toRat_ofSciParts 10 (by decide), show (10 : UInt64).toNat = 10 from rfl]
  cases nonneg <;> simp

/-- **`± n · 10^e` with an exponent of any size is correctly rounded.** -/
theorem ofSciRound_eq (nonneg : Bool) (n : AzNat) (e : Int) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    ofSciRound nonneg n e p mode
      = roundVal p mode (some ((((if nonneg then 1 else -1) * n.toNat * (10 : ℝ) ^ e : ℝ)) :
          EReal)) := by
  unfold ofSciRound
  rw [dite_eq_right (NeZero.ne p)]
  by_cases hn : n = 0
  · rw [dite_eq_left hn, hn, AzNat.toNat_zero]
    simp
  rw [dite_eq_right hn]
  by_cases hbig : sciExactExponent n p < e.natAbs
  · rw [dite_eq_left hbig]
    refine zivLoopCertified_eq_threshold' p mode _ _
      (sci_not_mem_floatSet nonneg n hn e p (lt_of_le_of_lt (le_max_left _ _) hbig))
      (p + zivGuardBits) (by unfold zivGuardBits; omega) (fun w hw => ?_) _
    obtain ⟨lv, hv, hl, hh, h₁, h₂, -⟩ :=
      sciApprox_spec nonneg n (AzInt.ofInt e) w (by unfold zivGuardBits at hw; omega)
    rw [AzInt.toInt_ofInt] at h₁ h₂
    exact ⟨lv, hv, hl, hh, h₁, h₂⟩
  · rw [dite_eq_right hbig, ofAzRatRound_eq_roundVal, toRat_ofSciParts_ten]

/-- `ofSciRound` is the rounding of the exact rational, which it forms only for a small
exponent. -/
theorem ofSciRound_eq_ofAzRatRound (nonneg : Bool) (n : AzNat) (e : Int) (p : ℕ)
    (mode : RoundingMode) :
    ofSciRound nonneg n e p mode = ofAzRatRound (AzRat.ofSciParts 10 nonneg n e) p mode := by
  by_cases hp : p = 0
  · unfold ofSciRound ofAzRatRound
    rw [dite_eq_left hp, ite_eq_left hp]
  · have : NeZero p := ⟨hp⟩
    rw [ofSciRound_eq, ofAzRatRound_eq_roundVal, toRat_ofSciParts_ten]

end Azurite.AzBigExpFloat
