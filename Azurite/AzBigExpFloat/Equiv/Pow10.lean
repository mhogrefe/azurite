/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Pow10
public import Azurite.AzBigExpFloat.Equiv.PowBase
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1Rat
public import Azurite.AzBigExpFloat.Equiv.PowBaseRat
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Equivalence: the base-`10` powers

The specifications of `pow10`, `pow10Rat`, `pow10M1` and `pow10M1Rat` are the base-`10`
instances of those of `powBase`, `powBaseRat`, `powBaseM1` and `powBaseM1Rat`: `Spec.powBase 10`
and `Spec.powBaseM1 10` (`(10 : UInt64).toNat = 10`).
-/

namespace Azurite.AzBigExpFloat

/-- **`10^x` is correctly rounded.** -/
theorem pow10PrecRound_eq_liftVal (x : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10PrecRound x p mode = liftVal (Spec.powBase 10) x p mode := by
  unfold pow10PrecRound
  rw [powBaseLimPrecRound_eq_liftVal 10 (by decide)]
  rfl

/-- **`10^q` is correctly rounded.** -/
theorem pow10RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10RatPrecRound q p mode
      = roundVal p mode (Spec.powBase 10 ((AzRat.toRat q : ℝ) : EReal)) := by
  unfold pow10RatPrecRound
  rw [powBaseRatLimPrecRound_eq]
  rfl

/-- **`10^x − 1` is correctly rounded.** -/
theorem pow10M1PrecRound_eq_liftVal (x : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10M1PrecRound x p mode = liftVal (Spec.powBaseM1 10) x p mode := by
  unfold pow10M1PrecRound
  rw [powBaseM1LimPrecRound_eq_liftVal 10 (by decide)]
  rfl

/-- **`10^q − 1` is correctly rounded.** -/
theorem pow10M1RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10M1RatPrecRound q p mode
      = roundVal p mode (Spec.powBaseM1 10 ((AzRat.toRat q : ℝ) : EReal)) := by
  unfold pow10M1RatPrecRound
  rw [powBaseM1RatLimPrecRound_eq]
  rfl

end Azurite.AzBigExpFloat
