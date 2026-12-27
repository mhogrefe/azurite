/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Cis
public import Azurite.AzComplexFloat.Equiv.Arith
public import Azurite.AzComplexBigExpFloat.Equiv.Cis
public import Azurite.AzFloat.Trig

@[expose] public section

/-!
# Correctness of `e^(iθ)` for rational angles, multiples of `π`, and angles with a period, as an `AzComplexFloat`

`cisRatPrecRound_eq_roundC` and the same for the other functions of `Cis.lean`; `…_eq_pair`: the parts are the real functions
for `AzFloat`, for all operands.
-/

namespace Azurite.AzComplexFloat

/-- **The parts of `cisRatPrecRound`** are the real functions for `AzFloat`. -/
theorem cisRatPrecRound_eq_pair (q : AzRat) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisRatPrecRound q pRe pIm mRe mIm
    = pair (AzFloat.cosRatPrecRound q pRe mRe) (AzFloat.sinRatPrecRound q pIm mIm) := by
  rw [cisRatPrecRound, AzComplexBigExpFloat.cisRatPrecRound_eq_pair]
  rfl

/-- **`e^(iq)` is correctly rounded** and fitted, for a rational `q`. -/
theorem cisRatPrecRound_eq_roundC (q : AzRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisRatPrecRound q pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp (((q.toRat : ℝ) : ℝ) * Complex.I))) pRe pIm mRe mIm true
        q.sign := by
  rw [cisRatPrecRound, AzComplexBigExpFloat.cisRatPrecRound_eq_roundC q pRe pIm mRe mIm]

/-- **The parts of `cisPiPrecRound`** are the real functions for `AzFloat`. -/
theorem cisPiPrecRound_eq_pair (x : AzFloat) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisPiPrecRound x pRe pIm mRe mIm
    = pair (AzFloat.cosPiPrecRound x pRe mRe) (AzFloat.sinPiPrecRound x pIm mIm) := by
  rw [cisPiPrecRound, AzComplexBigExpFloat.cisPiPrecRound_eq_pair]
  rfl

/-- **`e^(iπx)` is correctly rounded** and fitted, for a float `x`. -/
theorem cisPiPrecRound_eq_roundC {x : AzFloat} (hx : x.big.isFinite = true) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisPiPrecRound x pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp ((Real.pi * AzBigExpFloat.fval x.big : ℝ) * Complex.I))) pRe pIm mRe mIm true
        x.signBit := by
  rw [cisPiPrecRound, AzComplexBigExpFloat.cisPiPrecRound_eq_roundC hx pRe pIm mRe mIm]

/-- **The parts of `cisPiRatPrecRound`** are the real functions for `AzFloat`. -/
theorem cisPiRatPrecRound_eq_pair (q : AzRat) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisPiRatPrecRound q pRe pIm mRe mIm
    = pair (AzFloat.cosPiRatPrecRound q pRe mRe) (AzFloat.sinPiRatPrecRound q pIm mIm) := by
  rw [cisPiRatPrecRound, AzComplexBigExpFloat.cisPiRatPrecRound_eq_pair]
  rfl

/-- **`e^(iπq)` is correctly rounded** and fitted, for a rational `q`. -/
theorem cisPiRatPrecRound_eq_roundC (q : AzRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisPiRatPrecRound q pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp ((Real.pi * (q.toRat : ℝ) : ℝ) * Complex.I))) pRe pIm mRe mIm true
        q.sign := by
  rw [cisPiRatPrecRound, AzComplexBigExpFloat.cisPiRatPrecRound_eq_roundC q pRe pIm mRe mIm]

/-- **The parts of `cisWithPeriodPrecRound`** are the real functions for `AzFloat`. -/
theorem cisWithPeriodPrecRound_eq_pair (x : AzFloat) (u : UInt64) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisWithPeriodPrecRound x u pRe pIm mRe mIm
    = pair (AzFloat.cosWithPeriodPrecRound x u pRe mRe) (AzFloat.sinWithPeriodPrecRound x u pIm mIm) := by
  rw [cisWithPeriodPrecRound, AzComplexBigExpFloat.cisWithPeriodPrecRound_eq_pair]
  rfl

/-- **`e^(2πix/u)` is correctly rounded** and fitted, for a float `x`. -/
theorem cisWithPeriodPrecRound_eq_roundC {x : AzFloat} {u : UInt64} (hx : x.big.isFinite = true) (hu : u.toNat ≠ 0) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisWithPeriodPrecRound x u pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp ((2 * Real.pi * AzBigExpFloat.fval x.big / u.toNat : ℝ) * Complex.I))) pRe pIm mRe mIm true
        x.signBit := by
  rw [cisWithPeriodPrecRound, AzComplexBigExpFloat.cisWithPeriodPrecRound_eq_roundC hx hu pRe pIm mRe mIm]

/-- **The parts of `cisRatWithPeriodPrecRound`** are the real functions for `AzFloat`. -/
theorem cisRatWithPeriodPrecRound_eq_pair (q : AzRat) (u : UInt64) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisRatWithPeriodPrecRound q u pRe pIm mRe mIm
    = pair (AzFloat.cosRatWithPeriodPrecRound q u pRe mRe) (AzFloat.sinRatWithPeriodPrecRound q u pIm mIm) := by
  rw [cisRatWithPeriodPrecRound, AzComplexBigExpFloat.cisRatWithPeriodPrecRound_eq_pair]
  rfl

/-- **`e^(2πiq/u)` is correctly rounded** and fitted, for a rational `q`. -/
theorem cisRatWithPeriodPrecRound_eq_roundC (q : AzRat) {u : UInt64} (hu : u.toNat ≠ 0) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisRatWithPeriodPrecRound q u pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp ((2 * Real.pi * (q.toRat : ℝ) / u.toNat : ℝ) * Complex.I))) pRe pIm mRe mIm true
        q.sign := by
  rw [cisRatWithPeriodPrecRound, AzComplexBigExpFloat.cisRatWithPeriodPrecRound_eq_roundC q hu pRe pIm mRe mIm]

end Azurite.AzComplexFloat
