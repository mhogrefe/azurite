/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Cis
public import Azurite.AzComplexBigExpFloat.Equiv.Arith
public import Azurite.AzBigExpFloat.Equiv.SinCosRat
public import Azurite.AzBigExpFloat.Equiv.CosRat
public import Azurite.AzBigExpFloat.Equiv.SinRat
public import Azurite.AzBigExpFloat.Equiv.SinCosPi
public import Azurite.AzBigExpFloat.Equiv.CosPi
public import Azurite.AzBigExpFloat.Equiv.SinPi
public import Azurite.AzBigExpFloat.Equiv.SinCosWithPeriod
public import Azurite.AzBigExpFloat.Equiv.CosWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinCosRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.CosRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinRatWithPeriod

@[expose] public section

/-!
# Correct rounding of `e^(iθ)` for rational angles, multiples of `π`, and angles with a period

`cisRatPrecRound_eq_roundC` and the same for the other functions of `Cis.lean`: the results are `Complex.exp (θ i)` with the two
parts correctly rounded, independently.  `…_eq_pair`: the parts are the real functions, for all operands.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

theorem cisRatPrecRound_eq_pair (q : AzRat) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisRatPrecRound q pRe pIm mRe mIm
    = pair (AzBigExpFloat.cosRatPrecRound q pRe mRe) (AzBigExpFloat.sinRatPrecRound q pIm mIm) := by
  unfold cisRatPrecRound
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [sinCosRatPrecRound_eq]
  · rfl

/-- **`e^(iq)` is correctly rounded** for a rational `q`. -/
theorem cisRatPrecRound_eq_roundC (q : AzRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisRatPrecRound q pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.exp (((q.toRat : ℝ) : ℝ) * Complex.I)) := by
  rw [cisRatPrecRound_eq_pair, cosRatPrecRound_eq, sinRatPrecRound_eq, Spec.cos_coe, Spec.sin_coe, roundC_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cisPiPrecRound_eq_pair (x : AzBigExpFloat) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisPiPrecRound x pRe pIm mRe mIm
    = pair (AzBigExpFloat.cosPiPrecRound x pRe mRe) (AzBigExpFloat.sinPiPrecRound x pIm mIm) := by
  unfold cisPiPrecRound
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [sinCosPiPrecRound_eq]
  · rfl

/-- **`e^(iπx)` is correctly rounded** for a float `x`. -/
theorem cisPiPrecRound_eq_roundC {x : AzBigExpFloat} (hx : x.isFinite = true) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisPiPrecRound x pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.exp ((Real.pi * fval x : ℝ) * Complex.I)) := by
  rw [cisPiPrecRound_eq_pair, cosPiPrecRound_eq_liftVal, sinPiPrecRound_eq_liftVal, liftVal, liftVal, toVal_of_isFinite hx, Option.bind_some, Option.bind_some, Spec.cosPi_coe, Spec.sinPi_coe, roundC_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cisPiRatPrecRound_eq_pair (q : AzRat) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisPiRatPrecRound q pRe pIm mRe mIm
    = pair (AzBigExpFloat.cosPiRatPrecRound q pRe mRe) (AzBigExpFloat.sinPiRatPrecRound q pIm mIm) := by
  unfold cisPiRatPrecRound
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [sinCosPiRatPrecRound_eq]
  · rfl

/-- **`e^(iπq)` is correctly rounded** for a rational `q`. -/
theorem cisPiRatPrecRound_eq_roundC (q : AzRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisPiRatPrecRound q pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.exp ((Real.pi * (q.toRat : ℝ) : ℝ) * Complex.I)) := by
  rw [cisPiRatPrecRound_eq_pair, cosPiRatPrecRound_eq, sinPiRatPrecRound_eq, Spec.cosPi_coe, Spec.sinPi_coe, roundC_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cisWithPeriodPrecRound_eq_pair (x : AzBigExpFloat) (u : UInt64) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisWithPeriodPrecRound x u pRe pIm mRe mIm
    = pair (AzBigExpFloat.cosWithPeriodPrecRound x u pRe mRe) (AzBigExpFloat.sinWithPeriodPrecRound x u pIm mIm) := by
  unfold cisWithPeriodPrecRound
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [sinCosWithPeriodPrecRound_eq]
  · rfl

/-- **`e^(2πix/u)` is correctly rounded** for a float `x`. -/
theorem cisWithPeriodPrecRound_eq_roundC {x : AzBigExpFloat} {u : UInt64} (hx : x.isFinite = true) (hu : u.toNat ≠ 0) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisWithPeriodPrecRound x u pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.exp ((2 * Real.pi * fval x / u.toNat : ℝ) * Complex.I)) := by
  rw [cisWithPeriodPrecRound_eq_pair, cosWithPeriodPrecRound_eq, sinWithPeriodPrecRound_eq, toVal_of_isFinite hx, Option.bind_some, Option.bind_some, Spec.cosWithPeriod_coe _ hu, Spec.sinWithPeriod_coe _ hu, roundC_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cisRatWithPeriodPrecRound_eq_pair (q : AzRat) (u : UInt64) (pRe pIm : ℕ) (mRe mIm : RoundingMode) : cisRatWithPeriodPrecRound q u pRe pIm mRe mIm
    = pair (AzBigExpFloat.cosRatWithPeriodPrecRound q u pRe mRe) (AzBigExpFloat.sinRatWithPeriodPrecRound q u pIm mIm) := by
  unfold cisRatWithPeriodPrecRound
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [sinCosRatWithPeriodPrecRound_eq]
  · rfl

/-- **`e^(2πiq/u)` is correctly rounded** for a rational `q`. -/
theorem cisRatWithPeriodPrecRound_eq_roundC (q : AzRat) {u : UInt64} (hu : u.toNat ≠ 0) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) : cisRatWithPeriodPrecRound q u pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.exp ((2 * Real.pi * (q.toRat : ℝ) / u.toNat : ℝ) * Complex.I)) := by
  rw [cisRatWithPeriodPrecRound_eq_pair, cosRatWithPeriodPrecRound_eq, sinRatWithPeriodPrecRound_eq, Spec.cosWithPeriod_coe _ hu, Spec.sinWithPeriod_coe _ hu, roundC_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Azurite.AzComplexBigExpFloat
