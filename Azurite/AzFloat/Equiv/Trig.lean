/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Trig
public import Azurite.AzFloat.Equiv.Elementary
public import Azurite.AzBigExpFloat.Equiv.Acos
public import Azurite.AzBigExpFloat.Equiv.AcosPi
public import Azurite.AzBigExpFloat.Equiv.AcosRat
public import Azurite.AzBigExpFloat.Equiv.AcosRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.AcosWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Acot
public import Azurite.AzBigExpFloat.Equiv.AcotPi
public import Azurite.AzBigExpFloat.Equiv.AcotRat
public import Azurite.AzBigExpFloat.Equiv.AcotWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Acsc
public import Azurite.AzBigExpFloat.Equiv.AcscPi
public import Azurite.AzBigExpFloat.Equiv.AcscRat
public import Azurite.AzBigExpFloat.Equiv.AcscWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Asec
public import Azurite.AzBigExpFloat.Equiv.AsecPi
public import Azurite.AzBigExpFloat.Equiv.AsecRat
public import Azurite.AzBigExpFloat.Equiv.AsecWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Asin
public import Azurite.AzBigExpFloat.Equiv.AsinPi
public import Azurite.AzBigExpFloat.Equiv.AsinRat
public import Azurite.AzBigExpFloat.Equiv.AsinRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.AsinWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Atan
public import Azurite.AzBigExpFloat.Equiv.Atan2
public import Azurite.AzBigExpFloat.Equiv.Atan2Pi
public import Azurite.AzBigExpFloat.Equiv.Atan2Rat
public import Azurite.AzBigExpFloat.Equiv.Atan2RatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Atan2WithPeriod
public import Azurite.AzBigExpFloat.Equiv.AtanPi
public import Azurite.AzBigExpFloat.Equiv.AtanRat
public import Azurite.AzBigExpFloat.Equiv.AtanRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.AtanWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Cos
public import Azurite.AzBigExpFloat.Equiv.CosPi
public import Azurite.AzBigExpFloat.Equiv.CosRat
public import Azurite.AzBigExpFloat.Equiv.CosRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.CosWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Cot
public import Azurite.AzBigExpFloat.Equiv.Csc
public import Azurite.AzBigExpFloat.Equiv.Sec
public import Azurite.AzBigExpFloat.Equiv.SecWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Sin
public import Azurite.AzBigExpFloat.Equiv.SinCos
public import Azurite.AzBigExpFloat.Equiv.SinCosPi
public import Azurite.AzBigExpFloat.Equiv.SinCosRat
public import Azurite.AzBigExpFloat.Equiv.SinCosRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinCosWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinPi
public import Azurite.AzBigExpFloat.Equiv.SinRat
public import Azurite.AzBigExpFloat.Equiv.SinRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.SinWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Tan
public import Azurite.AzBigExpFloat.Equiv.TanPi
public import Azurite.AzBigExpFloat.Equiv.TanRat
public import Azurite.AzBigExpFloat.Equiv.TanRatWithPeriod
public import Azurite.AzBigExpFloat.Equiv.TanWithPeriod

@[expose] public section

/-!
# Correctness of the trigonometric functions on `AzFloat`

Each function is `fitRange` (or `fitRangeL`, whose zero sign is computed lazily) of its correctly
rounded `AzBigExpFloat` value, so `toVal_fitRange_finite` and `tag_fitRange_roundVal` give its
value and `Ordering`. At `−0`, `csc`, `cot`, `acot` (and their variants) and `atan2` (in `y`) are
the reflection of their value at `+0`; `sinCos` is the pair of `sin` and `cos`.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem acosPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acosPrecRound x p mode
      = fitRange (liftVal Spec.acos x.big p mode) p mode true := by
  rw [acosPrecRound, AzBigExpFloat.acosPrecRound_eq_liftVal]

theorem acosPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acosPiPrecRound x p mode
      = fitRange (liftVal Spec.acosPi x.big p mode) p mode true := by
  rw [acosPiPrecRound, AzBigExpFloat.acosPiPrecRound_eq_liftVal]

theorem acosPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acosPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acosPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [acosPiRatPrecRound, AzBigExpFloat.acosPiRatPrecRound_eq]

theorem acosRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acosRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acos (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [acosRatPrecRound, AzBigExpFloat.acosRatPrecRound_eq]

theorem acosRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    acosRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.acosWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode true := by
  rw [acosRatWithPeriodPrecRound, AzBigExpFloat.acosRatWithPeriodPrecRound_eq]

theorem acosWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    acosWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.acosWithPeriod a u.toNat))
          p mode true := by
  rw [acosWithPeriodPrecRound, AzBigExpFloat.acosWithPeriodPrecRound_eq]

theorem acotPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    acotPrecRound x p mode
      = fitRange (liftVal Spec.acot x.big p mode) p mode x.signBit := by
  simp only [acotPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.acotPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem acotPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    acotPrecRound x p mode
      = reflectNeg (acotPrecRound posZero p) mode := by
  rw [acotPrecRound, hx]
  rfl

theorem acotPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    acotPiPrecRound x p mode
      = fitRange (liftVal Spec.acotPi x.big p mode) p mode x.signBit := by
  simp only [acotPiPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.acotPiPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem acotPiPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    acotPiPrecRound x p mode
      = reflectNeg (acotPiPrecRound posZero p) mode := by
  rw [acotPiPrecRound, hx]
  rfl

theorem acotPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acotPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acotPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [acotPiRatPrecRound, AzBigExpFloat.acotPiRatPrecRound_eq]

theorem acotRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acotRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acot (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [acotRatPrecRound, AzBigExpFloat.acotRatPrecRound_eq]

theorem acotRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    acotRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.acotWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode q.sign := by
  rw [acotRatWithPeriodPrecRound, AzBigExpFloat.acotRatWithPeriodPrecRound_eq]

theorem acotWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (hx : x.negZero = false) :
    acotWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.acotWithPeriod a u.toNat))
          p mode x.signBit := by
  simp only [acotWithPeriodPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.acotWithPeriodPrecRound_eq]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem acotWithPeriodPrecRound_of_negZero (x : AzFloat) (u : UInt64)  (p : ℕ)
    (mode : RoundingMode) (hx : x.negZero = true) :
    acotWithPeriodPrecRound x u p mode
      = reflectNeg (acotWithPeriodPrecRound posZero u p) mode := by
  rw [acotWithPeriodPrecRound, hx]
  rfl

theorem acscPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acscPrecRound x p mode
      = fitRange (liftVal Spec.acsc x.big p mode) p mode x.signBit := by
  rw [acscPrecRound, AzBigExpFloat.acscPrecRound_eq_liftVal]

theorem acscPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acscPiPrecRound x p mode
      = fitRange (liftVal Spec.acscPi x.big p mode) p mode x.signBit := by
  rw [acscPiPrecRound, AzBigExpFloat.acscPiPrecRound_eq_liftVal]

theorem acscPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acscPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acscPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [acscPiRatPrecRound, AzBigExpFloat.acscPiRatPrecRound_eq]

theorem acscRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acscRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acsc (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [acscRatPrecRound, AzBigExpFloat.acscRatPrecRound_eq]

theorem acscRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    acscRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.acscWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode q.sign := by
  rw [acscRatWithPeriodPrecRound, AzBigExpFloat.acscRatWithPeriodPrecRound_eq]

theorem acscWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    acscWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.acscWithPeriod a u.toNat))
          p mode x.signBit := by
  rw [acscWithPeriodPrecRound, AzBigExpFloat.acscWithPeriodPrecRound_eq]

theorem asecPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asecPrecRound x p mode
      = fitRange (liftVal Spec.asec x.big p mode) p mode true := by
  rw [asecPrecRound, AzBigExpFloat.asecPrecRound_eq_liftVal]

theorem asecPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asecPiPrecRound x p mode
      = fitRange (liftVal Spec.asecPi x.big p mode) p mode true := by
  rw [asecPiPrecRound, AzBigExpFloat.asecPiPrecRound_eq_liftVal]

theorem asecPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asecPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.asecPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [asecPiRatPrecRound, AzBigExpFloat.asecPiRatPrecRound_eq]

theorem asecRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asecRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.asec (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [asecRatPrecRound, AzBigExpFloat.asecRatPrecRound_eq]

theorem asecRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    asecRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.asecWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode true := by
  rw [asecRatWithPeriodPrecRound, AzBigExpFloat.asecRatWithPeriodPrecRound_eq]

theorem asecWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    asecWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.asecWithPeriod a u.toNat))
          p mode true := by
  rw [asecWithPeriodPrecRound, AzBigExpFloat.asecWithPeriodPrecRound_eq]

theorem asinPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asinPrecRound x p mode
      = fitRange (liftVal Spec.asin x.big p mode) p mode x.signBit := by
  rw [asinPrecRound, AzBigExpFloat.asinPrecRound_eq_liftVal]

theorem asinPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asinPiPrecRound x p mode
      = fitRange (liftVal Spec.asinPi x.big p mode) p mode x.signBit := by
  rw [asinPiPrecRound, AzBigExpFloat.asinPiPrecRound_eq_liftVal]

theorem asinPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asinPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.asinPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [asinPiRatPrecRound, AzBigExpFloat.asinPiRatPrecRound_eq]

theorem asinRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asinRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.asin (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [asinRatPrecRound, AzBigExpFloat.asinRatPrecRound_eq]

theorem asinRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    asinRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.asinWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode q.sign := by
  rw [asinRatWithPeriodPrecRound, AzBigExpFloat.asinRatWithPeriodPrecRound_eq]

theorem asinWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    asinWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.asinWithPeriod a u.toNat))
          p mode x.signBit := by
  rw [asinWithPeriodPrecRound, AzBigExpFloat.asinWithPeriodPrecRound_eq]

theorem atanPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atanPrecRound x p mode
      = fitRange (liftVal Spec.atan x.big p mode) p mode x.signBit := by
  rw [atanPrecRound, AzBigExpFloat.atanPrecRound_eq_liftVal]

theorem atan2PiRatPrecRound_eq (y x : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atan2PiRatPrecRound y x p mode
      = fitRange (roundVal p mode (Spec.atan2Pi (((AzRat.toRat y : ℚ) : ℝ) : EReal)
          (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true := by
  rw [atan2PiRatPrecRound, AzBigExpFloat.atan2PiRatPrecRound_eq]

theorem atan2RatPrecRound_eq (y x : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atan2RatPrecRound y x p mode
      = fitRange (roundVal p mode (Spec.atan2 (((AzRat.toRat y : ℚ) : ℝ) : EReal)
          (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true := by
  rw [atan2RatPrecRound, AzBigExpFloat.atan2RatPrecRound_eq]

theorem atan2RatWithPeriodPrecRound_eq (y x : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    atan2RatWithPeriodPrecRound y x u p mode
      = fitRange (roundVal p mode (Spec.atan2WithPeriod (((AzRat.toRat y : ℚ) : ℝ) : EReal)
          (((AzRat.toRat x : ℚ) : ℝ) : EReal) u.toNat)) p mode y.sign := by
  rw [atan2RatWithPeriodPrecRound, AzBigExpFloat.atan2RatWithPeriodPrecRound_eq]

theorem atanPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atanPiPrecRound x p mode
      = fitRange (liftVal Spec.atanPi x.big p mode) p mode x.signBit := by
  rw [atanPiPrecRound, AzBigExpFloat.atanPiPrecRound_eq_liftVal]

theorem atanPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atanPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.atanPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [atanPiRatPrecRound, AzBigExpFloat.atanPiRatPrecRound_eq]

theorem atanRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atanRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.atan (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [atanRatPrecRound, AzBigExpFloat.atanRatPrecRound_eq]

theorem atanRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    atanRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.atanWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode q.sign := by
  rw [atanRatWithPeriodPrecRound, AzBigExpFloat.atanRatWithPeriodPrecRound_eq]

theorem atanWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    atanWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.atanWithPeriod a u.toNat))
          p mode x.signBit := by
  rw [atanWithPeriodPrecRound, AzBigExpFloat.atanWithPeriodPrecRound_eq]

theorem cosPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cosPrecRound x p mode
      = fitRange (liftVal Spec.cos x.big p mode) p mode true := by
  rw [cosPrecRound, AzBigExpFloat.cosPrecRound_eq_liftVal]

theorem cosPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cosPiPrecRound x p mode
      = fitRange (liftVal Spec.cosPi x.big p mode) p mode true := by
  rw [cosPiPrecRound, AzBigExpFloat.cosPiPrecRound_eq_liftVal]

theorem cosPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cosPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.cosPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [cosPiRatPrecRound, AzBigExpFloat.cosPiRatPrecRound_eq]

theorem cosRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cosRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.cos (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [cosRatPrecRound, AzBigExpFloat.cosRatPrecRound_eq]

theorem cosRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    cosRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.cosWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode true := by
  rw [cosRatWithPeriodPrecRound, AzBigExpFloat.cosRatWithPeriodPrecRound_eq]

theorem cosWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    cosWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.cosWithPeriod a u.toNat))
          p mode true := by
  rw [cosWithPeriodPrecRound, AzBigExpFloat.cosWithPeriodPrecRound_eq]

theorem cotPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    cotPrecRound x p mode
      = fitRange (liftVal Spec.cot x.big p mode) p mode true := by
  simp only [cotPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cotLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cotPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    cotPrecRound x p mode
      = reflectNeg (cotPrecRound posZero p) mode := by
  rw [cotPrecRound, hx]
  rfl

theorem cotRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cotRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.cot (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [cotRatPrecRound, AzBigExpFloat.cotRatLimPrecRound_eq]

theorem cotWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (hx : x.negZero = false) :
    cotWithPeriodPrecRound x u p mode
      = fitRangeL (roundVal p mode (x.big.toVal.bind fun a => Spec.cotWithPeriod a u.toNat))
          p mode (fun _ => cotZeroSign (scaleTurns (ratOf x) 4 u.toNat)) := by
  simp only [cotWithPeriodPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cotWithPeriodLimPrecRound_eq]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cotWithPeriodPrecRound_of_negZero (x : AzFloat) (u : UInt64)  (p : ℕ)
    (mode : RoundingMode) (hx : x.negZero = true) :
    cotWithPeriodPrecRound x u p mode
      = reflectNeg (cotWithPeriodPrecRound posZero u p) mode := by
  rw [cotWithPeriodPrecRound, hx]
  rfl

theorem cotRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    cotRatWithPeriodPrecRound q u p mode
      = fitRangeL (roundVal p mode (Spec.cotWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode (fun _ => cotZeroSign (scaleTurns q 4 u.toNat)) := by
  rw [cotRatWithPeriodPrecRound, AzBigExpFloat.cotRatWithPeriodLimPrecRound_eq]

theorem cotPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    cotPiPrecRound x p mode
      = fitRangeL (liftVal Spec.cotPi x.big p mode)
          p mode (fun _ => cotZeroSign (scaleTurns (ratOf x) 2 1)) := by
  simp only [cotPiPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cotPiLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cotPiPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    cotPiPrecRound x p mode
      = reflectNeg (cotPiPrecRound posZero p) mode := by
  rw [cotPiPrecRound, hx]
  rfl

theorem cotPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cotPiRatPrecRound q p mode
      = fitRangeL (roundVal p mode (Spec.cotPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode (fun _ => cotZeroSign (scaleTurns q 2 1)) := by
  rw [cotPiRatPrecRound, AzBigExpFloat.cotPiRatLimPrecRound_eq]

theorem cscPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    cscPrecRound x p mode
      = fitRange (liftVal Spec.csc x.big p mode) p mode true := by
  simp only [cscPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cscLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cscPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    cscPrecRound x p mode
      = reflectNeg (cscPrecRound posZero p) mode := by
  rw [cscPrecRound, hx]
  rfl

theorem cscRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cscRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.csc (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [cscRatPrecRound, AzBigExpFloat.cscRatLimPrecRound_eq]

theorem cscWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (hx : x.negZero = false) :
    cscWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.cscWithPeriod a u.toNat))
          p mode true := by
  simp only [cscWithPeriodPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cscWithPeriodLimPrecRound_eq]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cscWithPeriodPrecRound_of_negZero (x : AzFloat) (u : UInt64)  (p : ℕ)
    (mode : RoundingMode) (hx : x.negZero = true) :
    cscWithPeriodPrecRound x u p mode
      = reflectNeg (cscWithPeriodPrecRound posZero u p) mode := by
  rw [cscWithPeriodPrecRound, hx]
  rfl

theorem cscRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    cscRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.cscWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode true := by
  rw [cscRatWithPeriodPrecRound, AzBigExpFloat.cscRatWithPeriodLimPrecRound_eq]

theorem cscPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    cscPiPrecRound x p mode
      = fitRange (liftVal Spec.cscPi x.big p mode) p mode true := by
  simp only [cscPiPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cscPiLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cscPiPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    cscPiPrecRound x p mode
      = reflectNeg (cscPiPrecRound posZero p) mode := by
  rw [cscPiPrecRound, hx]
  rfl

theorem cscPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cscPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.cscPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [cscPiRatPrecRound, AzBigExpFloat.cscPiRatLimPrecRound_eq]

theorem secPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    secPrecRound x p mode
      = fitRange (liftVal Spec.sec x.big p mode) p mode true := by
  rw [secPrecRound, AzBigExpFloat.secPrecRound_eq_liftVal]

theorem secWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    secWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.secWithPeriod a u.toNat))
          p mode true := by
  rw [secWithPeriodPrecRound, AzBigExpFloat.secWithPeriodLimPrecRound_eq]

theorem secRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    secRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.secWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode true := by
  rw [secRatWithPeriodPrecRound, AzBigExpFloat.secRatWithPeriodLimPrecRound_eq]

theorem secRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    secRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.sec (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [secRatPrecRound, AzBigExpFloat.secRatPrecRound_eq]

theorem secPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    secPiPrecRound x p mode
      = fitRange (liftVal Spec.secPi x.big p mode) p mode true := by
  rw [secPiPrecRound, AzBigExpFloat.secPiLimPrecRound_eq_liftVal]

theorem secPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    secPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.secPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [secPiRatPrecRound, AzBigExpFloat.secPiRatLimPrecRound_eq]

theorem sinPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinPrecRound x p mode
      = fitRange (liftVal Spec.sin x.big p mode) p mode x.signBit := by
  rw [sinPrecRound, AzBigExpFloat.sinPrecRound_eq_liftVal]

theorem sinPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinPiPrecRound x p mode
      = fitRange (liftVal Spec.sinPi x.big p mode) p mode x.signBit := by
  rw [sinPiPrecRound, AzBigExpFloat.sinPiPrecRound_eq_liftVal]

theorem sinPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinPiRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.sinPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [sinPiRatPrecRound, AzBigExpFloat.sinPiRatPrecRound_eq]

theorem sinRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.sin (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [sinRatPrecRound, AzBigExpFloat.sinRatPrecRound_eq]

theorem sinRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    sinRatWithPeriodPrecRound q u p mode
      = fitRange (roundVal p mode (Spec.sinWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode q.sign := by
  rw [sinRatWithPeriodPrecRound, AzBigExpFloat.sinRatWithPeriodPrecRound_eq]

theorem sinWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    sinWithPeriodPrecRound x u p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.sinWithPeriod a u.toNat))
          p mode x.signBit := by
  rw [sinWithPeriodPrecRound, AzBigExpFloat.sinWithPeriodPrecRound_eq]

theorem tanPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanPrecRound x p mode
      = fitRange (liftVal Spec.tan x.big p mode) p mode x.signBit := by
  rw [tanPrecRound, AzBigExpFloat.tanPrecRound_eq_liftVal]

theorem tanPiPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanPiPrecRound x p mode
      = fitRangeL (liftVal Spec.tanPi x.big p mode)
          p mode (fun _ => tanZeroSign x.signBit (ratOf x)) := by
  rw [tanPiPrecRound, AzBigExpFloat.tanPiLimPrecRound_eq_liftVal]

theorem tanPiRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanPiRatPrecRound q p mode
      = fitRangeL (roundVal p mode (Spec.tanPi (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode (fun _ => tanZeroSign q.sign q) := by
  rw [tanPiRatPrecRound, AzBigExpFloat.tanPiRatLimPrecRound_eq]

theorem tanRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.tan (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [tanRatPrecRound, AzBigExpFloat.tanRatPrecRound_eq]

theorem tanRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    tanRatWithPeriodPrecRound q u p mode
      = fitRangeL (roundVal p mode (Spec.tanWithPeriod (((AzRat.toRat q : ℚ) : ℝ) : EReal)
          u.toNat)) p mode (fun _ => tanZeroSign q.sign (scaleTurns q 2 u.toNat)) := by
  rw [tanRatWithPeriodPrecRound, AzBigExpFloat.tanRatWithPeriodLimPrecRound_eq]

theorem tanWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    tanWithPeriodPrecRound x u p mode
      = fitRangeL (roundVal p mode (x.big.toVal.bind fun a => Spec.tanWithPeriod a u.toNat))
          p mode (fun _ => tanZeroSign x.signBit (scaleTurns (ratOf x) 2 u.toNat)) := by
  rw [tanWithPeriodPrecRound, AzBigExpFloat.tanWithPeriodLimPrecRound_eq]


/-! ### `atan2` -/

theorem atan2PrecRound_eq (y x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hy : y.negZero = false) (hyx : (y.isZero && x.negZero) = false) :
    atan2PrecRound y x p mode
      = fitRange (liftVal₂ Spec.atan2 y.big x.big p mode) p mode y.signBit := by
  simp only [atan2PrecRound, hy, hyx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.atan2PrecRound_eq_liftVal₂]

/-- `atan2(+0, −0)` is `atan2(+0, −1) = π`. -/
theorem atan2PrecRound_of_zero_negZero (y x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hy : y.negZero = false) (hyx : (y.isZero && x.negZero) = true) :
    atan2PrecRound y x p mode
      = fitRange (liftVal₂ Spec.atan2 .zero AzBigExpFloat.negOne p mode) p mode true := by
  simp only [atan2PrecRound, hy, hyx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.atan2PrecRound_eq_liftVal₂]

/-- `atan2(−0, x)` is the reflection of `atan2(+0, x)`. -/
theorem atan2PrecRound_of_negZero (y x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hy : y.negZero = true) :
    atan2PrecRound y x p mode = reflectNeg (atan2PrecRound posZero x p) mode := by
  rw [atan2PrecRound, hy]
  unfold reflectNeg atan2PrecRound
  cases hx : x.negZero <;> rfl

theorem atan2PiPrecRound_eq (y x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hy : y.negZero = false) (hyx : (y.isZero && x.negZero) = false) :
    atan2PiPrecRound y x p mode
      = fitRange (liftVal₂ Spec.atan2Pi y.big x.big p mode) p mode y.signBit := by
  simp only [atan2PiPrecRound, hy, hyx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.atan2PiPrecRound_eq_liftVal₂]

theorem atan2PiPrecRound_of_negZero (y x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hy : y.negZero = true) :
    atan2PiPrecRound y x p mode = reflectNeg (atan2PiPrecRound posZero x p) mode := by
  rw [atan2PiPrecRound, hy]
  unfold reflectNeg atan2PiPrecRound
  cases hx : x.negZero <;> rfl

theorem atan2WithPeriodPrecRound_eq (y x : AzFloat) (u : UInt64) (p : ℕ) [NeZero p]
    (mode : RoundingMode) (hy : y.negZero = false) (hyx : (y.isZero && x.negZero) = false) :
    atan2WithPeriodPrecRound y x u p mode
      = fitRange (roundVal p mode (y.big.toVal.bind fun a => x.big.toVal.bind fun b =>
          Spec.atan2WithPeriod a b u.toNat)) p mode y.signBit := by
  simp only [atan2WithPeriodPrecRound, hy, hyx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.atan2WithPeriodPrecRound_eq]

theorem atan2WithPeriodPrecRound_of_negZero (y x : AzFloat) (u : UInt64) (p : ℕ)
    (mode : RoundingMode) (hy : y.negZero = true) :
    atan2WithPeriodPrecRound y x u p mode
      = reflectNeg (atan2WithPeriodPrecRound posZero x u p) mode := by
  rw [atan2WithPeriodPrecRound, hy]
  unfold reflectNeg atan2WithPeriodPrecRound
  cases hx : x.negZero <;> rfl

/-! ### Sine and cosine together are the separate functions -/

theorem sinCosPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    sinCosPrecRound x p mode = (sinPrecRound x p mode, cosPrecRound x p mode) := by
  simp only [sinCosPrecRound, AzBigExpFloat.sinCosPrecRound_eq, sinPrecRound, cosPrecRound]

theorem sinCosPiPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    sinCosPiPrecRound x p mode = (sinPiPrecRound x p mode, cosPiPrecRound x p mode) := by
  simp only [sinCosPiPrecRound, AzBigExpFloat.sinCosPiPrecRound_eq, sinPiPrecRound,
    cosPiPrecRound]

theorem sinCosWithPeriodPrecRound_eq (x : AzFloat) (u : UInt64) (p : ℕ) (mode : RoundingMode) :
    sinCosWithPeriodPrecRound x u p mode
      = (sinWithPeriodPrecRound x u p mode, cosWithPeriodPrecRound x u p mode) := by
  simp only [sinCosWithPeriodPrecRound, AzBigExpFloat.sinCosWithPeriodPrecRound_eq,
    sinWithPeriodPrecRound, cosWithPeriodPrecRound]

theorem sinCosRatPrecRound_eq (q : AzRat) (p : ℕ) (mode : RoundingMode) :
    sinCosRatPrecRound q p mode = (sinRatPrecRound q p mode, cosRatPrecRound q p mode) := by
  simp only [sinCosRatPrecRound, AzBigExpFloat.sinCosRatPrecRound_eq, sinRatPrecRound,
    cosRatPrecRound]

theorem sinCosPiRatPrecRound_eq (q : AzRat) (p : ℕ) (mode : RoundingMode) :
    sinCosPiRatPrecRound q p mode = (sinPiRatPrecRound q p mode, cosPiRatPrecRound q p mode) := by
  simp only [sinCosPiRatPrecRound, AzBigExpFloat.sinCosPiRatPrecRound_eq, sinPiRatPrecRound,
    cosPiRatPrecRound]

theorem sinCosRatWithPeriodPrecRound_eq (q : AzRat) (u : UInt64) (p : ℕ) (mode : RoundingMode) :
    sinCosRatWithPeriodPrecRound q u p mode
      = (sinRatWithPeriodPrecRound q u p mode, cosRatWithPeriodPrecRound q u p mode) := by
  simp only [sinCosRatWithPeriodPrecRound, AzBigExpFloat.sinCosRatWithPeriodPrecRound_eq,
    sinRatWithPeriodPrecRound, cosRatWithPeriodPrecRound]

end Azurite.AzFloat
