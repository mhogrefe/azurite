/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzRat
import Azurite.AzBigExpFloat.Add
import Azurite.AzBigExpFloat.AddSubRat
import Azurite.AzBigExpFloat.DigammaRat
import Azurite.AzBigExpFloat.Div
import Azurite.AzBigExpFloat.DivRat
import Azurite.AzBigExpFloat.Mul
import Azurite.AzBigExpFloat.MulRat
import Azurite.AzBigExpFloat.PrimeConstant
import Azurite.AzBigExpFloat.ProuhetThueMorse
import Azurite.AzBigExpFloat.Rsqrt
import Azurite.AzBigExpFloat.Sqrt
import Azurite.AzBigExpFloat.Compare
import Azurite.AzBigExpFloat.Constants
import Azurite.AzBigExpFloat.Phi
import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.HexString
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.Sum
import Azurite.AzBigExpFloat.Product
import Azurite.AzBigExpFloat.ExpConstants
import Azurite.AzBigExpFloat.Ln2
import Azurite.AzBigExpFloat.GammaConstants
import Azurite.AzBigExpFloat.GlaisherKinkelin
import Azurite.AzBigExpFloat.Lemniscate
import Azurite.AzBigExpFloat.OmegaConstant
import Azurite.AzBigExpFloat.GaussConstant
import Azurite.AzBigExpFloat.PiConstants
import Azurite.AzBigExpFloat.Pi
import Azurite.AzBigExpFloat.Catalan
import Azurite.AzBigExpFloat.EulerGamma
import Azurite.AzBigExpFloat.GelfondSchneider
import Azurite.AzBigExpFloat.Ramanujan
import Azurite.AzBigExpFloat.Gelfond
import Azurite.AzBigExpFloat.Recip
import Azurite.AzBigExpFloat.AddMul
import Azurite.AzBigExpFloat.AddMulRat
import Azurite.AzBigExpFloat.MulAddMul
import Azurite.AzBigExpFloat.MulAddMulRat
import Azurite.AzBigExpFloat.RoundToInteger
import Azurite.AzBigExpFloat.Rem
import Azurite.AzBigExpFloat.SqrtRat
import Azurite.AzBigExpFloat.Agm
import Azurite.AzBigExpFloat.BetaFloatRat
import Azurite.AzBigExpFloat.BetaRat
import Azurite.AzBigExpFloat.LnBeta
import Azurite.AzBigExpFloat.Pochhammer
import Azurite.AzBigExpFloat.PochhammerRat
import Azurite.AzBigExpFloat.Factorial
import Azurite.AzBigExpFloat.FallingFactorial
import Azurite.AzBigExpFloat.GenPochhammer
import Azurite.AzBigExpFloat.GenPochhammerRat
import Azurite.AzBigExpFloat.Polygamma
import Azurite.AzBigExpFloat.PolygammaRat
import Azurite.AzBigExpFloat.BarnesG
import Azurite.AzBigExpFloat.BarnesGRat
import Azurite.AzBigExpFloat.LnBetaRat
import Azurite.AzBigExpFloat.Ln
import Azurite.AzBigExpFloat.LambertW
import Azurite.AzBigExpFloat.TreeT
import Azurite.AzBigExpFloat.Gd
import Azurite.AzBigExpFloat.GdRat
import Azurite.AzBigExpFloat.GdInv
import Azurite.AzBigExpFloat.GdInvRat
import Azurite.AzBigExpFloat.Gamma
import Azurite.AzBigExpFloat.GammaRat
import Azurite.AzBigExpFloat.LnGamma
import Azurite.AzBigExpFloat.LnGammaRat
import Azurite.AzBigExpFloat.WrightOmega
import Azurite.AzBigExpFloat.LnRat
import Azurite.AzBigExpFloat.LnP1
import Azurite.AzBigExpFloat.Log2
import Azurite.AzBigExpFloat.Log2Rat
import Azurite.AzBigExpFloat.Log2P1
import Azurite.AzBigExpFloat.Log10
import Azurite.AzBigExpFloat.LogBasePow2
import Azurite.AzBigExpFloat.LogBasePow2Rat
import Azurite.AzBigExpFloat.LogBasePow2P1
import Azurite.AzBigExpFloat.LogBase
import Azurite.AzBigExpFloat.LogBaseRat
import Azurite.AzBigExpFloat.LogBaseP1
import Azurite.AzBigExpFloat.LogBaseFloat
import Azurite.AzBigExpFloat.LogBaseFloatP1
import Azurite.AzBigExpFloat.LogBaseRatFloat
import Azurite.AzBigExpFloat.LogBaseRatBase
import Azurite.AzBigExpFloat.LogBaseRatBaseP1
import Azurite.AzBigExpFloat.LogBaseRatRat
import Azurite.AzBigExpFloat.Dottie
import Azurite.AzBigExpFloat.Exp
import Azurite.AzBigExpFloat.ExpRat
import Azurite.AzBigExpFloat.ExpM1
import Azurite.AzBigExpFloat.ExpM1Rat
import Azurite.AzBigExpFloat.Pow2
import Azurite.AzBigExpFloat.Pow2Rat
import Azurite.AzBigExpFloat.Pow2M1
import Azurite.AzBigExpFloat.Pow2M1Rat
import Azurite.AzBigExpFloat.PowBase
import Azurite.AzBigExpFloat.PowBaseRat
import Azurite.AzBigExpFloat.PowBaseM1
import Azurite.AzBigExpFloat.PowBaseM1Rat
import Azurite.AzBigExpFloat.Pow10
import Azurite.AzBigExpFloat.PowInt
import Azurite.AzBigExpFloat.Cbrt
import Azurite.AzBigExpFloat.CbrtRat
import Azurite.AzBigExpFloat.Pow
import Azurite.AzBigExpFloat.PowRat
import Azurite.AzBigExpFloat.RatPow
import Azurite.AzBigExpFloat.RatPowRat
import Azurite.AzBigExpFloat.Cos
import Azurite.AzBigExpFloat.CosRat
import Azurite.AzBigExpFloat.CosPi
import Azurite.AzBigExpFloat.CosWithPeriod
import Azurite.AzBigExpFloat.CosRatWithPeriod
import Azurite.AzBigExpFloat.Sin
import Azurite.AzBigExpFloat.SinRat
import Azurite.AzBigExpFloat.SinPi
import Azurite.AzBigExpFloat.SinWithPeriod
import Azurite.AzBigExpFloat.SinRatWithPeriod
import Azurite.AzBigExpFloat.SinCos
import Azurite.AzBigExpFloat.SinCosRat
import Azurite.AzBigExpFloat.SinCosWithPeriod
import Azurite.AzBigExpFloat.SinCosRatWithPeriod
import Azurite.AzBigExpFloat.SinCosPi
import Azurite.AzBigExpFloat.Tan
import Azurite.AzBigExpFloat.TanRat
import Azurite.AzBigExpFloat.TanWithPeriod
import Azurite.AzBigExpFloat.TanRatWithPeriod
import Azurite.AzBigExpFloat.TanPi
import Azurite.AzBigExpFloat.Sec
import Azurite.AzBigExpFloat.SecWithPeriod
import Azurite.AzBigExpFloat.Csc
import Azurite.AzBigExpFloat.Cot
import Azurite.AzBigExpFloat.Atan
import Azurite.AzBigExpFloat.AtanRat
import Azurite.AzBigExpFloat.AtanWithPeriod
import Azurite.AzBigExpFloat.AtanRatWithPeriod
import Azurite.AzBigExpFloat.AtanPi
import Azurite.AzBigExpFloat.Atan2
import Azurite.AzBigExpFloat.Atan2Rat
import Azurite.AzBigExpFloat.Atan2WithPeriod
import Azurite.AzBigExpFloat.Atan2RatWithPeriod
import Azurite.AzBigExpFloat.Atan2Pi
import Azurite.AzBigExpFloat.Asin
import Azurite.AzBigExpFloat.AsinRat
import Azurite.AzBigExpFloat.AsinWithPeriod
import Azurite.AzBigExpFloat.AsinRatWithPeriod
import Azurite.AzBigExpFloat.AsinPi
import Azurite.AzBigExpFloat.Acos
import Azurite.AzBigExpFloat.AcosRat
import Azurite.AzBigExpFloat.AcosWithPeriod
import Azurite.AzBigExpFloat.AcosRatWithPeriod
import Azurite.AzBigExpFloat.AcosPi
import Azurite.AzBigExpFloat.Asec
import Azurite.AzBigExpFloat.AsecRat
import Azurite.AzBigExpFloat.AsecWithPeriod
import Azurite.AzBigExpFloat.AsecPi
import Azurite.AzBigExpFloat.Acsc
import Azurite.AzBigExpFloat.AcscRat
import Azurite.AzBigExpFloat.AcscWithPeriod
import Azurite.AzBigExpFloat.AcscPi
import Azurite.AzBigExpFloat.Acot
import Azurite.AzBigExpFloat.AcotRat
import Azurite.AzBigExpFloat.AcotWithPeriod
import Azurite.AzBigExpFloat.AcotPi
import Azurite.AzBigExpFloat.Sinh
import Azurite.AzBigExpFloat.SinhRat
import Azurite.AzBigExpFloat.Cosh
import Azurite.AzBigExpFloat.CoshRat
import Azurite.AzBigExpFloat.SinhCosh
import Azurite.AzBigExpFloat.SinhCoshRat
import Azurite.AzBigExpFloat.Tanh
import Azurite.AzBigExpFloat.TanhRat
import Azurite.AzBigExpFloat.Sech
import Azurite.AzBigExpFloat.SechRat
import Azurite.AzBigExpFloat.Csch
import Azurite.AzBigExpFloat.CschRat
import Azurite.AzBigExpFloat.Coth
import Azurite.AzBigExpFloat.CothRat
import Azurite.AzBigExpFloat.Asinh
import Azurite.AzBigExpFloat.AsinhRat
import Azurite.AzBigExpFloat.Acosh
import Azurite.AzBigExpFloat.AcoshRat
import Azurite.AzBigExpFloat.Atanh
import Azurite.AzBigExpFloat.AtanhRat
import Azurite.AzBigExpFloat.Asech
import Azurite.AzBigExpFloat.AsechRat
import Azurite.AzBigExpFloat.Acsch
import Azurite.AzBigExpFloat.AcschRat
import Azurite.AzBigExpFloat.Acoth
import Azurite.AzBigExpFloat.AcothRat
import Azurite.AzBigExpFloat.Precision
import Azurite.AzInt.Compare
import Azurite.AzFloat.Arith
import Azurite.AzFloat.Hypot
import Azurite.AzFloat.Compound
import Azurite.AzFloat.Conversion
import Azurite.AzFloat.Elementary
import Azurite.AzFloat.Trig
import Azurite.AzFloat.Hyperbolic
import Azurite.AzFloat.Misc
import Azurite.AzFloat.Special

/-!
# Checks for Malachite's `Float` against `AzFloat`

One check per line shape that a `Float` demo prints in its `_debug` form, where every value is
written in Malachite's exact hexadecimal format with its precision (`0x1.8#2`, or `-0x0.0` for the
negative zero), which Azurite reads as an `AzFloat`. Each check recomputes the operation with
`AzFloat`, Azurite's model of Malachite's `Float`: it has Malachite's exponent range, with its
overflow and underflow rules, and a signed zero, with Malachite's conventions for the sign of a zero
result. The result is compared exactly with Malachite's: the value, the precision, and the sign of a
zero must all agree. Malachite's `Exact` rounding mode is checked as "the rounding in any mode is
exact". The correspondence is documented on Malachite's "Malachite for Azurite Users: Floats" page.

The checks are written against a `FloatDialect`, which supplies the float type, its parser and
printer, and its operations. `Float`'s dialect, the default, uses `AzFloat`; Malachite's
`BigExponentFloat`, whose exponent is unbounded and which has no negative zero, reuses the same
checks under its own dialect (`Azurite.Oracle.AzBigExponentFloat`), which uses `AzBigExpFloat`.
Values that the oracle builds itself (shifts, powers of two, Malachite's constants of a given
precision, exact conversions) are computed as `AzBigExpFloat`s and fitted into the dialect's type
with `FloatDialect.fit`.
-/

namespace Azurite.Oracle

open Azurite

/-! ### Dialects: `Float` and `BigExponentFloat` -/

/-- How a demo writes its floats, which type models them, and how its results are judged.
Malachite's `Float` prints `0x1.8#2`, with the precision, has a negative zero, and has a bounded
exponent; it is modelled by `AzFloat`, and results are compared structurally, precision and zero
sign included. Malachite's `BigExponentFloat` prints `0x1.8`, without a precision (its precision is
the number of significant bits), has no negative zero, and has an unbounded exponent; it is modelled
by `AzBigExpFloat`, and results are compared by value. Each check runs under the dialect of its
mode; `Float`'s is the default.

Besides the fields describing the type, the dialect has one field per float-producing operation
that the checks call, named and typed like the `AzFloat` function with `AzFloat` replaced by `F`. -/
class FloatDialect where
  /-- The type modelling the demo's floats. -/
  F : Type
  /-- The type's name, as the demos print it in associated-function calls, `Float::name(…)`. -/
  typeName : String
  /-- A float as the demo prints it. -/
  parse : String → Option F
  /-- A float in the demo's hexadecimal format, for messages. -/
  toHexString : F → String
  /-- Whether a computed result agrees with a printed one. -/
  same : F → F → Bool
  /-- The value, with an unbounded exponent and without the sign of a zero. -/
  big : F → AzBigExpFloat
  /-- Whether the value is a negative zero. -/
  isNegZero : F → Bool
  /-- Fits a result that the oracle rounded with an unbounded exponent, with its `Ordering`, into
  the type, for a precision, a rounding mode, and the sign of a zero result (`true` for `+0`). -/
  fit : AzBigExpFloat × Ordering → Nat → RoundingMode → Bool → F × Ordering
  /-- The precision of a plain line, `x op y = z` or `name(x) = z`, with no precision written. -/
  plainPrecision : F → F → Nat
  abs (x : F) : F
  acosPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acosPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acosPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acosRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acosRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  acosWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  acoshPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acoshRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acotPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acotPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acotPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acotRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acotRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  acotWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  acothPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acothRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acscPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acscPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acscPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acscRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  acscRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  acscWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  acschPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  acschRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  addMulPrecRound (x y z : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  addMulRatPrecRound (x y : F) (z : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  addPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  addRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  agmFloatRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  betaFloatRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  betaPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  betaRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnAbsBetaFloatRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) :
    (F × Ordering) × Bool
  lnAbsBetaPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : (F × Ordering) × Bool
  lnAbsBetaRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : (F × Ordering) × Bool
  lnBetaFloatRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnBetaPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnBetaRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  pochhammerPrecRound (x : F) (n p : Nat) (mode : RoundingMode) : F × Ordering
  pochhammerRatPrecRound (q : AzRat) (n p : Nat) (mode : RoundingMode) : F × Ordering
  fallingFactorialPrecRound (x : F) (n p : Nat) (mode : RoundingMode) : F × Ordering
  fallingFactorialRatPrecRound (q : AzRat) (n p : Nat) (mode : RoundingMode) : F × Ordering
  factorialPrecRound (n : AzNat) (p : Nat) (mode : RoundingMode) : F × Ordering
  genPochhammerPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  genPochhammerRatPrecRound (x y : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  polygammaPrecRound (n : Nat) (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  polygammaRatPrecRound (n : Nat) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  trigammaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  trigammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  barnesGPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  barnesGRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  agmPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  agmRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  asecPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  asecPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  asecPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  asecRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  asecRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  asecWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  asechPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  asechRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinhPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  asinhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  atan2PiPrecRound (y x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  atan2PiRatPrecRound (y x : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  atan2PrecRound (y x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  atan2RatPrecRound (y x : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  atan2RatWithPeriodPrecRound (y x : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
      : F × Ordering
  atan2WithPeriodPrecRound (y x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanhPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  atanhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  catalanConstantPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  cbrt2PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  cbrtPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cbrtRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cosPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cosPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cosPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cosRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cosRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  cosWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  coshPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  coshRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cotPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cotPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cotPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cotRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cotRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  cotWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  cothPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cothRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cscPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cscPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cscPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cscRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  cscRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  cscWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  cschPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  cschRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  digammaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  psiZeroPrecRound (n p : Nat) (mode : RoundingMode) : F × Ordering
  gammaExtremumPrecRound (n p : Nat) (mode : RoundingMode) : F × Ordering
  digammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  divPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  divRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  dottiePrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  ePrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  eulerGammaPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  expM1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  expM1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  expPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  expRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  gammaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  gammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  gaussConstantPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  gdInvPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  gdInvRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  gdPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  gdRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  gelfondPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  gelfondSchneiderPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  hypotFloatRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  hypotPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  hypotRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  compoundPrecRound (x : F) (n : AzInt) (p : Nat) (mode : RoundingMode) : F × Ordering
  compoundRatPrecRound (q : AzRat) (n : AzInt) (p : Nat) (mode : RoundingMode) : F × Ordering
  lambertW0PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  lambertW0RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  lambertWm1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  lambertWm1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  gammaOneQuarterPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  gammaOneThirdPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  glaisherKinkelinPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  lemniscateConstantPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  ln10PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  ln2PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  lnAbsGammaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : (F × Ordering) × Bool
  lnAbsGammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : (F × Ordering) × Bool
  lnGammaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnGammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnP1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  lnRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  log10EPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  log10P1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  log10PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  log10RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  log10TwoPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  log2EPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  log2P1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  log2PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  log2RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  log2TenPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseFloatP1PrecRound (x b : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseFloatPrecRound (x b : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseP1PrecRound (x : F) (b : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBasePow2P1PrecRound (x : F) (k : AzInt) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBasePow2PrecRound (x : F) (k : AzInt) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBasePow2RatPrecRound (q : AzRat) (k : AzInt) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBasePrecRound (x : F) (b : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseRatBaseP1PrecRound (x : F) (b : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseRatBasePrecRound (x : F) (b : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseRatFloatPrecRound (q : AzRat) (b : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseRatPrecRound (q : AzRat) (b : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  logBaseRatRatPrecRound (q b : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  mulAddMulPrecRound (x y z w : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  mulAddMulRatPrecRound (x y z : F) (w : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  mulPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  mulRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  mulSubMulPrecRound (x y z w : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  mulSubMulRatPrecRound (x y z : F) (w : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  neg (x : F) : F
  ofAzRatRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  omegaConstantPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  oneDivPiPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  oneDivSqrtPiPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  oneDivSqrtTauPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  phiPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  piDiv2PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  piDiv3PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  piDiv4PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  piDiv6PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  piDiv8PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  piPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  pow10M1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow10M1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow10PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow10RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow2M1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow2M1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow2PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  pow2RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  powBaseM1PrecRound (u : UInt64) (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  powBaseM1RatPrecRound (u : UInt64) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  powBasePrecRound (u : UInt64) (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  powBaseRatPrecRound (u : UInt64) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  powIntPrecRound (x : F) (n : AzInt) (p : Nat) (mode : RoundingMode) : F × Ordering
  powPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  powRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  primeConstantPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  productPrecRound (xs : List F) (p : Nat) (mode : RoundingMode) : F × Ordering
  prouhetThueMorsePrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  ramanujanPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  ratDivPrecRound (q : AzRat) (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  ratPowPrecRound (q : AzRat) (y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  ratPowRatPrecRound (q r : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  ratSubPrecRound (q : AzRat) (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  recipPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  reciprocalGammaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  reciprocalGammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  remPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  roundToIntegerPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering × Bool
  roundToIntegerThenPrecRound (x : F) (irm : RoundingMode) (p : Nat) (rm : RoundingMode)
      : F × Ordering
  rsqrtPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  rsqrtRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  secPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  secPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  secPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  secRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  secRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  secWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  sechPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sechRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  setPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinCosPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : (F × Ordering) × (F × Ordering)
  sinCosPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : (F × Ordering) × (F × Ordering)
  sinCosPrecRound (x : F) (p : Nat) (mode : RoundingMode) : (F × Ordering) × (F × Ordering)
  sinCosRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : (F × Ordering) × (F × Ordering)
  sinCosRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
      : (F × Ordering) × (F × Ordering)
  sinCosWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode)
      : (F × Ordering) × (F × Ordering)
  sinPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinhCoshPrecRound (x : F) (p : Nat) (mode : RoundingMode) : (F × Ordering) × (F × Ordering)
  sinhCoshRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : (F × Ordering) × (F × Ordering)
  sinhPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sinhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrt2Over2PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrt2PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrt3Over3PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrt3PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrt5Over5PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrt5PrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrtPiPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrtPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  sqrtRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  subMulPrecRound (x y z : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  subMulRatPrecRound (x y : F) (z : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  subPrecRound (x y : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  subRatPrecRound (x : F) (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  sumPrecRound (xs : List F) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanPiPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanWithPeriodPrecRound (x : F) (u : UInt64) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanhPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  tanhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  tauPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  treeT0PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  treeT0RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  treeTm1PrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  treeTm1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering
  twoDivPiPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  twoDivSqrtPiPrecRound (p : Nat) (mode : RoundingMode) : F × Ordering
  wrightOmegaPrecRound (x : F) (p : Nat) (mode : RoundingMode) : F × Ordering
  wrightOmegaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : F × Ordering

/-- A `Float` as Malachite prints it: `-0x0.0` is the negative zero, and any other value is read by
`AzBigExpFloat.ofHexString`; Malachite prints only values in `AzFloat`'s range. -/
def parseFloatHex (s : String) : Option AzFloat :=
  let s := trim s
  if s == "-0x0.0" then some AzFloat.negZero' else (AzBigExpFloat.ofHexString s).map AzFloat.ofBig

/-- An `AzFloat` in Malachite's hexadecimal format, `-0x0.0` for the negative zero. -/
def azFloatHexString (x : AzFloat) : String :=
  if x.negZero then "-0x0.0" else AzBigExpFloat.toHexString x.big

instance (priority := low) floatDialect : FloatDialect where
  F := AzFloat
  typeName := "Float"
  parse := parseFloatHex
  toHexString := azFloatHexString
  same := (· == ·)
  big := AzFloat.big
  isNegZero := AzFloat.isNegZero
  fit := fun r p m s => AzFloat.fitRange r p m s
  plainPrecision := AzFloat.combinedPrecision
  abs := AzFloat.abs
  acosPiPrecRound := AzFloat.acosPiPrecRound
  acosPiRatPrecRound := AzFloat.acosPiRatPrecRound
  acosPrecRound := AzFloat.acosPrecRound
  acosRatPrecRound := AzFloat.acosRatPrecRound
  acosRatWithPeriodPrecRound := AzFloat.acosRatWithPeriodPrecRound
  acosWithPeriodPrecRound := AzFloat.acosWithPeriodPrecRound
  acoshPrecRound := AzFloat.acoshPrecRound
  acoshRatPrecRound := AzFloat.acoshRatPrecRound
  acotPiPrecRound := AzFloat.acotPiPrecRound
  acotPiRatPrecRound := AzFloat.acotPiRatPrecRound
  acotPrecRound := AzFloat.acotPrecRound
  acotRatPrecRound := AzFloat.acotRatPrecRound
  acotRatWithPeriodPrecRound := AzFloat.acotRatWithPeriodPrecRound
  acotWithPeriodPrecRound := AzFloat.acotWithPeriodPrecRound
  acothPrecRound := AzFloat.acothPrecRound
  acothRatPrecRound := AzFloat.acothRatPrecRound
  acscPiPrecRound := AzFloat.acscPiPrecRound
  acscPiRatPrecRound := AzFloat.acscPiRatPrecRound
  acscPrecRound := AzFloat.acscPrecRound
  acscRatPrecRound := AzFloat.acscRatPrecRound
  acscRatWithPeriodPrecRound := AzFloat.acscRatWithPeriodPrecRound
  acscWithPeriodPrecRound := AzFloat.acscWithPeriodPrecRound
  acschPrecRound := AzFloat.acschPrecRound
  acschRatPrecRound := AzFloat.acschRatPrecRound
  addMulPrecRound := AzFloat.addMulPrecRound
  addMulRatPrecRound := AzFloat.addMulRatPrecRound
  addPrecRound := AzFloat.addPrecRound
  addRatPrecRound := AzFloat.addRatPrecRound
  agmFloatRatPrecRound := AzFloat.agmFloatRatPrecRound
  betaFloatRatPrecRound := AzFloat.betaFloatRatPrecRound
  betaPrecRound := AzFloat.betaPrecRound
  betaRatPrecRound := AzFloat.betaRatPrecRound
  lnAbsBetaFloatRatPrecRound := AzFloat.lnAbsBetaFloatRatPrecRound
  lnAbsBetaPrecRound := AzFloat.lnAbsBetaPrecRound
  lnAbsBetaRatPrecRound := AzFloat.lnAbsBetaRatPrecRound
  lnBetaFloatRatPrecRound := AzFloat.lnBetaFloatRatPrecRound
  lnBetaPrecRound := AzFloat.lnBetaPrecRound
  lnBetaRatPrecRound := AzFloat.lnBetaRatPrecRound
  pochhammerPrecRound := AzFloat.pochhammerPrecRound
  pochhammerRatPrecRound := AzFloat.pochhammerRatPrecRound
  fallingFactorialPrecRound := AzFloat.fallingFactorialPrecRound
  fallingFactorialRatPrecRound := AzFloat.fallingFactorialRatPrecRound
  factorialPrecRound := AzFloat.factorialPrecRound
  genPochhammerPrecRound := AzFloat.genPochhammerPrecRound
  genPochhammerRatPrecRound := AzFloat.genPochhammerRatPrecRound
  polygammaPrecRound := AzFloat.polygammaPrecRound
  polygammaRatPrecRound := AzFloat.polygammaRatPrecRound
  trigammaPrecRound := AzFloat.trigammaPrecRound
  trigammaRatPrecRound := AzFloat.trigammaRatPrecRound
  barnesGPrecRound := AzFloat.barnesGPrecRound
  barnesGRatPrecRound := AzFloat.barnesGRatPrecRound
  agmPrecRound := AzFloat.agmPrecRound
  agmRatPrecRound := AzFloat.agmRatPrecRound
  asecPiPrecRound := AzFloat.asecPiPrecRound
  asecPiRatPrecRound := AzFloat.asecPiRatPrecRound
  asecPrecRound := AzFloat.asecPrecRound
  asecRatPrecRound := AzFloat.asecRatPrecRound
  asecRatWithPeriodPrecRound := AzFloat.asecRatWithPeriodPrecRound
  asecWithPeriodPrecRound := AzFloat.asecWithPeriodPrecRound
  asechPrecRound := AzFloat.asechPrecRound
  asechRatPrecRound := AzFloat.asechRatPrecRound
  asinPiPrecRound := AzFloat.asinPiPrecRound
  asinPiRatPrecRound := AzFloat.asinPiRatPrecRound
  asinPrecRound := AzFloat.asinPrecRound
  asinRatPrecRound := AzFloat.asinRatPrecRound
  asinRatWithPeriodPrecRound := AzFloat.asinRatWithPeriodPrecRound
  asinWithPeriodPrecRound := AzFloat.asinWithPeriodPrecRound
  asinhPrecRound := AzFloat.asinhPrecRound
  asinhRatPrecRound := AzFloat.asinhRatPrecRound
  atan2PiPrecRound := AzFloat.atan2PiPrecRound
  atan2PiRatPrecRound := AzFloat.atan2PiRatPrecRound
  atan2PrecRound := AzFloat.atan2PrecRound
  atan2RatPrecRound := AzFloat.atan2RatPrecRound
  atan2RatWithPeriodPrecRound := AzFloat.atan2RatWithPeriodPrecRound
  atan2WithPeriodPrecRound := AzFloat.atan2WithPeriodPrecRound
  atanPiPrecRound := AzFloat.atanPiPrecRound
  atanPiRatPrecRound := AzFloat.atanPiRatPrecRound
  atanPrecRound := AzFloat.atanPrecRound
  atanRatPrecRound := AzFloat.atanRatPrecRound
  atanRatWithPeriodPrecRound := AzFloat.atanRatWithPeriodPrecRound
  atanWithPeriodPrecRound := AzFloat.atanWithPeriodPrecRound
  atanhPrecRound := AzFloat.atanhPrecRound
  atanhRatPrecRound := AzFloat.atanhRatPrecRound
  catalanConstantPrecRound := AzFloat.catalanConstantPrecRound
  cbrt2PrecRound := AzFloat.cbrt2PrecRound
  cbrtPrecRound := AzFloat.cbrtPrecRound
  cbrtRatPrecRound := AzFloat.cbrtRatPrecRound
  cosPiPrecRound := AzFloat.cosPiPrecRound
  cosPiRatPrecRound := AzFloat.cosPiRatPrecRound
  cosPrecRound := AzFloat.cosPrecRound
  cosRatPrecRound := AzFloat.cosRatPrecRound
  cosRatWithPeriodPrecRound := AzFloat.cosRatWithPeriodPrecRound
  cosWithPeriodPrecRound := AzFloat.cosWithPeriodPrecRound
  coshPrecRound := AzFloat.coshPrecRound
  coshRatPrecRound := AzFloat.coshRatPrecRound
  cotPiPrecRound := AzFloat.cotPiPrecRound
  cotPiRatPrecRound := AzFloat.cotPiRatPrecRound
  cotPrecRound := AzFloat.cotPrecRound
  cotRatPrecRound := AzFloat.cotRatPrecRound
  cotRatWithPeriodPrecRound := AzFloat.cotRatWithPeriodPrecRound
  cotWithPeriodPrecRound := AzFloat.cotWithPeriodPrecRound
  cothPrecRound := AzFloat.cothPrecRound
  cothRatPrecRound := AzFloat.cothRatPrecRound
  cscPiPrecRound := AzFloat.cscPiPrecRound
  cscPiRatPrecRound := AzFloat.cscPiRatPrecRound
  cscPrecRound := AzFloat.cscPrecRound
  cscRatPrecRound := AzFloat.cscRatPrecRound
  cscRatWithPeriodPrecRound := AzFloat.cscRatWithPeriodPrecRound
  cscWithPeriodPrecRound := AzFloat.cscWithPeriodPrecRound
  cschPrecRound := AzFloat.cschPrecRound
  cschRatPrecRound := AzFloat.cschRatPrecRound
  digammaPrecRound := AzFloat.digammaPrecRound
  psiZeroPrecRound := AzFloat.psiZeroPrecRound
  gammaExtremumPrecRound := AzFloat.gammaExtremumPrecRound
  digammaRatPrecRound := AzFloat.digammaRatPrecRound
  divPrecRound := AzFloat.divPrecRound
  divRatPrecRound := AzFloat.divRatPrecRound
  dottiePrecRound := AzFloat.dottiePrecRound
  ePrecRound := AzFloat.ePrecRound
  eulerGammaPrecRound := AzFloat.eulerGammaPrecRound
  expM1PrecRound := AzFloat.expM1PrecRound
  expM1RatPrecRound := AzFloat.expM1RatPrecRound
  expPrecRound := AzFloat.expPrecRound
  expRatPrecRound := AzFloat.expRatPrecRound
  gammaPrecRound := AzFloat.gammaPrecRound
  gammaRatPrecRound := AzFloat.gammaRatPrecRound
  gaussConstantPrecRound := AzFloat.gaussConstantPrecRound
  gdInvPrecRound := AzFloat.gdInvPrecRound
  gdInvRatPrecRound := AzFloat.gdInvRatPrecRound
  gdPrecRound := AzFloat.gdPrecRound
  gdRatPrecRound := AzFloat.gdRatPrecRound
  gelfondPrecRound := AzFloat.gelfondPrecRound
  gelfondSchneiderPrecRound := AzFloat.gelfondSchneiderPrecRound
  hypotFloatRatPrecRound := AzFloat.hypotFloatRatPrecRound
  hypotPrecRound := AzFloat.hypotPrecRound
  hypotRatPrecRound := AzFloat.hypotRatPrecRound
  compoundPrecRound := AzFloat.compoundPrecRound
  compoundRatPrecRound := AzFloat.compoundRatPrecRound
  lambertW0PrecRound := AzFloat.lambertW0PrecRound
  lambertW0RatPrecRound := AzFloat.lambertW0RatPrecRound
  lambertWm1PrecRound := AzFloat.lambertWm1PrecRound
  lambertWm1RatPrecRound := AzFloat.lambertWm1RatPrecRound
  gammaOneQuarterPrecRound := AzFloat.gammaOneQuarterPrecRound
  gammaOneThirdPrecRound := AzFloat.gammaOneThirdPrecRound
  glaisherKinkelinPrecRound := AzFloat.glaisherKinkelinPrecRound
  lemniscateConstantPrecRound := AzFloat.lemniscateConstantPrecRound
  ln10PrecRound := AzFloat.ln10PrecRound
  ln2PrecRound := AzFloat.ln2PrecRound
  lnAbsGammaPrecRound := AzFloat.lnAbsGammaPrecRound
  lnAbsGammaRatPrecRound := AzFloat.lnAbsGammaRatPrecRound
  lnGammaPrecRound := AzFloat.lnGammaPrecRound
  lnGammaRatPrecRound := AzFloat.lnGammaRatPrecRound
  lnP1PrecRound := AzFloat.lnP1PrecRound
  lnPrecRound := AzFloat.lnPrecRound
  lnRatPrecRound := AzFloat.lnRatPrecRound
  log10EPrecRound := AzFloat.log10EPrecRound
  log10P1PrecRound := AzFloat.log10P1PrecRound
  log10PrecRound := AzFloat.log10PrecRound
  log10RatPrecRound := AzFloat.log10RatPrecRound
  log10TwoPrecRound := AzFloat.log10TwoPrecRound
  log2EPrecRound := AzFloat.log2EPrecRound
  log2P1PrecRound := AzFloat.log2P1PrecRound
  log2PrecRound := AzFloat.log2PrecRound
  log2RatPrecRound := AzFloat.log2RatPrecRound
  log2TenPrecRound := AzFloat.log2TenPrecRound
  logBaseFloatP1PrecRound := AzFloat.logBaseFloatP1PrecRound
  logBaseFloatPrecRound := AzFloat.logBaseFloatPrecRound
  logBaseP1PrecRound := AzFloat.logBaseP1PrecRound
  logBasePow2P1PrecRound := AzFloat.logBasePow2P1PrecRound
  logBasePow2PrecRound := AzFloat.logBasePow2PrecRound
  logBasePow2RatPrecRound := AzFloat.logBasePow2RatPrecRound
  logBasePrecRound := AzFloat.logBasePrecRound
  logBaseRatBaseP1PrecRound := AzFloat.logBaseRatBaseP1PrecRound
  logBaseRatBasePrecRound := AzFloat.logBaseRatBasePrecRound
  logBaseRatFloatPrecRound := AzFloat.logBaseRatFloatPrecRound
  logBaseRatPrecRound := AzFloat.logBaseRatPrecRound
  logBaseRatRatPrecRound := AzFloat.logBaseRatRatPrecRound
  mulAddMulPrecRound := AzFloat.mulAddMulPrecRound
  mulAddMulRatPrecRound := AzFloat.mulAddMulRatPrecRound
  mulPrecRound := AzFloat.mulPrecRound
  mulRatPrecRound := AzFloat.mulRatPrecRound
  mulSubMulPrecRound := AzFloat.mulSubMulPrecRound
  mulSubMulRatPrecRound := AzFloat.mulSubMulRatPrecRound
  neg := AzFloat.neg
  ofAzRatRound := AzFloat.ofAzRatRound
  omegaConstantPrecRound := AzFloat.omegaConstantPrecRound
  oneDivPiPrecRound := AzFloat.oneDivPiPrecRound
  oneDivSqrtPiPrecRound := AzFloat.oneDivSqrtPiPrecRound
  oneDivSqrtTauPrecRound := AzFloat.oneDivSqrtTauPrecRound
  phiPrecRound := AzFloat.phiPrecRound
  piDiv2PrecRound := AzFloat.piDiv2PrecRound
  piDiv3PrecRound := AzFloat.piDiv3PrecRound
  piDiv4PrecRound := AzFloat.piDiv4PrecRound
  piDiv6PrecRound := AzFloat.piDiv6PrecRound
  piDiv8PrecRound := AzFloat.piDiv8PrecRound
  piPrecRound := AzFloat.piPrecRound
  pow10M1PrecRound := AzFloat.pow10M1PrecRound
  pow10M1RatPrecRound := AzFloat.pow10M1RatPrecRound
  pow10PrecRound := AzFloat.pow10PrecRound
  pow10RatPrecRound := AzFloat.pow10RatPrecRound
  pow2M1PrecRound := AzFloat.pow2M1PrecRound
  pow2M1RatPrecRound := AzFloat.pow2M1RatPrecRound
  pow2PrecRound := AzFloat.pow2PrecRound
  pow2RatPrecRound := AzFloat.pow2RatPrecRound
  powBaseM1PrecRound := AzFloat.powBaseM1PrecRound
  powBaseM1RatPrecRound := AzFloat.powBaseM1RatPrecRound
  powBasePrecRound := AzFloat.powBasePrecRound
  powBaseRatPrecRound := AzFloat.powBaseRatPrecRound
  powIntPrecRound := AzFloat.powIntPrecRound
  powPrecRound := AzFloat.powPrecRound
  powRatPrecRound := AzFloat.powRatPrecRound
  primeConstantPrecRound := AzFloat.primeConstantPrecRound
  productPrecRound := AzFloat.productPrecRound
  prouhetThueMorsePrecRound := AzFloat.prouhetThueMorsePrecRound
  ramanujanPrecRound := AzFloat.ramanujanPrecRound
  ratDivPrecRound := AzFloat.ratDivPrecRound
  ratPowPrecRound := AzFloat.ratPowPrecRound
  ratPowRatPrecRound := AzFloat.ratPowRatPrecRound
  ratSubPrecRound := AzFloat.ratSubPrecRound
  recipPrecRound := AzFloat.recipPrecRound
  reciprocalGammaPrecRound := AzFloat.reciprocalGammaPrecRound
  reciprocalGammaRatPrecRound := AzFloat.reciprocalGammaRatPrecRound
  remPrecRound := AzFloat.remPrecRound
  roundToIntegerPrecRound := AzFloat.roundToIntegerPrecRound
  roundToIntegerThenPrecRound := AzFloat.roundToIntegerThenPrecRound
  rsqrtPrecRound := AzFloat.rsqrtPrecRound
  rsqrtRatPrecRound := AzFloat.rsqrtRatPrecRound
  secPiPrecRound := AzFloat.secPiPrecRound
  secPiRatPrecRound := AzFloat.secPiRatPrecRound
  secPrecRound := AzFloat.secPrecRound
  secRatPrecRound := AzFloat.secRatPrecRound
  secRatWithPeriodPrecRound := AzFloat.secRatWithPeriodPrecRound
  secWithPeriodPrecRound := AzFloat.secWithPeriodPrecRound
  sechPrecRound := AzFloat.sechPrecRound
  sechRatPrecRound := AzFloat.sechRatPrecRound
  setPrecRound := AzFloat.setPrecRound
  sinCosPiPrecRound := AzFloat.sinCosPiPrecRound
  sinCosPiRatPrecRound := AzFloat.sinCosPiRatPrecRound
  sinCosPrecRound := AzFloat.sinCosPrecRound
  sinCosRatPrecRound := AzFloat.sinCosRatPrecRound
  sinCosRatWithPeriodPrecRound := AzFloat.sinCosRatWithPeriodPrecRound
  sinCosWithPeriodPrecRound := AzFloat.sinCosWithPeriodPrecRound
  sinPiPrecRound := AzFloat.sinPiPrecRound
  sinPiRatPrecRound := AzFloat.sinPiRatPrecRound
  sinPrecRound := AzFloat.sinPrecRound
  sinRatPrecRound := AzFloat.sinRatPrecRound
  sinRatWithPeriodPrecRound := AzFloat.sinRatWithPeriodPrecRound
  sinWithPeriodPrecRound := AzFloat.sinWithPeriodPrecRound
  sinhCoshPrecRound := AzFloat.sinhCoshPrecRound
  sinhCoshRatPrecRound := AzFloat.sinhCoshRatPrecRound
  sinhPrecRound := AzFloat.sinhPrecRound
  sinhRatPrecRound := AzFloat.sinhRatPrecRound
  sqrPrecRound := AzFloat.sqrPrecRound
  sqrt2Over2PrecRound := AzFloat.sqrt2Over2PrecRound
  sqrt2PrecRound := AzFloat.sqrt2PrecRound
  sqrt3Over3PrecRound := AzFloat.sqrt3Over3PrecRound
  sqrt3PrecRound := AzFloat.sqrt3PrecRound
  sqrt5Over5PrecRound := AzFloat.sqrt5Over5PrecRound
  sqrt5PrecRound := AzFloat.sqrt5PrecRound
  sqrtPiPrecRound := AzFloat.sqrtPiPrecRound
  sqrtPrecRound := AzFloat.sqrtPrecRound
  sqrtRatPrecRound := AzFloat.sqrtRatPrecRound
  subMulPrecRound := AzFloat.subMulPrecRound
  subMulRatPrecRound := AzFloat.subMulRatPrecRound
  subPrecRound := AzFloat.subPrecRound
  subRatPrecRound := AzFloat.subRatPrecRound
  sumPrecRound := AzFloat.sumPrecRound
  tanPiPrecRound := AzFloat.tanPiPrecRound
  tanPiRatPrecRound := AzFloat.tanPiRatPrecRound
  tanPrecRound := AzFloat.tanPrecRound
  tanRatPrecRound := AzFloat.tanRatPrecRound
  tanRatWithPeriodPrecRound := AzFloat.tanRatWithPeriodPrecRound
  tanWithPeriodPrecRound := AzFloat.tanWithPeriodPrecRound
  tanhPrecRound := AzFloat.tanhPrecRound
  tanhRatPrecRound := AzFloat.tanhRatPrecRound
  tauPrecRound := AzFloat.tauPrecRound
  treeT0PrecRound := AzFloat.treeT0PrecRound
  treeT0RatPrecRound := AzFloat.treeT0RatPrecRound
  treeTm1PrecRound := AzFloat.treeTm1PrecRound
  treeTm1RatPrecRound := AzFloat.treeTm1RatPrecRound
  twoDivPiPrecRound := AzFloat.twoDivPiPrecRound
  twoDivSqrtPiPrecRound := AzFloat.twoDivSqrtPiPrecRound
  wrightOmegaPrecRound := AzFloat.wrightOmegaPrecRound
  wrightOmegaRatPrecRound := AzFloat.wrightOmegaRatPrecRound

/-- The number of significant bits of a hexadecimal digit string with no point: the bits from the
leading one to the trailing one, or `0` for a string of zeros. -/
def significantHexBits (digits : List Char) : Nat :=
  let value (c : Char) : Nat :=
    if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let ds := (digits.dropWhile (· == '0')).reverse.dropWhile (· == '0') |>.reverse
  match ds.head?, ds.getLast? with
  | some first, some last =>
    let leading := Nat.log2 (value first) + 1
    let trailing := (List.range 4).find? (fun k => (value last >>> k) % 2 == 1) |>.getD 0
    4 * (ds.length - 1) + leading - trailing
  | _, _ => 0

/-- A `BigExponentFloat` as Malachite prints it: `0x1.8`, or `-0x1.8E+100` (an exponent in decimal
after `E`, counting hexadecimal places), with no precision. It is read at its own precision, its
number of significant bits, by appending that precision for `AzBigExpFloat.ofHexString`. A
`BigExponentFloat` has no negative zero, so `-0x0.0` and a written precision are rejected. -/
def parseBigExponentFloatHex (s : String) : Option AzBigExpFloat :=
  let s := trim s
  if s.contains '#' || s == "-0x0.0" then none
  else if s == "NaN" || s == "Infinity" || s == "-Infinity" || s == "0x0.0" then
    AzBigExpFloat.ofHexString s
  else
    let body := if s.startsWith "-" then dropChars s 1 else s
    if !body.startsWith "0x" then none
    else
      let mantissa := ((dropChars body 2).splitOn "E").headD ""
      let p := significantHexBits (mantissa.toList.filter (· != '.'))
      if p == 0 then none else AzBigExpFloat.ofHexString s!"{s}#{p}"

/-- Whether two floats have the same value, whatever their precisions: two finite values agree
when their signs and exponents agree and their left-aligned significands, each shifted by the
other's width, agree. -/
def sameFloatValue : AzBigExpFloat → AzBigExpFloat → Bool
  | .finite s e p m _, .finite s' e' p' m' _ =>
    s == s' && e == e' &&
      m.shiftLeft (AzBigExpFloat.alignedBits p') == m'.shiftLeft (AzBigExpFloat.alignedBits p)
  | x, y => x == y

/-- The precision of an exact sum, difference, or product of the finite `x` and `y`: enough bits to
span both operands' significant bits, or the sum of their precisions, whichever is larger. A
special operand needs no precision, `1`. -/
def exactPrecision (x y : AzBigExpFloat) : Nat :=
  match x, y with
  | .finite _ e p _ _, .finite _ e' p' _ _ =>
    let low := min (e - (AzNat.ofNat p).toAzInt) (e' - (AzNat.ofNat p').toAzInt)
    let span := (max e e' - low).natAbs.toNat
    max (span + 1) (p + p')
  | .finite _ _ p _ _, _ | _, .finite _ _ p _ _ => p
  | _, _ => 1

@[reducible] def bigExponentFloatDialect : FloatDialect where
  F := AzBigExpFloat
  typeName := "BigExponentFloat"
  parse := parseBigExponentFloatHex
  toHexString := AzBigExpFloat.toHexString
  same := sameFloatValue
  big := id
  isNegZero := fun _ => false
  fit := fun r _ _ _ => r
  plainPrecision := exactPrecision
  abs := AzBigExpFloat.abs
  acosPiPrecRound := AzBigExpFloat.acosPiPrecRound
  acosPiRatPrecRound := AzBigExpFloat.acosPiRatPrecRound
  acosPrecRound := AzBigExpFloat.acosPrecRound
  acosRatPrecRound := AzBigExpFloat.acosRatPrecRound
  acosRatWithPeriodPrecRound := AzBigExpFloat.acosRatWithPeriodPrecRound
  acosWithPeriodPrecRound := AzBigExpFloat.acosWithPeriodPrecRound
  acoshPrecRound := AzBigExpFloat.acoshPrecRound
  acoshRatPrecRound := AzBigExpFloat.acoshRatPrecRound
  acotPiPrecRound := AzBigExpFloat.acotPiPrecRound
  acotPiRatPrecRound := AzBigExpFloat.acotPiRatPrecRound
  acotPrecRound := AzBigExpFloat.acotPrecRound
  acotRatPrecRound := AzBigExpFloat.acotRatPrecRound
  acotRatWithPeriodPrecRound := AzBigExpFloat.acotRatWithPeriodPrecRound
  acotWithPeriodPrecRound := AzBigExpFloat.acotWithPeriodPrecRound
  acothPrecRound := AzBigExpFloat.acothPrecRound
  acothRatPrecRound := AzBigExpFloat.acothRatPrecRound
  acscPiPrecRound := AzBigExpFloat.acscPiPrecRound
  acscPiRatPrecRound := AzBigExpFloat.acscPiRatPrecRound
  acscPrecRound := AzBigExpFloat.acscPrecRound
  acscRatPrecRound := AzBigExpFloat.acscRatPrecRound
  acscRatWithPeriodPrecRound := AzBigExpFloat.acscRatWithPeriodPrecRound
  acscWithPeriodPrecRound := AzBigExpFloat.acscWithPeriodPrecRound
  acschPrecRound := AzBigExpFloat.acschPrecRound
  acschRatPrecRound := AzBigExpFloat.acschRatPrecRound
  addMulPrecRound := AzBigExpFloat.addMulPrecRound
  addMulRatPrecRound := AzBigExpFloat.addMulRatPrecRound
  addPrecRound := AzBigExpFloat.addPrecRound
  addRatPrecRound := AzBigExpFloat.addRatPrecRound
  agmFloatRatPrecRound := AzBigExpFloat.agmFloatRatPrecRound
  betaFloatRatPrecRound := AzBigExpFloat.betaFloatRatPrecRound
  betaPrecRound := AzBigExpFloat.betaPrecRound
  betaRatPrecRound := AzBigExpFloat.betaRatPrecRound
  lnAbsBetaFloatRatPrecRound := AzBigExpFloat.lnAbsBetaFloatRatPrecRound
  lnAbsBetaPrecRound := AzBigExpFloat.lnAbsBetaPrecRound
  lnAbsBetaRatPrecRound := AzBigExpFloat.lnAbsBetaRatPrecRound
  lnBetaFloatRatPrecRound := AzBigExpFloat.lnBetaFloatRatPrecRound
  lnBetaPrecRound := AzBigExpFloat.lnBetaPrecRound
  lnBetaRatPrecRound := AzBigExpFloat.lnBetaRatPrecRound
  pochhammerPrecRound := AzBigExpFloat.pochhammerPrecRound
  pochhammerRatPrecRound := AzBigExpFloat.pochhammerRatPrecRound
  fallingFactorialPrecRound := AzBigExpFloat.fallingFactorialPrecRound
  fallingFactorialRatPrecRound := AzBigExpFloat.fallingFactorialRatPrecRound
  factorialPrecRound := AzBigExpFloat.factorialPrecRound
  genPochhammerPrecRound := AzBigExpFloat.genPochhammerPrecRound
  genPochhammerRatPrecRound := AzBigExpFloat.genPochhammerRatPrecRound
  polygammaPrecRound := AzBigExpFloat.polygammaPrecRound
  polygammaRatPrecRound := AzBigExpFloat.polygammaRatPrecRound
  trigammaPrecRound := AzBigExpFloat.trigammaPrecRound
  trigammaRatPrecRound := AzBigExpFloat.trigammaRatPrecRound
  barnesGPrecRound := AzBigExpFloat.barnesGPrecRound
  barnesGRatPrecRound := AzBigExpFloat.barnesGRatPrecRound
  agmPrecRound := AzBigExpFloat.agmPrecRound
  agmRatPrecRound := AzBigExpFloat.agmRatPrecRound
  asecPiPrecRound := AzBigExpFloat.asecPiPrecRound
  asecPiRatPrecRound := AzBigExpFloat.asecPiRatPrecRound
  asecPrecRound := AzBigExpFloat.asecPrecRound
  asecRatPrecRound := AzBigExpFloat.asecRatPrecRound
  asecRatWithPeriodPrecRound := AzBigExpFloat.asecRatWithPeriodPrecRound
  asecWithPeriodPrecRound := AzBigExpFloat.asecWithPeriodPrecRound
  asechPrecRound := AzBigExpFloat.asechPrecRound
  asechRatPrecRound := AzBigExpFloat.asechRatPrecRound
  asinPiPrecRound := AzBigExpFloat.asinPiPrecRound
  asinPiRatPrecRound := AzBigExpFloat.asinPiRatPrecRound
  asinPrecRound := AzBigExpFloat.asinPrecRound
  asinRatPrecRound := AzBigExpFloat.asinRatPrecRound
  asinRatWithPeriodPrecRound := AzBigExpFloat.asinRatWithPeriodPrecRound
  asinWithPeriodPrecRound := AzBigExpFloat.asinWithPeriodPrecRound
  asinhPrecRound := AzBigExpFloat.asinhPrecRound
  asinhRatPrecRound := AzBigExpFloat.asinhRatPrecRound
  atan2PiPrecRound := AzBigExpFloat.atan2PiPrecRound
  atan2PiRatPrecRound := AzBigExpFloat.atan2PiRatPrecRound
  atan2PrecRound := AzBigExpFloat.atan2PrecRound
  atan2RatPrecRound := AzBigExpFloat.atan2RatPrecRound
  atan2RatWithPeriodPrecRound := AzBigExpFloat.atan2RatWithPeriodPrecRound
  atan2WithPeriodPrecRound := AzBigExpFloat.atan2WithPeriodPrecRound
  atanPiPrecRound := AzBigExpFloat.atanPiPrecRound
  atanPiRatPrecRound := AzBigExpFloat.atanPiRatPrecRound
  atanPrecRound := AzBigExpFloat.atanPrecRound
  atanRatPrecRound := AzBigExpFloat.atanRatPrecRound
  atanRatWithPeriodPrecRound := AzBigExpFloat.atanRatWithPeriodPrecRound
  atanWithPeriodPrecRound := AzBigExpFloat.atanWithPeriodPrecRound
  atanhPrecRound := AzBigExpFloat.atanhPrecRound
  atanhRatPrecRound := AzBigExpFloat.atanhRatPrecRound
  catalanConstantPrecRound := AzBigExpFloat.catalanConstantPrecRound
  cbrt2PrecRound := AzBigExpFloat.cbrt2PrecRound
  cbrtPrecRound := AzBigExpFloat.cbrtPrecRound
  cbrtRatPrecRound := AzBigExpFloat.cbrtRatPrecRound
  cosPiPrecRound := AzBigExpFloat.cosPiPrecRound
  cosPiRatPrecRound := AzBigExpFloat.cosPiRatPrecRound
  cosPrecRound := AzBigExpFloat.cosPrecRound
  cosRatPrecRound := AzBigExpFloat.cosRatPrecRound
  cosRatWithPeriodPrecRound := AzBigExpFloat.cosRatWithPeriodPrecRound
  cosWithPeriodPrecRound := AzBigExpFloat.cosWithPeriodPrecRound
  coshPrecRound := AzBigExpFloat.coshPrecRound
  coshRatPrecRound := AzBigExpFloat.coshRatPrecRound
  cotPiPrecRound := AzBigExpFloat.cotPiPrecRound
  cotPiRatPrecRound := AzBigExpFloat.cotPiRatPrecRound
  cotPrecRound := AzBigExpFloat.cotPrecRound
  cotRatPrecRound := AzBigExpFloat.cotRatPrecRound
  cotRatWithPeriodPrecRound := AzBigExpFloat.cotRatWithPeriodPrecRound
  cotWithPeriodPrecRound := AzBigExpFloat.cotWithPeriodPrecRound
  cothPrecRound := AzBigExpFloat.cothPrecRound
  cothRatPrecRound := AzBigExpFloat.cothRatPrecRound
  cscPiPrecRound := AzBigExpFloat.cscPiPrecRound
  cscPiRatPrecRound := AzBigExpFloat.cscPiRatPrecRound
  cscPrecRound := AzBigExpFloat.cscPrecRound
  cscRatPrecRound := AzBigExpFloat.cscRatPrecRound
  cscRatWithPeriodPrecRound := AzBigExpFloat.cscRatWithPeriodPrecRound
  cscWithPeriodPrecRound := AzBigExpFloat.cscWithPeriodPrecRound
  cschPrecRound := AzBigExpFloat.cschPrecRound
  cschRatPrecRound := AzBigExpFloat.cschRatPrecRound
  digammaPrecRound := AzBigExpFloat.digammaPrecRound
  psiZeroPrecRound := AzBigExpFloat.psiZeroPrecRound
  gammaExtremumPrecRound := AzBigExpFloat.gammaExtremumPrecRound
  digammaRatPrecRound := AzBigExpFloat.digammaRatPrecRound
  divPrecRound := AzBigExpFloat.divPrecRound
  divRatPrecRound := AzBigExpFloat.divRatPrecRound
  dottiePrecRound := AzBigExpFloat.dottiePrecRound
  ePrecRound := AzBigExpFloat.ePrecRound
  eulerGammaPrecRound := AzBigExpFloat.eulerGammaPrecRound
  expM1PrecRound := AzBigExpFloat.expM1PrecRound
  expM1RatPrecRound := AzBigExpFloat.expM1RatPrecRound
  expPrecRound := AzBigExpFloat.expPrecRound
  expRatPrecRound := AzBigExpFloat.expRatPrecRound
  gammaPrecRound := AzBigExpFloat.gammaPrecRound
  gammaRatPrecRound := AzBigExpFloat.gammaRatPrecRound
  gaussConstantPrecRound := AzBigExpFloat.gaussConstantPrecRound
  gdInvPrecRound := AzBigExpFloat.gdInvPrecRound
  gdInvRatPrecRound := AzBigExpFloat.gdInvRatPrecRound
  gdPrecRound := AzBigExpFloat.gdPrecRound
  gdRatPrecRound := AzBigExpFloat.gdRatPrecRound
  gelfondPrecRound := AzBigExpFloat.gelfondPrecRound
  gelfondSchneiderPrecRound := AzBigExpFloat.gelfondSchneiderPrecRound
  hypotFloatRatPrecRound := AzBigExpFloat.hypotFloatRatPrecRound
  hypotPrecRound := AzBigExpFloat.hypotPrecRound
  hypotRatPrecRound := AzBigExpFloat.hypotRatPrecRound
  compoundPrecRound := AzBigExpFloat.compoundPrecRound
  compoundRatPrecRound := AzBigExpFloat.compoundRatPrecRound
  lambertW0PrecRound := AzBigExpFloat.lambertW0PrecRound
  lambertW0RatPrecRound := AzBigExpFloat.lambertW0RatPrecRound
  lambertWm1PrecRound := AzBigExpFloat.lambertWm1PrecRound
  lambertWm1RatPrecRound := AzBigExpFloat.lambertWm1RatPrecRound
  gammaOneQuarterPrecRound := AzBigExpFloat.gammaOneQuarterPrecRound
  gammaOneThirdPrecRound := AzBigExpFloat.gammaOneThirdPrecRound
  glaisherKinkelinPrecRound := AzBigExpFloat.glaisherKinkelinPrecRound
  lemniscateConstantPrecRound := AzBigExpFloat.lemniscateConstantPrecRound
  ln10PrecRound := AzBigExpFloat.ln10PrecRound
  ln2PrecRound := AzBigExpFloat.ln2PrecRound
  lnAbsGammaPrecRound := AzBigExpFloat.lnAbsGammaPrecRound
  lnAbsGammaRatPrecRound := AzBigExpFloat.lnAbsGammaRatPrecRound
  lnGammaPrecRound := AzBigExpFloat.lnGammaPrecRound
  lnGammaRatPrecRound := AzBigExpFloat.lnGammaRatPrecRound
  lnP1PrecRound := AzBigExpFloat.lnP1PrecRound
  lnPrecRound := AzBigExpFloat.lnPrecRound
  lnRatPrecRound := AzBigExpFloat.lnRatPrecRound
  log10EPrecRound := AzBigExpFloat.log10EPrecRound
  log10P1PrecRound := AzBigExpFloat.log10P1PrecRound
  log10PrecRound := AzBigExpFloat.log10PrecRound
  log10RatPrecRound := AzBigExpFloat.log10RatPrecRound
  log10TwoPrecRound := AzBigExpFloat.log10TwoPrecRound
  log2EPrecRound := AzBigExpFloat.log2EPrecRound
  log2P1PrecRound := AzBigExpFloat.log2P1PrecRound
  log2PrecRound := AzBigExpFloat.log2PrecRound
  log2RatPrecRound := AzBigExpFloat.log2RatPrecRound
  log2TenPrecRound := AzBigExpFloat.log2TenPrecRound
  logBaseFloatP1PrecRound := AzBigExpFloat.logBaseFloatP1PrecRound
  logBaseFloatPrecRound := AzBigExpFloat.logBaseFloatPrecRound
  logBaseP1PrecRound := AzBigExpFloat.logBaseP1PrecRound
  logBasePow2P1PrecRound := AzBigExpFloat.logBasePow2P1PrecRound
  logBasePow2PrecRound := AzBigExpFloat.logBasePow2PrecRound
  logBasePow2RatPrecRound := AzBigExpFloat.logBasePow2RatPrecRound
  logBasePrecRound := AzBigExpFloat.logBasePrecRound
  logBaseRatBaseP1PrecRound := AzBigExpFloat.logBaseRatBaseP1PrecRound
  logBaseRatBasePrecRound := AzBigExpFloat.logBaseRatBasePrecRound
  logBaseRatFloatPrecRound := AzBigExpFloat.logBaseRatFloatPrecRound
  logBaseRatPrecRound := AzBigExpFloat.logBaseRatPrecRound
  logBaseRatRatPrecRound := AzBigExpFloat.logBaseRatRatPrecRound
  mulAddMulPrecRound := AzBigExpFloat.mulAddMulPrecRound
  mulAddMulRatPrecRound := AzBigExpFloat.mulAddMulRatPrecRound
  mulPrecRound := AzBigExpFloat.mulPrecRound
  mulRatPrecRound := AzBigExpFloat.mulRatPrecRound
  mulSubMulPrecRound := AzBigExpFloat.mulSubMulPrecRound
  mulSubMulRatPrecRound := AzBigExpFloat.mulSubMulRatPrecRound
  neg := AzBigExpFloat.neg
  ofAzRatRound := AzBigExpFloat.ofAzRatRound
  omegaConstantPrecRound := AzBigExpFloat.omegaConstantPrecRound
  oneDivPiPrecRound := AzBigExpFloat.oneDivPiPrecRound
  oneDivSqrtPiPrecRound := AzBigExpFloat.oneDivSqrtPiPrecRound
  oneDivSqrtTauPrecRound := AzBigExpFloat.oneDivSqrtTauPrecRound
  phiPrecRound := AzBigExpFloat.phiPrecRound
  piDiv2PrecRound := AzBigExpFloat.piDiv2PrecRound
  piDiv3PrecRound := AzBigExpFloat.piDiv3PrecRound
  piDiv4PrecRound := AzBigExpFloat.piDiv4PrecRound
  piDiv6PrecRound := AzBigExpFloat.piDiv6PrecRound
  piDiv8PrecRound := AzBigExpFloat.piDiv8PrecRound
  piPrecRound := AzBigExpFloat.piPrecRound
  pow10M1PrecRound := AzBigExpFloat.pow10M1PrecRound
  pow10M1RatPrecRound := AzBigExpFloat.pow10M1RatPrecRound
  pow10PrecRound := AzBigExpFloat.pow10PrecRound
  pow10RatPrecRound := AzBigExpFloat.pow10RatPrecRound
  pow2M1PrecRound := AzBigExpFloat.pow2M1PrecRound
  pow2M1RatPrecRound := AzBigExpFloat.pow2M1RatPrecRound
  pow2PrecRound := AzBigExpFloat.pow2PrecRound
  pow2RatPrecRound := AzBigExpFloat.pow2RatPrecRound
  powBaseM1PrecRound := AzBigExpFloat.powBaseM1PrecRound
  powBaseM1RatPrecRound := AzBigExpFloat.powBaseM1RatPrecRound
  powBasePrecRound := AzBigExpFloat.powBasePrecRound
  powBaseRatPrecRound := AzBigExpFloat.powBaseRatPrecRound
  powIntPrecRound := AzBigExpFloat.powIntPrecRound
  powPrecRound := AzBigExpFloat.powPrecRound
  powRatPrecRound := AzBigExpFloat.powRatPrecRound
  primeConstantPrecRound := AzBigExpFloat.primeConstantPrecRound
  productPrecRound := AzBigExpFloat.productPrecRound
  prouhetThueMorsePrecRound := AzBigExpFloat.prouhetThueMorsePrecRound
  ramanujanPrecRound := AzBigExpFloat.ramanujanPrecRound
  ratDivPrecRound := AzBigExpFloat.ratDivPrecRound
  ratPowPrecRound := AzBigExpFloat.ratPowPrecRound
  ratPowRatPrecRound := AzBigExpFloat.ratPowRatPrecRound
  ratSubPrecRound := AzBigExpFloat.ratSubPrecRound
  recipPrecRound := AzBigExpFloat.recipPrecRound
  reciprocalGammaPrecRound := AzBigExpFloat.reciprocalGammaPrecRound
  reciprocalGammaRatPrecRound := AzBigExpFloat.reciprocalGammaRatPrecRound
  remPrecRound := AzBigExpFloat.remPrecRound
  roundToIntegerPrecRound := AzBigExpFloat.roundToIntegerPrecRound
  roundToIntegerThenPrecRound := AzBigExpFloat.roundToIntegerThenPrecRound
  rsqrtPrecRound := AzBigExpFloat.rsqrtPrecRound
  rsqrtRatPrecRound := AzBigExpFloat.rsqrtRatPrecRound
  secPiPrecRound := AzBigExpFloat.secPiPrecRound
  secPiRatPrecRound := AzBigExpFloat.secPiRatPrecRound
  secPrecRound := AzBigExpFloat.secPrecRound
  secRatPrecRound := AzBigExpFloat.secRatPrecRound
  secRatWithPeriodPrecRound := AzBigExpFloat.secRatWithPeriodPrecRound
  secWithPeriodPrecRound := AzBigExpFloat.secWithPeriodPrecRound
  sechPrecRound := AzBigExpFloat.sechPrecRound
  sechRatPrecRound := AzBigExpFloat.sechRatPrecRound
  setPrecRound := AzBigExpFloat.setPrecRound
  sinCosPiPrecRound := AzBigExpFloat.sinCosPiPrecRound
  sinCosPiRatPrecRound := AzBigExpFloat.sinCosPiRatPrecRound
  sinCosPrecRound := AzBigExpFloat.sinCosPrecRound
  sinCosRatPrecRound := AzBigExpFloat.sinCosRatPrecRound
  sinCosRatWithPeriodPrecRound := AzBigExpFloat.sinCosRatWithPeriodPrecRound
  sinCosWithPeriodPrecRound := AzBigExpFloat.sinCosWithPeriodPrecRound
  sinPiPrecRound := AzBigExpFloat.sinPiPrecRound
  sinPiRatPrecRound := AzBigExpFloat.sinPiRatPrecRound
  sinPrecRound := AzBigExpFloat.sinPrecRound
  sinRatPrecRound := AzBigExpFloat.sinRatPrecRound
  sinRatWithPeriodPrecRound := AzBigExpFloat.sinRatWithPeriodPrecRound
  sinWithPeriodPrecRound := AzBigExpFloat.sinWithPeriodPrecRound
  sinhCoshPrecRound := AzBigExpFloat.sinhCoshPrecRound
  sinhCoshRatPrecRound := AzBigExpFloat.sinhCoshRatPrecRound
  sinhPrecRound := AzBigExpFloat.sinhPrecRound
  sinhRatPrecRound := AzBigExpFloat.sinhRatPrecRound
  sqrPrecRound := AzBigExpFloat.sqrPrecRound
  sqrt2Over2PrecRound := AzBigExpFloat.sqrt2Over2PrecRound
  sqrt2PrecRound := AzBigExpFloat.sqrt2PrecRound
  sqrt3Over3PrecRound := AzBigExpFloat.sqrt3Over3PrecRound
  sqrt3PrecRound := AzBigExpFloat.sqrt3PrecRound
  sqrt5Over5PrecRound := AzBigExpFloat.sqrt5Over5PrecRound
  sqrt5PrecRound := AzBigExpFloat.sqrt5PrecRound
  sqrtPiPrecRound := AzBigExpFloat.sqrtPiPrecRound
  sqrtPrecRound := AzBigExpFloat.sqrtPrecRound
  sqrtRatPrecRound := AzBigExpFloat.sqrtRatPrecRound
  subMulPrecRound := AzBigExpFloat.subMulPrecRound
  subMulRatPrecRound := AzBigExpFloat.subMulRatPrecRound
  subPrecRound := AzBigExpFloat.subPrecRound
  subRatPrecRound := AzBigExpFloat.subRatPrecRound
  sumPrecRound := AzBigExpFloat.sumPrecRound
  tanPiPrecRound := AzBigExpFloat.tanPiPrecRound
  tanPiRatPrecRound := AzBigExpFloat.tanPiRatPrecRound
  tanPrecRound := AzBigExpFloat.tanPrecRound
  tanRatPrecRound := AzBigExpFloat.tanRatPrecRound
  tanRatWithPeriodPrecRound := AzBigExpFloat.tanRatWithPeriodPrecRound
  tanWithPeriodPrecRound := AzBigExpFloat.tanWithPeriodPrecRound
  tanhPrecRound := AzBigExpFloat.tanhPrecRound
  tanhRatPrecRound := AzBigExpFloat.tanhRatPrecRound
  tauPrecRound := AzBigExpFloat.tauPrecRound
  treeT0PrecRound := AzBigExpFloat.treeT0PrecRound
  treeT0RatPrecRound := AzBigExpFloat.treeT0RatPrecRound
  treeTm1PrecRound := AzBigExpFloat.treeTm1PrecRound
  treeTm1RatPrecRound := AzBigExpFloat.treeTm1RatPrecRound
  twoDivPiPrecRound := AzBigExpFloat.twoDivPiPrecRound
  twoDivSqrtPiPrecRound := AzBigExpFloat.twoDivSqrtPiPrecRound
  wrightOmegaPrecRound := AzBigExpFloat.wrightOmegaPrecRound
  wrightOmegaRatPrecRound := AzBigExpFloat.wrightOmegaRatPrecRound

-- The checks below take the dialect as an instance argument on purpose: `Float`'s is the global
-- default, and `AzBigExponentFloat.lean` reuses them under a local instance of higher priority.
-- The linter would have the argument removed because a global instance exists.
set_option linter.concreteInstances false

variable [FloatDialect]

/-- The current dialect's float type. -/
abbrev Fl : Type := FloatDialect.F

/-- An associated function's name as the dialect's demos print it, `Float::name`. -/
def typed (name : String) : String := s!"{FloatDialect.typeName}::{name}"

/-- A float as the current dialect prints it. -/
def parseFloat (s : String) : Option Fl := FloatDialect.parse s

/-- The precision of a float, `1` for a special value. -/
def precOf (x : Fl) : Nat := (FloatDialect.big x).precision?.getD 1

/-- The larger of two floats' precisions (`AzBigExpFloat.combinedPrecision`), the default precision
of Malachite's two-argument functions. -/
def maxPrec (x y : Fl) : Nat :=
  AzBigExpFloat.combinedPrecision (FloatDialect.big x) (FloatDialect.big y)

/-- An exact value built by the oracle, as a float of the current dialect: fitted, at its own
precision, into the dialect's range, as `-0` when `negZero` is set and the value is zero. -/
def ofBigF (v : AzBigExpFloat) (negZero : Bool := false) : Fl :=
  (FloatDialect.fit (v, .eq) (v.precision?.getD 1) .Nearest (!negZero)).1

/-- `x`, or, when the value `s` differs from `x`'s, `s` as a float of the current dialect: the input
substitutions below replace an argument only when they change its value. -/
def withInput (x : Fl) (s : AzBigExpFloat) : Fl := if s == FloatDialect.big x then x else ofBigF s

/-- The verdict for a computed float against a printed one. -/
def expectFloat (what : String) (computed printed : Fl) : Verdict :=
  if FloatDialect.same computed printed then .ok ()
  else disagree s!"{what}: Azurite computed {FloatDialect.toHexString computed}, Malachite printed \
    {FloatDialect.toHexString printed}"

/-- The verdict for a computed `(float, ordering)` pair against a printed one. -/
def expectFloatPair (what : String) (computed printed : Fl × Ordering) : Verdict :=
  if FloatDialect.same computed.1 printed.1 && computed.2 == printed.2 then .ok ()
  else disagree s!"{what}: Azurite computed ({FloatDialect.toHexString computed.1}, \
    {orderingName computed.2}), Malachite printed ({FloatDialect.toHexString printed.1}, \
    {orderingName printed.2})"

/-- A printed `(float, ordering)` pair. -/
def parseFloatPair (s : String) : Except Failure (Fl × Ordering) := do
  let (z, o) ← expect "(float, ordering)" (parseTuple2 s)
  let z ← expect "float" (parseFloat z)
  let o ← expect "ordering" (parseOrdering o)
  pure (z, o)

/-- A hexadecimal natural as Malachite's `{:#x}` prints it, `0x7b`. -/
def parseHexNatural (s : String) : Option AzNat :=
  let s := trim s
  if s.startsWith "0x" then malachiteParseBase 16 (dropChars s 2) else none

/-- A hexadecimal integer as Malachite's `{:#x}` prints it, `-0x7b`. -/
def parseHexInteger (s : String) : Option AzInt :=
  let s := trim s
  if s.startsWith "-" then (parseHexNatural (dropChars s 1)).map fun n => AzInt.neg n.toAzInt
  else (parseHexNatural s).map AzNat.toAzInt

/-- The precision of a plain line: for a `Float`, the precision Malachite's `+`, `-`, `*`, `/`, and
`_round` methods use, the larger of the operands' precisions; for a `BigExponentFloat`, whose `+`,
`-`, and `*` are exact, enough for the exact result. -/
def combined (x y : Fl) : Nat := FloatDialect.plainPrecision x y

/-- Rounds with Azurite in the given `Rounding`; the dialect's operations already apply its
exponent range. Under `Exact`, Malachite only prints a line when no rounding is needed, so the
result of any mode must be exact. -/
def roundedResult (what : String) (f : RoundingMode → Fl × Ordering) (rm : Rounding) :
    Except Failure (Fl × Ordering) :=
  match rm with
  | .mode m => pure (f m)
  | .exact =>
    let r := f .Nearest
    if r.2 != .eq then disagree s!"{what}: Malachite printed an Exact result that rounds"
    else pure r

/-- The rounding mode in which `roundedResult` evaluates a function for a `Rounding`. -/
def roundingModeOf : Rounding → RoundingMode
  | .mode m => m
  | .exact => .Nearest

/-- `roundedResult` for a function with two results, such as `sinCosPrecRound`; under `Exact`,
both must be exact. -/
def roundedResults (what : String) (f : RoundingMode → (Fl × Ordering) × (Fl × Ordering))
    (rm : Rounding) : Except Failure ((Fl × Ordering) × (Fl × Ordering)) :=
  match rm with
  | .mode m => pure (f m)
  | .exact =>
    let (a, b) := f .Nearest
    if a.2 != .eq || b.2 != .eq then
      disagree s!"{what}: Malachite printed an Exact result that rounds"
    else pure (a, b)

/-- The verdict for two computed `(float, ordering)` pairs against a printed `(r, s, o_r, o_s)`
quadruple, or against an `(r, s)` pair when Malachite prints no orderings. -/
def expectFloatPairs (what : String) (computed : (Fl × Ordering) × (Fl × Ordering))
    (res : String) : Verdict := do
  let res := trim res
  if !isWrapped res '(' ')' then fail s!"{what}: the result is not a tuple"
  match (splitTopLevel (dropRightChars (dropChars res 1) 1) ',').map trim with
  | [r, s, o, t] =>
    let r ← expect "first result" (parseFloat r)
    let s ← expect "second result" (parseFloat s)
    let o ← expect "first ordering" (parseOrdering o)
    let t ← expect "second ordering" (parseOrdering t)
    expectFloatPair s!"{what}, first result" computed.1 (r, o)
    expectFloatPair s!"{what}, second result" computed.2 (s, t)
  | [r, s] =>
    let r ← expect "first result" (parseFloat r)
    let s ← expect "second result" (parseFloat s)
    expectFloat s!"{what}, first result" computed.1.1 r
    expectFloat s!"{what}, second result" computed.2.1 s
  | _ => fail s!"{what}: unexpected result"

/-! ### Arithmetic -/

/-- A binary operation's line in one of its four shapes: `x op y = z`, `(x).name_prec(y, p) =
(z, o)`, `(x).name_round(y, rm) = (z, o)`, or `(x).name_prec_round(y, p, rm) = (z, o)`. -/
def checkFloatBinary (op name : String)
    (f : Fl → Fl → Nat → RoundingMode → Fl × Ordering)
    (line : String) : Verdict := do
  match methodCall line s!"{name}_prec_round", methodCall line s!"{name}_round",
      methodCall line s!"{name}_prec" with
  | some (x, [y, p, rm], res), _, _ =>
    let x ← expect "x" (parseFloat x)
    let y ← expect "y" (parseFloat y)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f x y p) rm
    expectFloatPair s!"{name}_prec_round" computed printed
  | _, some (x, [y, rm], res), _ =>
    let x ← expect "x" (parseFloat x)
    let y ← expect "y" (parseFloat y)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f x y (combined x y)) rm
    expectFloatPair s!"{name}_round" computed printed
  | _, _, some (x, [y, p], res) =>
    let x ← expect "x" (parseFloat x)
    let y ← expect "y" (parseFloat y)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f x y p) (.mode .Nearest)
    expectFloatPair s!"{name}_prec" computed printed
  | _, _, _ =>
    let (x, y, z) ← expect s!"an `x {op} y = z` line" (binaryOp line op)
    let x ← expect "x" (parseFloat x)
    let y ← expect "y" (parseFloat y)
    let z ← expect "z" (parseFloat z)
    let computed ← roundedResult name (f x y (combined x y)) (.mode .Nearest)
    expectFloat s!"x {op} y" computed.1 z

def checkFloatAdd : String → Verdict := checkFloatBinary "+" "add" FloatDialect.addPrecRound

def checkFloatSub : String → Verdict := checkFloatBinary "-" "sub" FloatDialect.subPrecRound

def checkFloatMul : String → Verdict := checkFloatBinary "*" "mul" FloatDialect.mulPrecRound

def checkFloatDiv : String → Verdict := checkFloatBinary "/" "div" FloatDialect.divPrecRound

/-- The precision Malachite's `sum`, `product`, and their `_round` forms use: the largest of the
inputs' precisions, a special value counting as 1, and 1 for an empty list. -/
def listPrecision (xs : List Fl) : Nat :=
  xs.foldl (fun p x => max p (precOf x)) 1

/-- A list of floats as the `_debug` demos print it, `[0x1.0#1, …]`, possibly behind a `&`. -/
def parseFloatList (s : String) : Option (List Fl) :=
  (parseList (stripRef s)).bind fun l => l.mapM parseFloat

/-- A fold over a list of floats in one of its four shapes: `name([x, …]) = z`,
`Float::name_prec(&[x, …], p) = (z, o)`, `Float::name_round(&[x, …], rm) = (z, o)`, or
`Float::name_prec_round(&[x, …], p, rm) = (z, o)`. -/
def checkFloatListFold (name : String) (f : List Fl → Nat → RoundingMode → Fl × Ordering)
    (line : String) : Verdict := do
  match functionCall line (typed s!"{name}_prec_round"), functionCall line (typed s!"{name}_round"),
      functionCall line (typed s!"{name}_prec") with
  | some ([xs, p, rm], res), _, _ =>
    let xs ← expect "list" (parseFloatList xs)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f xs p) rm
    expectFloatPair s!"{name}_prec_round" computed printed
  | _, some ([xs, rm], res), _ =>
    let xs ← expect "list" (parseFloatList xs)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f xs (listPrecision xs)) rm
    expectFloatPair s!"{name}_round" computed printed
  | _, _, some ([xs, p], res) =>
    let xs ← expect "list" (parseFloatList xs)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f xs p) (.mode .Nearest)
    expectFloatPair s!"{name}_prec" computed printed
  | _, _, _ =>
    let (args, res) ← expect s!"a `{name}([x, …]) = z` line" (functionCall line name)
    let xs ← match args with
      | [xs] => expect "list" (parseFloatList xs)
      | _ => fail s!"{name} takes one list"
    let z ← expect "z" (parseFloat res)
    let computed ← roundedResult name (f xs (listPrecision xs)) (.mode .Nearest)
    expectFloat name computed.1 z

def checkFloatSum : String → Verdict := checkFloatListFold "sum" FloatDialect.sumPrecRound

def checkFloatProduct : String → Verdict :=
  checkFloatListFold "product" FloatDialect.productPrecRound

/-- One mixed operation's line already taken apart: the float `x`, the rational `q`, the
precision (`x`'s, `AzBigExpFloat.ratOpPrecision`, when absent), the rounding mode (`Nearest` when
absent), and the printed `(z, o)`. -/
def checkFloatRationalShape (what name : String)
    (f : Fl → AzRat → Nat → RoundingMode → Fl × Ordering)
    (x q : String) (p rm : Option String) (res : String) : Verdict := do
  let x ← expect "x" (parseFloat x)
  let q ← expect "q" (parseAzRat q)
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure (AzBigExpFloat.ratOpPrecision (FloatDialect.big x))
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let printed ← parseFloatPair res
  let computed ← roundedResult name (f x q p) rm
  expectFloatPair what computed printed

/-- A mixed operation's line, with a float `x` and a rational `q`, in one of its shapes:
`x op q = z`, `q op x = z`, `(x).name_prec(q, p) = (z, o)`, `(x).name_round(q, rm) = (z, o)`,
or `(x).name_prec_round(q, p, rm) = (z, o)`; and, when `flipped` names the functions computing
`q op x`, `flipped_prec(q, x, p) = (z, o)` and its `_round` and `_prec_round` siblings. The plain
and `_round` shapes use the precision of `x` (`AzBigExpFloat.ratOpPrecision`). `f` computes `x op q`
and `g` computes `q op x`. -/
def checkFloatRationalBinary (op name : String)
    (f : Fl → AzRat → Nat → RoundingMode → Fl × Ordering)
    (g : AzRat → Fl → Nat → RoundingMode → Fl × Ordering)
    (flipped : Option String) (line : String) : Verdict := do
  let g' := fun x q => g q x
  let call (suffix : String) : Option (List String × String) := do
    let n ← flipped
    functionCall line s!"{n}_{suffix}"
  match methodCall line s!"{name}_prec_round", methodCall line s!"{name}_round",
      methodCall line s!"{name}_prec" with
  | some (x, [q, p, rm], res), _, _ =>
    checkFloatRationalShape s!"{name}_prec_round" name f x q (some p) (some rm) res
  | _, some (x, [q, rm], res), _ =>
    checkFloatRationalShape s!"{name}_round" name f x q none (some rm) res
  | _, _, some (x, [q, p], res) =>
    checkFloatRationalShape s!"{name}_prec" name f x q (some p) none res
  | _, _, _ =>
  match call "prec_round", call "round", call "prec" with
  | some ([q, x, p, rm], res), _, _ =>
    checkFloatRationalShape s!"q {op} x prec_round" name g' x q (some p) (some rm) res
  | _, some ([q, x, rm], res), _ =>
    checkFloatRationalShape s!"q {op} x round" name g' x q none (some rm) res
  | _, _, some ([q, x, p], res) =>
    checkFloatRationalShape s!"q {op} x prec" name g' x q (some p) none res
  | _, _, _ =>
    let (a, b, z) ← expect s!"an `x {op} q` or `q {op} x` line" (binaryOp line op)
    let z ← expect "z" (parseFloat z)
    match parseFloat a, parseAzRat b, parseAzRat a, parseFloat b with
    | some x, some q, _, _ =>
      let computed ←
        roundedResult name (f x q (AzBigExpFloat.ratOpPrecision (FloatDialect.big x)))
          (.mode .Nearest)
      expectFloat s!"x {op} q" computed.1 z
    | _, _, some q, some x =>
      let computed ←
        roundedResult name (g q x (AzBigExpFloat.ratOpPrecision (FloatDialect.big x)))
          (.mode .Nearest)
      expectFloat s!"q {op} x" computed.1 z
    | _, _, _, _ => fail s!"could not parse a float and a rational around `{op}`"

def checkFloatAddRational : String → Verdict :=
  checkFloatRationalBinary "+" "add_rational" FloatDialect.addRatPrecRound
    (fun q x => FloatDialect.addRatPrecRound x q) none

def checkFloatSubRational : String → Verdict :=
  checkFloatRationalBinary "-" "sub_rational" FloatDialect.subRatPrecRound
    FloatDialect.ratSubPrecRound none

def checkFloatMulRational : String → Verdict :=
  checkFloatRationalBinary "*" "mul_rational" FloatDialect.mulRatPrecRound
    (fun q x => FloatDialect.mulRatPrecRound x q) none

/-- `x / q` and `q / x`. -/
def checkFloatDivRational : String → Verdict :=
  checkFloatRationalBinary "/" "div_rational" FloatDialect.divRatPrecRound
    FloatDialect.ratDivPrecRound (some "rational_div_float")

/-- A unary operation's line in one of its four shapes: the plain one (`(x) ^ 2 = z` or
`(x).sqrt() = z`), `(x).name_prec(p) = (z, o)`, `(x).name_round(rm) = (z, o)`, or
`(x).name_prec_round(p, rm) = (z, o)`. The plain shape rounds to nearest at `x`'s precision. -/
def checkFloatUnary (name : String) (plain : String → Option (String × String))
    (f : Fl → Nat → RoundingMode → Fl × Ordering) (line : String) : Verdict := do
  match methodCall line s!"{name}_prec_round", methodCall line s!"{name}_round",
      methodCall line s!"{name}_prec" with
  | some (x, [p, rm], res), _, _ =>
    let x ← expect "x" (parseFloat x)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f x p) rm
    expectFloatPair s!"{name}_prec_round" computed printed
  | _, some (x, [rm], res), _ =>
    let x ← expect "x" (parseFloat x)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f x (precOf x)) rm
    expectFloatPair s!"{name}_round" computed printed
  | _, _, some (x, [p], res) =>
    let x ← expect "x" (parseFloat x)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f x p) (.mode .Nearest)
    expectFloatPair s!"{name}_prec" computed printed
  | _, _, _ =>
    let (x, z) ← expect s!"a `{name}` line" (plain line)
    let x ← expect "x" (parseFloat x)
    let z ← expect "z" (parseFloat z)
    let computed ← roundedResult name (f x (precOf x)) (.mode .Nearest)
    expectFloat name computed.1 z

/-- `(x) ^ 2 = z`. -/
def squareLine (line : String) : Option (String × String) := do
  let (x, two, z) ← binaryOp line "^"
  guard (two == "2")
  pure (x, z)

/-- `(x).sqrt() = z`. -/
def sqrtLine (line : String) : Option (String × String) := do
  let (x, args, z) ← methodCall line "sqrt"
  guard args.isEmpty
  pure (x, z)

def checkFloatSquare : String → Verdict :=
  checkFloatUnary "square" squareLine FloatDialect.sqrPrecRound

def checkFloatSqrt : String → Verdict := checkFloatUnary "sqrt" sqrtLine FloatDialect.sqrtPrecRound

/-- `(x).reciprocal_sqrt() = z`. -/
def reciprocalSqrtLine (line : String) : Option (String × String) := do
  let (x, args, z) ← methodCall line "reciprocal_sqrt"
  guard args.isEmpty
  pure (x, z)

/-- `1/√x`. -/
def checkFloatReciprocalSqrt : String → Verdict :=
  checkFloatUnary "reciprocal_sqrt" reciprocalSqrtLine FloatDialect.rsqrtPrecRound

/-- `(x).reciprocal() = z`. -/
def reciprocalLine (line : String) : Option (String × String) := do
  let (x, args, z) ← methodCall line "reciprocal"
  guard args.isEmpty
  pure (x, z)

/-- `1/x`: `AzFloat.recipPrecRound`. -/
def checkFloatReciprocal : String → Verdict :=
  checkFloatUnary "reciprocal" reciprocalLine FloatDialect.recipPrecRound

/-- `-(x) = z`. -/
def checkFloatNeg (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `-(x) = z` line" (splitEquals line)
  if !lhs.startsWith "-" then fail "not a negation"
  let x ← expect "x" (parseFloat (stripRef (dropChars lhs 1)))
  let z ← expect "z" (parseFloat rhs)
  expectFloat "neg" (FloatDialect.neg x) z

/-- `|x| = z`. -/
def checkFloatAbs (line : String) : Verdict := do
  let (lhs, rhs) ← expect "an `|x| = z` line" (splitEquals line)
  if !(lhs.startsWith "|" && lhs.endsWith "|") then fail "not an `|x|` left-hand side"
  let x ← expect "x" (parseFloat (dropRightChars (dropChars lhs 1) 1))
  let z ← expect "z" (parseFloat rhs)
  expectFloat "abs" (FloatDialect.abs x) z

/-- `x << s = z` or `x >> s = z`: an exact shift of the exponent, fitted into the dialect's range
with the `Nearest` rule, Malachite's rule for shifts; a zero keeps its sign. -/
def checkFloatShift (op : String) (left : Bool) (line : String) : Verdict := do
  let (x, s, z) ← expect s!"an `x {op} s = z` line" (binaryOp line op)
  let x ← expect "x" (parseFloat x)
  let s ← expect "shift" (parseInt s)
  let z ← expect "z" (parseFloat z)
  let k := AzInt.ofInt (if left then s else -s)
  let shifted := AzBigExpFloat.shiftLeft (FloatDialect.big x) k
  expectFloat op (FloatDialect.fit (shifted, .eq) (precOf x) .Nearest (!FloatDialect.isNegZero x)).1
    z

def checkFloatShl : String → Verdict := checkFloatShift "<<" true

def checkFloatShr : String → Verdict := checkFloatShift ">>" false

/-- `Float::power_of_2_prec_round(e, p, rm) = (z, o)`, `Float::power_of_2_prec(e, p) = (z, o)`,
or `Float::power_of_2(e) = z` (precision 1, `Nearest`): `2^e`, exact, fitted into the dialect's
range. -/
def checkFloatPowerOf2 (line : String) : Verdict := do
  match functionCall line (typed "power_of_2_prec_round"),
      functionCall line (typed "power_of_2_prec"), functionCall line (typed "power_of_2") with
  | some ([e, p, rm], res), _, _ =>
    let e ← expect "exponent" (parseInt e)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult "power_of_2_prec_round"
      (fun m => FloatDialect.fit
        (AzBigExpFloat.setPrecRound (AzBigExpFloat.powerOf2 (AzInt.ofInt e)) p m) p m true) rm
    expectFloatPair "power_of_2_prec_round" computed printed
  | _, some ([e, p], res), _ =>
    let e ← expect "exponent" (parseInt e)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed := FloatDialect.fit
      (AzBigExpFloat.setPrec (AzBigExpFloat.powerOf2 (AzInt.ofInt e)) p, .eq) p .Nearest true
    expectFloatPair "power_of_2_prec" computed printed
  | _, _, some ([e], res) =>
    let e ← expect "exponent" (parseInt e)
    let z ← expect "z" (parseFloat res)
    expectFloat "power_of_2" (ofBigF (AzBigExpFloat.powerOf2 (AzInt.ofInt e))) z
  | _, _, _ => fail "not a power_of_2 line"

/-- `x := X; x.set_prec_round(p, rm) = o; x = Z` or `x := X; x.set_prec(p) = o; x = Z`. The
precision change can overflow (a carry at the maximum exponent) but never underflows. -/
def checkFloatSetPrec (line : String) : Verdict := do
  let (x, call, z) ← match line.splitOn "; " with
    | [x, call, z] => pure (x, call, z)
    | _ => fail "not an `x := X; x.set_prec…; x = Z` line"
  if !x.startsWith "x := " then fail "not an `x := X` prefix"
  let x ← expect "x" (parseFloat (dropChars x 5))
  if !z.startsWith "x = " then fail "not an `x = Z` suffix"
  let z ← expect "z" (parseFloat (dropChars z 4))
  let (p, rm, o) ← match methodCall call "set_prec_round", methodCall call "set_prec" with
    | some (_, [p, rm], o), _ => pure (p, rm, o)
    | _, some (_, [p], o) => pure (p, "Nearest", o)
    | _, _ => fail "not a set_prec call"
  let p ← expect "precision" (parseNat p)
  let rm ← expect "rounding mode" (parseRounding rm)
  let o ← expect "ordering" (parseOrdering o)
  let computed ← roundedResult "set_prec_round" (FloatDialect.setPrecRound x p) rm
  expectFloatPair "set_prec_round" computed (z, o)

/-! ### Classification, sign, and accessors -/

/-- A predicate printed as `x<pos>` or `x<neg>`, on the float and its zero sign. -/
def checkFloatPredicate (pos neg : String) (f : AzBigExpFloat → Bool → Bool) (line : String) :
    Verdict := do
  let (x, expected) ←
    if line.endsWith neg then pure (dropRightChars line neg.length, false)
    else if line.endsWith pos then pure (dropRightChars line pos.length, true)
    else fail s!"not an `x{pos}` or `x{neg}` line"
  let x ← expect "x" (parseFloat x)
  expectEq (trim pos) (f (FloatDialect.big x) (FloatDialect.isNegZero x)) expected

def checkFloatIsNaN : String → Verdict :=
  checkFloatPredicate " is NaN" " is not NaN" fun x _ => x.isNaN

def checkFloatIsFinite : String → Verdict :=
  checkFloatPredicate " is finite" " is not finite" fun x _ => x.isFinite

def checkFloatIsInfinite : String → Verdict :=
  checkFloatPredicate " is infinite" " is not infinite" fun x _ => x.isInfinite

def checkFloatIsZero : String → Verdict :=
  checkFloatPredicate " is zero" " is not zero" fun x _ => x.isZero

def checkFloatIsNormal : String → Verdict :=
  checkFloatPredicate " is normal" " is not normal" fun x _ => x.isNormal

def checkFloatIsInteger : String → Verdict :=
  checkFloatPredicate " is an integer" " is not an integer" fun x _ => x.isInteger

/-- Malachite's `is_power_of_2`: a positive finite power of two. -/
def checkFloatIsPowerOf2 : String → Verdict :=
  checkFloatPredicate " is a power of 2" " is not a power of 2" fun x _ =>
    match x with
    | .finite s _ p m _ => s && (AzBigExpFloat.coreSignificand p m).isPowerOfTwo
    | _ => false

/-- `x is negative`, `x is zero`, or `x is positive`: Malachite's `sign` is the sign bit, so a
zero is positive or negative by its sign and never "zero". -/
def checkFloatSign (line : String) : Verdict := do
  let (x, expected) ←
    if line.endsWith " is negative" then pure (dropRightChars line 12, Ordering.lt)
    else if line.endsWith " is zero" then pure (dropRightChars line 8, Ordering.eq)
    else if line.endsWith " is positive" then pure (dropRightChars line 12, Ordering.gt)
    else fail "not a sign line"
  let x ← expect "x" (parseFloat x)
  let computed ← match FloatDialect.big x with
    | .zero => pure (if FloatDialect.isNegZero x then Ordering.lt else .gt)
    | .nan => fail "NaN has no sign"
    | x => pure (if x.isPositive then Ordering.gt else .lt)
  expectEq "sign" (orderingName computed) (orderingName expected)

/-- `name(x) = r` with a float argument: its value, whether it is a negative zero, and `r`. -/
def unaryFloatLine (line name : String) : Except Failure (AzBigExpFloat × Bool × String) := do
  let (args, res) ← expect s!"a `{name}(x) = r` line" (functionCall line name)
  let x ← match args with
    | [x] => pure x
    | _ => fail s!"{name} takes one argument"
  let x ← expect "x" (parseFloat x)
  pure (FloatDialect.big x, FloatDialect.isNegZero x, res)

/-- `get_exponent(x) = Some(e)` or `None`. -/
def checkFloatGetExponent (line : String) : Verdict := do
  let (x, _, res) ← unaryFloatLine line "get_exponent"
  let printed ← expect "exponent" (parseOption res)
  let printed ← match printed with
    | some e => expect "exponent" ((parseInt e).map some)
    | none => pure none
  expectEq "get_exponent" (optionString (x.exponent?.map AzInt.toString))
    (optionString (printed.map toString))

/-- `get_prec(x) = Some(p)` or `None`. -/
def checkFloatGetPrec (line : String) : Verdict := do
  let (x, _, res) ← unaryFloatLine line "get_prec"
  let printed ← expect "precision" (parseOption res)
  let printed ← match printed with
    | some p => expect "precision" ((parseNat p).map some)
    | none => pure none
  expectEq "get_prec" (optionString x.precision?) (optionString printed)

/-- `to_significand(x) = Some(n)` or `None`: both libraries left-align the significand at a
64-bit limb boundary, so the naturals agree. -/
def checkFloatToSignificand (line : String) : Verdict := do
  let (x, _, res) ← unaryFloatLine line "to_significand"
  let printed ← expect "significand" (parseOption res)
  let printed ← match printed with
    | some n => expect "significand" ((parseAzNat n).map some)
    | none => pure none
  expectEq "to_significand" (optionString x.significand?) (optionString printed)

/-- `ulp(x) = Z` or `None`: `2^(exponent - precision)` at precision 1, `None` for the special
values and when that power of two is below the dialect's range (it underflows to zero when fitted
into it). -/
def checkFloatUlp (line : String) : Verdict := do
  let (x, _, res) ← unaryFloatLine line "ulp"
  let computed : Option Fl := x.ulp?.bind fun u =>
    let u : Fl := ofBigF u
    if (FloatDialect.big u).isZero then none else some u
  if trim res == "None" then
    if let some u := computed then
      disagree s!"ulp: Azurite computed {FloatDialect.toHexString u}, Malachite printed None"
    else pure ()
  else
    let z ← expect "ulp" (parseFloat res)
    match computed with
    | some u => expectFloat "ulp" u z
    | none => disagree s!"ulp: Azurite has none, Malachite printed {FloatDialect.toHexString z}"

/-- Malachite's name for each irrational constant that Azurite computes, with Azurite's
`PrecRound` function. -/
def irrationalConstants : List (String × (Nat → RoundingMode → Fl × Ordering)) :=
  [("sqrt_2", FloatDialect.sqrt2PrecRound), ("sqrt_3", FloatDialect.sqrt3PrecRound),
    ("sqrt_5", FloatDialect.sqrt5PrecRound), ("sqrt_2_over_2", FloatDialect.sqrt2Over2PrecRound),
    ("sqrt_3_over_3", FloatDialect.sqrt3Over3PrecRound),
    ("sqrt_5_over_5", FloatDialect.sqrt5Over5PrecRound), ("phi", FloatDialect.phiPrecRound),
    ("prime_constant", FloatDialect.primeConstantPrecRound),
    ("prouhet_thue_morse_constant", FloatDialect.prouhetThueMorsePrecRound),
    ("ln_2", FloatDialect.ln2PrecRound), ("log_2_e", FloatDialect.log2EPrecRound),
    ("ln_10", FloatDialect.ln10PrecRound), ("log_10_e", FloatDialect.log10EPrecRound),
    ("log_2_10", FloatDialect.log2TenPrecRound), ("log_10_2", FloatDialect.log10TwoPrecRound),
    ("pi", FloatDialect.piPrecRound), ("tau", FloatDialect.tauPrecRound),
    ("e", FloatDialect.ePrecRound),
    ("gauss_constant", FloatDialect.gaussConstantPrecRound),
    ("gamma_one_quarter", FloatDialect.gammaOneQuarterPrecRound),
    ("gamma_one_third", FloatDialect.gammaOneThirdPrecRound),
    ("glaisher_kinkelin_constant", FloatDialect.glaisherKinkelinPrecRound),
    ("lemniscate_constant", FloatDialect.lemniscateConstantPrecRound),
    ("omega_constant", FloatDialect.omegaConstantPrecRound),
    ("pi_over_2", FloatDialect.piDiv2PrecRound), ("pi_over_3", FloatDialect.piDiv3PrecRound),
    ("pi_over_4", FloatDialect.piDiv4PrecRound), ("pi_over_6", FloatDialect.piDiv6PrecRound),
    ("pi_over_8", FloatDialect.piDiv8PrecRound), ("one_over_pi", FloatDialect.oneDivPiPrecRound),
    ("two_over_pi", FloatDialect.twoDivPiPrecRound), ("sqrt_pi", FloatDialect.sqrtPiPrecRound),
    ("one_over_sqrt_pi", FloatDialect.oneDivSqrtPiPrecRound),
    ("two_over_sqrt_pi", FloatDialect.twoDivSqrtPiPrecRound),
    ("one_over_sqrt_tau", FloatDialect.oneDivSqrtTauPrecRound),
    ("gelfonds_constant", FloatDialect.gelfondPrecRound),
    ("ramanujans_constant", FloatDialect.ramanujanPrecRound),
    ("gelfond_schneider_constant", FloatDialect.gelfondSchneiderPrecRound),
    ("eulers_constant", FloatDialect.eulerGammaPrecRound), ("cbrt_2", FloatDialect.cbrt2PrecRound),
    ("catalans_constant", FloatDialect.catalanConstantPrecRound),
    ("dottie_number", FloatDialect.dottiePrecRound)]

/-- `c_prec_round(p, rm) = (z, o)` or `c_prec(p) = (z, o)` for one of the
`irrationalConstants` `c`. The constants lie well inside Malachite's exponent range, but the
result still goes through `roundedResult`, so an `Exact` rounding mode is checked like any
other. -/
def checkFloatIrrationalConstant (line : String) : Verdict := do
  let calls := irrationalConstants.filterMap fun (name, f) =>
    match functionCall line s!"{name}_prec_round", functionCall line s!"{name}_prec" with
    | some (args, res), _ => some (s!"{name}_prec_round", f, args, res, true)
    | none, some (args, res) => some (s!"{name}_prec", f, args, res, false)
    | none, none => none
  let (what, f, args, res, withMode) ← match calls with
    | [c] => pure c
    | _ => fail "not an irrational-constant line"
  let (p, rm) ← match args, withMode with
    | [p, rm], true => pure (p, some rm)
    | [p], false => pure (p, none)
    | _, _ => fail s!"{what}: wrong number of arguments"
  let p ← expect "precision" (parseNat p)
  if p == 0 then fail "the precision is zero"
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let printed ← parseFloatPair res
  let computed ← roundedResult what (f p) rm
  expectFloatPair what computed printed

/-- `min_positive_value_prec(p) = Z`, `max_finite_value_with_prec(p) = Z`, `one_prec(p) = Z`, or
`two_prec(p) = Z`: Malachite's constants of a given precision. -/
def checkFloatConstant (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `name(p) = Z` line" (splitEquals line)
  let names := [("min_positive_value_prec", AzFloat.minPositiveBig true),
    ("max_finite_value_with_prec", AzFloat.maxFiniteBig true),
    ("one_prec", fun p => AzBigExpFloat.setPrec AzBigExpFloat.one p),
    ("two_prec", fun p => AzBigExpFloat.setPrec AzBigExpFloat.two p)]
  let (name, f) ← match names.find? fun (n, _) => lhs.startsWith s!"{n}(" with
    | some nf => pure nf
    | none => fail "not a constant line"
  let (args, _) ← expect s!"a `{name}(p) = Z` line" (functionCall line name)
  let p ← match args with
    | [p] => expect "precision" (parseNat p)
    | _ => fail s!"{name} takes one argument"
  if p == 0 then fail "the precision is zero"
  let z ← expect "Z" (parseFloat rhs)
  expectFloat name (ofBigF (f p)) z

/-! ### Comparison -/

/-- The `x < y`, `x = y`, `x > y`, and `x and y are incomparable` lines, as strings. -/
def floatComparisonLine (line : String) : Except Failure (String × String × Option Ordering) :=
  match line.splitOn " and ", line.splitOn " < ", line.splitOn " > ", line.splitOn " = " with
  | [x, rest], _, _, _ =>
    if rest.endsWith " are incomparable" then pure (x, dropRightChars rest 17, none)
    else fail "not a comparison line"
  | _, [x, y], _, _ => pure (x, y, some .lt)
  | _, _, [x, y], _ => pure (x, y, some .gt)
  | _, _, _, [x, y] => pure (x, y, some .eq)
  | _, _, _, _ => fail "not a comparison line"

/-- Malachite's rendering of an optional ordering in these lines. -/
def partialOrderingName : Option Ordering → String
  | some o => orderingName o
  | none => "incomparable"

/-- `Float`'s `PartialOrd`: by value, `NaN` incomparable, the zeros equal. -/
def checkFloatPartialCmp (line : String) : Verdict := do
  let (x, y, o) ← floatComparisonLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseFloat y)
  expectEq "partial_cmp"
    (partialOrderingName (AzBigExpFloat.partialCompare (FloatDialect.big x) (FloatDialect.big y)))
    (partialOrderingName o)

/-- Malachite's `ComparableFloat` order, a total order: by value; equal nonzero values by
precision, the lower precision first for positive values and last for negative ones; `-0.0`
below `NaN` below `0.0`. -/
def comparableCmp (x y : Fl) : Ordering :=
  let x := (FloatDialect.big x, FloatDialect.isNegZero x)
  let y := (FloatDialect.big y, FloatDialect.isNegZero y)
  -- the position of the zeros and `NaN` in Malachite's order: `-0.0`, then `NaN`, then `0.0`
  let rank : AzBigExpFloat × Bool → Option Nat
    | (.zero, true) => some 0
    | (.nan, _) => some 1
    | (.zero, false) => some 2
    | _ => none
  match rank x, rank y with
  | some a, some b => compare a b
  | some _, none => if y.1.isPositive then .lt else .gt
  | none, some _ => if x.1.isPositive then .gt else .lt
  | none, none =>
    match AzBigExpFloat.partialCompare x.1 y.1 with
    | some .eq =>
      match x.1.precision?, y.1.precision? with
      | some p, some q => if x.1.isPositive then compare p q else compare q p
      | _, _ => .eq
    | some o => o
    | none => .eq

def checkComparableFloatPartialCmp (line : String) : Verdict := do
  let (x, y, o) ← floatComparisonLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseFloat y)
  expectEq "ComparableFloat::partial_cmp" (partialOrderingName (some (comparableCmp x y)))
    (partialOrderingName o)

/-- `Float`'s `PartialEq`: equal values, `NaN` unequal to everything, the zeros equal. -/
def checkFloatEq (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseFloat y)
  expectEq "eq" (AzBigExpFloat.eqIEEE (FloatDialect.big x) (FloatDialect.big y)) e

/-- `ComparableFloat`'s `Eq`: structural, so the precisions and the zero signs must agree and
`NaN` equals itself. -/
def checkComparableFloatEq (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseFloat y)
  expectEq "ComparableFloat::eq"
    (FloatDialect.big x == FloatDialect.big y &&
      FloatDialect.isNegZero x == FloatDialect.isNegZero y)
    e

/-- A float compared with a natural or an integer, printed in hexadecimal. -/
def checkFloatPartialCmpInteger (line : String) : Verdict := do
  let (x, y, o) ← floatComparisonLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseHexInteger y)
  expectEq "partial_cmp"
    (partialOrderingName
      (AzBigExpFloat.partialCompare (FloatDialect.big x) (AzBigExpFloat.ofAzInt y)))
    (partialOrderingName o)

def checkFloatPartialEqInteger (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseHexInteger y)
  expectEq "partial_eq" (AzBigExpFloat.eqIEEE (FloatDialect.big x) (AzBigExpFloat.ofAzInt y)) e

/-! ### Conversion -/

/-- `Float::try_from(z) = Ok("Z")` or `Err(Overflow)`, `Float::from_T_prec(z, p) = (Z, o)`, or
`Float::from_T_prec_round(z, p, rm) = (Z, o)`, for a natural or an integer `z` (printed in
decimal) and `T` its type name: exact conversion, or rounding to `p` bits, fitted into the
dialect's range. -/
def checkFloatFromInteger (typeName : String) (line : String) : Verdict := do
  match functionCall line (typed s!"from_{typeName}_prec_round"),
      functionCall line (typed s!"from_{typeName}_prec"), functionCall line (typed "try_from") with
  | some ([z, p, rm], res), _, _ =>
    let z ← expect "z" (parseAzInt z)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult s!"from_{typeName}_prec_round"
      (fun m =>
        FloatDialect.fit (AzBigExpFloat.setPrecRound (AzBigExpFloat.ofAzInt z) p m) p m true)
      rm
    expectFloatPair s!"from_{typeName}_prec_round" computed printed
  | _, some ([z, p], res), _ =>
    let z ← expect "z" (parseAzInt z)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult s!"from_{typeName}_prec"
      (fun m =>
        FloatDialect.fit (AzBigExpFloat.setPrecRound (AzBigExpFloat.ofAzInt z) p m) p m true)
      (.mode .Nearest)
    expectFloatPair s!"from_{typeName}_prec" computed printed
  | _, _, some ([z], res) =>
    let z ← expect "z" (parseAzInt z)
    let exact : Fl := ofBigF (AzBigExpFloat.ofAzInt z)
    -- beyond the dialect's range, the exact value overflows to an infinity
    let overflows := (FloatDialect.big exact).isInfinite
    let printed ← expect "result" (parseResult res)
    match printed with
    | none =>
      if overflows then pure ()
      else disagree s!"try_from: Azurite computed {FloatDialect.toHexString exact}, Malachite \
        printed an error"
    | some s =>
      -- the float is printed as a quoted string
      let s := trim s
      if !(s.startsWith "\"" && s.endsWith "\"") then fail "the result is not a quoted string"
      let z ← expect "Z" (parseFloat (dropRightChars (dropChars s 1) 1))
      if overflows then
        disagree "try_from: the value is beyond Malachite's range, but Malachite printed one"
      else expectFloat "try_from" exact z
  | _, _, _ => fail s!"not a from_{typeName} line"

def checkFloatFromNatural : String → Verdict := checkFloatFromInteger "natural"

def checkFloatFromIntegerValue : String → Verdict := checkFloatFromInteger "integer"

/-- `Float::from(0x7b) = Z` for an unsigned machine integer, printed in hexadecimal: exact. -/
def checkFloatFromUnsigned (line : String) : Verdict := do
  let (args, res) ← expect "a `Float::from(u) = Z` line" (functionCall line (typed "from"))
  let u ← match args with
    | [u] => expect "u" (parseHexNatural u)
    | _ => fail "Float::from takes one argument"
  let z ← expect "Z" (parseFloat res)
  expectFloat "from" (ofBigF (AzBigExpFloat.ofAzInt u.toAzInt)) z

/-- `Float::from_rational_prec(q, p) = (Z, o)` or `Float::from_rational_prec_round(q, p, rm) =
(Z, o)`: `ofAzRatRound`. -/
def checkFloatFromRational (line : String) : Verdict := do
  match functionCall line (typed "from_rational_prec_round"),
      functionCall line (typed "from_rational_prec") with
  | some ([q, p, rm], res), _ =>
    let q ← expect "q" (parseAzRat q)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult "from_rational_prec_round" (FloatDialect.ofAzRatRound q p) rm
    expectFloatPair "from_rational_prec_round" computed printed
  | _, some ([q, p], res) =>
    let q ← expect "q" (parseAzRat q)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ←
      roundedResult "from_rational_prec" (FloatDialect.ofAzRatRound q p) (.mode .Nearest)
    expectFloatPair "from_rational_prec" computed printed
  | _, _ => fail "not a from_rational line"

/-- Reads `Float::{name}_prec_round[_ref](q, a…, p, rm) = r` and
`Float::{name}_prec[_ref](q, a…, p) = r`, functions of a `Rational` and `n` further arguments
(read by `parseLead`; the `_ref` forms print `&q`), as the method, `q`, `a`, `p`, the rounding mode
(`Nearest` when none is printed), and the printed result `r`. -/
def readFloatOfRationalLine {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α) (line : String) :
    Except Failure (String × AzRat × α × Nat × Rounding × String) := do
  let pr := typed s!"{name}_prec_round"
  let pl := typed s!"{name}_prec"
  let (method, args, res) ←
    match functionCall line pr, functionCall line s!"{pr}_ref",
        functionCall line pl, functionCall line s!"{pl}_ref" with
    | some (args, res), _, _, _ | _, some (args, res), _, _ => pure (pr, args, res)
    | _, _, some (args, res), _ | _, _, _, some (args, res) => pure (pl, args, res)
    | _, _, _, _ => fail s!"not a {name} line"
  let (q, args) ← match args with
    | q :: args => pure (q, args)
    | [] => fail s!"{method}: unexpected arguments"
  if args.length < n then fail s!"{method}: unexpected arguments"
  let a ← expect "leading arguments" (parseLead (args.take n))
  let (p, rm) ← match args.drop n with
    | [p, rm] => pure (p, some rm)
    | [p] => pure (p, none)
    | _ => fail s!"{method}: unexpected arguments"
  let q ← expect "q" (parseAzRat (stripRef q))
  let p ← expect "precision" (parseNat p)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  pure (method, q, a, p, rm, res)

/-- `Float::{name}_prec_round[_ref](q, a…, p, rm) = (x, o)` and
`Float::{name}_prec[_ref](q, a…, p) = (x, o)`, as `readFloatOfRationalLine` reads them, against
`f q a p rm`. -/
def checkFloatOfRationalArgsWith {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α)
    (f : AzRat → α → Nat → RoundingMode → Fl × Ordering) (line : String) : Verdict := do
  let (method, q, a, p, rm, res) ← readFloatOfRationalLine name n parseLead line
  let computed ← roundedResult method (f q a p) rm
  expectFloatPair method computed (← parseFloatPair res)

/-- `checkFloatOfRationalArgsWith` for a function with two results, such as `sin_cos_rational`,
printed `(x, y, o_x, o_y)`. -/
def checkFloatOfRationalArgsWith₂ {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α)
    (f : AzRat → α → Nat → RoundingMode → (Fl × Ordering) × (Fl × Ordering))
    (line : String) : Verdict := do
  let (method, q, a, p, rm, res) ← readFloatOfRationalLine name n parseLead line
  expectFloatPairs method (← roundedResults method (f q a p) rm) res

/-- `checkFloatOfRationalArgsWith` with no arguments after `q`. -/
def checkFloatOfRational (name : String) (f : AzRat → Nat → RoundingMode → Fl × Ordering) :
    String → Verdict :=
  checkFloatOfRationalArgsWith name 0 (fun _ => some ()) (fun q _ => f q)

/-- `checkFloatOfRationalArgsWith₂` with no arguments after `q`. -/
def checkFloatOfRational₂ (name : String)
    (f : AzRat → Nat → RoundingMode → (Fl × Ordering) × (Fl × Ordering)) :
    String → Verdict :=
  checkFloatOfRationalArgsWith₂ name 0 (fun _ => some ()) (fun q _ => f q)

/-- `Float::sqrt_rational_prec_round(q, p, rm)`: `sqrtRatPrecRound`. -/
def checkFloatSqrtRational : String → Verdict :=
  checkFloatOfRational "sqrt_rational" FloatDialect.sqrtRatPrecRound

/-- `Float::reciprocal_sqrt_rational_prec_round(q, p, rm)`: `rsqrtRatPrecRound`. -/
def checkFloatReciprocalSqrtRational : String → Verdict :=
  checkFloatOfRational "reciprocal_sqrt_rational" FloatDialect.rsqrtRatPrecRound

/-! ### Fused multiply-add and multiply-subtract -/

/-- The text inside the first balanced pair of parentheses of `s`, starting at its first `(`, and
the rest of `s` after the closing one. -/
def splitParenthesized (s : String) : Option (String × String) := Id.run do
  let cs := s.toList
  let some start := cs.findIdx? (· == '(') | return none
  let mut depth := 0
  let mut i := start
  for c in cs.drop start do
    if c == '(' then depth := depth + 1
    else if c == ')' then
      depth := depth - 1
      if depth == 0 then
        return some (String.ofList ((cs.drop (start + 1)).take (i - start - 1)),
          String.ofList (cs.drop (i + 1)))
    i := i + 1
  return none

/-- The `o` of an assignment line `x := x₀; x.f(…) = o; x = r`, or `none` when the call returns
nothing (`x.f(…); x = r`). -/
def assignOrdering (line : String) : Option String :=
  match line.splitOn "; " with
  | [_, b, _] => match b.splitOn ") = " with
    | [_, o] => some (trim o)
    | _ => none
  | _ => none

/-- A `Float` fused operation `name` (`add_mul` or `sub_mul`) in any of the demos' shapes:
`(x).method(y, z, …) = r` or `x := x; x.method(y, z, …); x = r`, where the method is `name`
followed by any of `_prec`, `_round`, `_assign`, and the `_val_ref`-style suffixes. Which of the
precision and rounding mode follow `y` and `z` is read off the method name; the precision defaults
to the largest of the operands' and the mode to `Nearest`. A result printed with its `Ordering` is
compared with it. -/
def checkFloatFusedWith {α : Type} (name : String) (altName : String)
    (parseZ : String → Option α) (defaultPrec : Fl → Fl → α → Nat)
    (f : Fl → Fl → α → Nat → RoundingMode → Fl × Ordering) (line : String) :
    Verdict := do
  let (x, method, args, res, withOrdering) ← if line.startsWith "x := " then
      match line.splitOn "; " with
      | [a, b, c] =>
        if !(b.startsWith "x." && c.startsWith "x = ") then fail "not an assignment line"
        let call := dropChars b 2
        let some (args, _) := splitParenthesized call | fail "not a method call"
        pure (dropChars a 5, (call.splitOn "(").headD "", args, dropChars c 4, false)
      | _ => fail "not an assignment line"
    else do
      let (lhs, rhs) ← expect "an `x.f(…) = r` line" (splitEquals line)
      let some (x, rest) := splitParenthesized lhs | fail "no receiver"
      if !rest.startsWith "." then fail "not a method call"
      let call := dropChars rest 1
      let some (args, _) := splitParenthesized call | fail "not a method call"
      pure (x, (call.splitOn "(").headD "", args, rhs, (trim rhs).startsWith "(")
  let base ← if method == altName || method.startsWith s!"{altName}_" then pure altName
    else if method == name || method.startsWith s!"{name}_" then pure name
    else fail s!"not a {name} line"
  let tags := (dropChars method base.length).splitOn "_"
  let hasPrec := tags.contains "prec"
  let hasRound := tags.contains "round"
  let args := splitArgs args
  let x ← expect "x" (parseFloat (stripRef x))
  let (y, z, p, rm) ← match args, hasPrec, hasRound with
    | [y, z, p, rm], true, true => pure (y, z, some p, some rm)
    | [y, z, p], true, false => pure (y, z, some p, none)
    | [y, z, rm], false, true => pure (y, z, none, some rm)
    | [y, z], false, false => pure (y, z, none, none)
    | _, _, _ => fail s!"{method}: wrong number of arguments"
  let y ← expect "y" (parseFloat y)
  let z ← expect "z" (parseZ z)
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure (defaultPrec x y z)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult name (f x y z p) rm
  if withOrdering then expectFloatPair method computed (← parseFloatPair res)
  else
    expectFloat method computed.1 (← expect "r" (parseFloat res))
    match assignOrdering line with
    | some o =>
      let o ← expect "ordering" (parseOrdering o)
      if computed.2 != o then
        disagree s!"{method}: Azurite computed {orderingName computed.2}, Malachite printed \
          {orderingName o}"
    | none => pure ()

/-! ### The arithmetic-geometric mean -/

/-- The AGM of a float `x` and a `y` of type `α`, in all of Malachite's shapes: `agm(x, y) = r`,
`(x).{name}[_prec][_round][_val_ref|_ref_val|_ref_ref](y[, p][, rm]) = (r, o)`, and the
assignments `x := x; x.{name}[…]_assign[_ref](y[, p][, rm]) = o; x = r` and
`x := x; x.agm_assign(y); x = r`. The precision defaults to `defaultPrec x y`, the mode to
`Nearest`. -/
def checkFloatAgmWith {α : Type} (name : String) (parseY : String → Option α)
    (defaultPrec : Fl → α → Nat) (f : Fl → α → Nat → RoundingMode → Fl × Ordering)
    (plain : String := "agm") (line : String) : Verdict := do
  if line.startsWith s!"{plain}(" then
    let some (args, res) := functionCall line plain | fail s!"not a `{plain}(x, y) = r` line"
    let (x, y) ← match args with
      | [x, y] => pure (x, y)
      | _ => fail s!"{plain} takes two arguments"
    let x ← expect "x" (parseFloat (stripRef x))
    let y ← expect "y" (parseY (stripRef y))
    let computed ← roundedResult plain (f x y (defaultPrec x y)) (.mode .Nearest)
    expectFloat plain computed.1 (← expect "r" (parseFloat res))
  else
  let (x, method, args, res, withOrdering) ← if line.startsWith "x := " then
      match line.splitOn "; " with
      | [a, b, c] =>
        if !(b.startsWith "x." && c.startsWith "x = ") then fail "not an assignment line"
        let call := dropChars b 2
        let some (args, _) := splitParenthesized call | fail "not a method call"
        pure (dropChars a 5, (call.splitOn "(").headD "", args, dropChars c 4, false)
      | _ => fail "not an assignment line"
    else do
      let (lhs, rhs) ← expect "an `x.f(…) = r` line" (splitEquals line)
      let some (x, rest) := splitParenthesized lhs | fail "no receiver"
      if !rest.startsWith "." then fail "not a method call"
      let call := dropChars rest 1
      let some (args, _) := splitParenthesized call | fail "not a method call"
      pure (x, (call.splitOn "(").headD "", args, rhs, (trim rhs).startsWith "(")
  let base ← if method == name || method.startsWith s!"{name}_" then pure name
    else if method == s!"{plain}_assign" then pure plain
    else fail s!"not a {name} line"
  let tags := (dropChars method base.length).splitOn "_"
  let hasPrec := tags.contains "prec"
  let hasRound := tags.contains "round"
  let (y, p, rm) ← match splitArgs args, hasPrec, hasRound with
    | [y, p, rm], true, true => pure (y, some p, some rm)
    | [y, p], true, false => pure (y, some p, none)
    | [y, rm], false, true => pure (y, none, some rm)
    | [y], false, false => pure (y, none, none)
    | _, _, _ => fail s!"{method}: wrong number of arguments"
  let x ← expect "x" (parseFloat (stripRef x))
  let y ← expect "y" (parseY (stripRef y))
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure (defaultPrec x y)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult method (f x y p) rm
  if withOrdering then expectFloatPair method computed (← parseFloatPair res)
  else
    expectFloat method computed.1 (← expect "r" (parseFloat res))
    match assignOrdering line with
    | some o =>
      let o ← expect "ordering" (parseOrdering o)
      if computed.2 != o then
        disagree s!"{method}: Azurite computed {orderingName computed.2}, Malachite printed \
          {orderingName o}"
    | none => pure ()

/-- `Float`'s `agm` family, against `AzFloat.agmPrecRound`. -/
def checkFloatAgm : String → Verdict :=
  checkFloatAgmWith "agm" parseFloat maxPrec FloatDialect.agmPrecRound

/-- `Float`'s `agm_float_rational` family and `agm` with a `Rational`, against
`AzFloat.agmFloatRatPrecRound`; the default precision is `x`'s. -/
def checkFloatAgmFloatRational : String → Verdict :=
  checkFloatAgmWith "agm_float_rational" parseAzRat (fun x _ => precOf x)
    FloatDialect.agmFloatRatPrecRound

/-- A function of a `Rational` and another argument, read by `parseY`, returning a float, in
Malachite's shapes `{pre}[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) = (r, o)`, where `pre`
ends in `_prec`, against `f`. -/
def checkFloatRationalAndWith {α : Type} (pre : String) (parseY : String → Option α)
    (f : AzRat → α → Nat → RoundingMode → Fl × Ordering) (line : String) : Verdict := do
  let (lhs, rhs) ← expect s!"a `{pre}(…) = (r, o)` line" (splitEquals line)
  if !lhs.startsWith pre then fail s!"not a {pre} line"
  let method := (lhs.splitOn "(").headD ""
  let some (args, _) := splitParenthesized lhs | fail "not a function call"
  let hasRound := ((dropChars method pre.length).splitOn "_").contains "round"
  let (x, y, p, rm) ← match splitArgs args, hasRound with
    | [x, y, p, rm], true => pure (x, y, p, some rm)
    | [x, y, p], false => pure (x, y, p, none)
    | _, _ => fail s!"{method}: wrong number of arguments"
  let x ← expect "x" (parseAzRat (stripRef x))
  let y ← expect "y" (parseY (stripRef y))
  let p ← expect "precision" (parseNat p)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult method (f x y p) rm
  expectFloatPair method computed (← parseFloatPair rhs)

/-- `checkFloatRationalAndWith` for a function of two `Rational`s. -/
def checkFloatRationalPairWith (pre : String)
    (f : AzRat → AzRat → Nat → RoundingMode → Fl × Ordering) : String → Verdict :=
  checkFloatRationalAndWith pre parseAzRat f

/-- `Float::agm_rational_prec[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) = (r, o)`, against
`AzFloat.agmRatPrecRound`. -/
def checkFloatAgmRational : String → Verdict :=
  checkFloatRationalPairWith "agm_rational_prec" FloatDialect.agmRatPrecRound

/-- `Float`'s `beta` family, against `AzFloat.betaPrecRound`. -/
def checkFloatBeta : String → Verdict :=
  checkFloatAgmWith "beta" parseFloat maxPrec FloatDialect.betaPrecRound (plain := "beta")

/-- `Float`'s `beta_float_rational` family and `beta` with a `Rational`, against
`AzFloat.betaFloatRatPrecRound`; the default precision is `x`'s. -/
def checkFloatBetaFloatRational : String → Verdict :=
  checkFloatAgmWith "beta_float_rational" parseAzRat (fun x _ => precOf x)
    FloatDialect.betaFloatRatPrecRound (plain := "beta")

/-- `Float::beta_rational_prec[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) = (r, o)`,
against `AzFloat.betaRatPrecRound`. -/
def checkFloatBetaRational : String → Verdict :=
  checkFloatRationalPairWith "beta_rational_prec" FloatDialect.betaRatPrecRound

/-- `Float`'s `ln_beta` family, against `AzFloat.lnBetaPrecRound`. -/
def checkFloatLnBeta : String → Verdict :=
  checkFloatAgmWith "ln_beta" parseFloat maxPrec FloatDialect.lnBetaPrecRound (plain := "ln_beta")

/-- `Float`'s `ln_beta_float_rational` family and `ln_beta` with a `Rational`, against
`AzFloat.lnBetaFloatRatPrecRound`; the default precision is `x`'s. -/
def checkFloatLnBetaFloatRational : String → Verdict :=
  checkFloatAgmWith "ln_beta_float_rational" parseAzRat (fun x _ => precOf x)
    FloatDialect.lnBetaFloatRatPrecRound (plain := "ln_beta")

/-- `Float::ln_beta_rational_prec[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) = (r, o)`,
against `AzFloat.lnBetaRatPrecRound`. -/
def checkFloatLnBetaRational : String → Verdict :=
  checkFloatRationalPairWith "ln_beta_rational_prec" FloatDialect.lnBetaRatPrecRound

/-- `Float`'s `pochhammer` family, against `AzFloat.pochhammerPrecRound`; the default precision is
`x`'s. -/
def checkFloatPochhammer : String → Verdict :=
  checkFloatAgmWith "pochhammer" parseNat (fun x _ => precOf x) FloatDialect.pochhammerPrecRound
    (plain := "pochhammer")

/-- `Float::pochhammer_rational_prec[_round][_val_ref|_ref_val|_ref_ref](q, n, p[, rm]) = (r, o)`,
against `AzFloat.pochhammerRatPrecRound`. -/
def checkFloatPochhammerRational : String → Verdict :=
  checkFloatRationalAndWith (typed "pochhammer_rational_prec") parseNat
    FloatDialect.pochhammerRatPrecRound

/-- `Float`'s `falling_factorial` family, against `AzFloat.fallingFactorialPrecRound`; the default
precision is `x`'s. -/
def checkFloatFallingFactorial : String → Verdict :=
  checkFloatAgmWith "falling_factorial" parseNat (fun x _ => precOf x)
    FloatDialect.fallingFactorialPrecRound (plain := "falling_factorial")

/-- `Float::falling_factorial_rational_prec[_round][_val_ref|_ref_val|_ref_ref](q, n, p[, rm]) =
(r, o)`, against `AzFloat.fallingFactorialRatPrecRound`. -/
def checkFloatFallingFactorialRational : String → Verdict :=
  checkFloatRationalAndWith (typed "falling_factorial_rational_prec") parseNat
    FloatDialect.fallingFactorialRatPrecRound

/-- `Float`'s `generalized_pochhammer` family, against `AzFloat.genPochhammerPrecRound`. -/
def checkFloatGeneralizedPochhammer : String → Verdict :=
  checkFloatAgmWith "generalized_pochhammer" parseFloat maxPrec FloatDialect.genPochhammerPrecRound
    (plain := "generalized_pochhammer")

/-- `Float::generalized_pochhammer_rational_prec[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) =
(r, o)`, against `AzFloat.genPochhammerRatPrecRound`. -/
def checkFloatGeneralizedPochhammerRational : String → Verdict :=
  checkFloatRationalPairWith "generalized_pochhammer_rational_prec"
    FloatDialect.genPochhammerRatPrecRound

/-- `Float`'s `polygamma` family, against `AzFloat.polygammaPrecRound`; the default precision is
`x`'s. -/
def checkFloatPolygamma : String → Verdict :=
  checkFloatAgmWith "polygamma" parseNat (fun x _ => precOf x)
    (fun x n => FloatDialect.polygammaPrecRound n x) (plain := "polygamma")

/-- `Float::polygamma_rational_prec[_round][_val_ref|_ref_val|_ref_ref](q, n, p[, rm]) = (r, o)`,
against `AzFloat.polygammaRatPrecRound`. -/
def checkFloatPolygammaRational : String → Verdict :=
  checkFloatRationalAndWith (typed "polygamma_rational_prec") parseNat
    (fun q n => FloatDialect.polygammaRatPrecRound n q)

/-- The line without the sign that it prints, which is its only `true` or `false`, and the sign:
`(r, s, o)` becomes `(r, o)`, `(r, s)` becomes `r`, and for the assignments, `(s, o)` becomes `o` and
` = s;` becomes `;`. -/
def withoutSign (line : String) : Option (String × Bool) :=
  [true, false].findSome? fun s =>
    match line.splitOn s!"{s}" with
    | [a, b] =>
      let drop (n : Nat) (t : String) := dropRightChars t n
      if a.endsWith ", " && b.startsWith ", " then some (a ++ dropChars b 2, s)
      else if a.endsWith "= (" && b.startsWith ", " then
        match (dropChars b 2).splitOn ");" with
        | [o, rest] => some (drop 1 a ++ o ++ ";" ++ rest, s)
        | _ => none
      else if a.endsWith " = " && b.startsWith ";" then some (drop 3 a ++ b, s)
      else if a.endsWith ", " && b == ")" then
        match a.splitOn " = (" with
        | [l, r] => some (l ++ " = " ++ drop 2 r, s)
        | _ => none
      else none
    | _ => none

/-- Checks a line that prints a sign with `check`, which reads the line without it. If Azurite's sign
is a different one, `f` returns a result that disagrees with every line. -/
def checkSigned {α β : Type} (check : (α → β → Nat → RoundingMode → Fl × Ordering) → String → Verdict)
    (f : α → β → Nat → RoundingMode → (Fl × Ordering) × Bool) (line : String) : Verdict := do
  let some (line, printed) := withoutSign line | fail "the sign is not printed"
  let marked := fun x y p mode =>
    let (r, s) := f x y p mode
    if s == printed then r else (r.1, if r.2 == .eq then .lt else r.2.swap)
  match check marked line with
  | .ok v => .ok v
  | e =>
    match check (fun x y p mode => (f x y p mode).1) line with
    | .ok _ => disagree s!"Azurite computed the sign {!printed}, Malachite printed {printed}"
    | _ => e

/-- `Float`'s `ln_abs_beta` family, against `AzFloat.lnAbsBetaPrecRound`, with the sign. -/
def checkFloatLnAbsBeta : String → Verdict :=
  checkSigned (fun f => checkFloatAgmWith "ln_abs_beta" parseFloat maxPrec f (plain := "ln_abs_beta"))
    FloatDialect.lnAbsBetaPrecRound

/-- `Float`'s `ln_abs_beta_float_rational` family and `ln_abs_beta` with a `Rational`, against
`AzFloat.lnAbsBetaFloatRatPrecRound`, with the sign. -/
def checkFloatLnAbsBetaFloatRational : String → Verdict :=
  checkSigned (fun f => checkFloatAgmWith "ln_abs_beta_float_rational" parseAzRat
    (fun x _ => precOf x) f (plain := "ln_abs_beta")) FloatDialect.lnAbsBetaFloatRatPrecRound

/-- `Float`'s `ln_abs_beta_rational_prec` family, against `AzFloat.lnAbsBetaRatPrecRound`, with the
sign. -/
def checkFloatLnAbsBetaRational : String → Verdict :=
  checkSigned (checkFloatRationalPairWith "ln_abs_beta_rational_prec")
    FloatDialect.lnAbsBetaRatPrecRound

/-! ### The hypotenuse -/

/-- `Float`'s `hypot` family, against `AzFloat.hypotPrecRound`; the default precision is the larger
of the two. The two libraries differ in one special case: Malachite follows C99 and IEEE 754, under
which an infinite operand gives `+∞` even when the other is `NaN`, while Azurite gives `NaN`
whenever either operand is `NaN`. So when an operand is infinite, the expected result is Azurite's
`hypot(x, x)` for that operand, `+∞`. -/
def checkFloatHypot : String → Verdict :=
  checkFloatAgmWith "hypot" parseFloat maxPrec (plain := "hypot") fun x y p rm =>
    if (FloatDialect.big x).isInfinite then FloatDialect.hypotPrecRound x x p rm
    else if (FloatDialect.big y).isInfinite then FloatDialect.hypotPrecRound y y p rm
    else FloatDialect.hypotPrecRound x y p rm

/-- `Float`'s `hypot_float_rational` family, and `hypot` with a `Rational`, against
`AzFloat.hypotFloatRatPrecRound`; the default precision is `x`'s. -/
def checkFloatHypotFloatRational : String → Verdict :=
  checkFloatAgmWith "hypot_float_rational" parseAzRat (fun x _ => precOf x)
    FloatDialect.hypotFloatRatPrecRound (plain := "hypot")

/-- `Float::hypot_rational_prec[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) = (r, o)`,
against `AzFloat.hypotRatPrecRound`. -/
def checkFloatHypotRational : String → Verdict :=
  checkFloatRationalPairWith "hypot_rational_prec" FloatDialect.hypotRatPrecRound

/-! ### Logarithms -/

/-- Reads a unary operation with `n` leading arguments (read by `parseLead`) in all of Malachite's
shapes: `(x).{name}(a…) = r`, `(x).{name}_prec[_round][_ref](a…, p[, rm]) = (r, o)`,
`(x).{name}_round[_ref](a…, rm) = (r, o)`, and the assignments
`x := x; x.{name}[…]_assign(a…, …) = o; x = r` (or with no `= o`). Only the tags `prec`, `round`,
`ref`, and `assign` may follow the name, so `ln` does not match `ln_1_plus_x`. The precision
defaults to `defaultPrec x a` (`x`'s when it is `none`) and the mode to `Nearest`. A method named
in `aliases` (such as the trait method `log_base` for `log_base_float_base`) is read as `name` with
no tags. Returns the method, `x`, `a`, `p`, the rounding mode, the printed result `r`, and whether
`r` is printed with an ordering. -/
def readFloatUnaryLine {α : Type} (name : String) (n : Nat) (parseLead : List String → Option α)
    (line : String) (aliases : List String := [])
    (defaultPrec : Option (Fl → α → Nat) := none) :
    Except Failure (String × Fl × α × Nat × Rounding × String × Bool) := do
  let (x, method, args, res, withOrdering) ← if line.startsWith "x := " then
      match line.splitOn "; " with
      | [a, b, c] =>
        if !(b.startsWith "x." && c.startsWith "x = ") then fail "not an assignment line"
        let call := dropChars b 2
        let some (args, _) := splitParenthesized call | fail "not a method call"
        pure (dropChars a 5, (call.splitOn "(").headD "", args, dropChars c 4, false)
      | _ => fail "not an assignment line"
    else do
      let (lhs, rhs) ← expect "an `x.f(…) = r` line" (splitEquals line)
      let some (x, rest) := splitParenthesized lhs | fail "no receiver"
      if !rest.startsWith "." then fail "not a method call"
      let call := dropChars rest 1
      let some (args, _) := splitParenthesized call | fail "not a method call"
      pure (x, (call.splitOn "(").headD "", args, rhs, (trim rhs).startsWith "(")
  let method := if aliases.contains method then name else method
  if !(method == name || method.startsWith s!"{name}_") then fail s!"not a {name} line"
  let tags := ((dropChars method name.length).splitOn "_").filter (· != "")
  if !tags.all (fun t => ["prec", "round", "ref", "assign"].contains t) then
    fail s!"not a {name} line"
  let hasPrec := tags.contains "prec"
  let hasRound := tags.contains "round"
  let args := splitArgs args
  if args.length < n then fail s!"{method}: wrong number of arguments"
  let a ← expect "leading arguments" (parseLead (args.take n))
  let (p, rm) ← match args.drop n, hasPrec, hasRound with
    | [p, rm], true, true => pure (some p, some rm)
    | [p], true, false => pure (some p, none)
    | [rm], false, true => pure (none, some rm)
    | [], false, false => pure (none, none)
    | _, _, _ => fail s!"{method}: wrong number of arguments"
  let x ← expect "x" (parseFloat (stripRef x))
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure <| match defaultPrec with
      | some d => d x a
      | none => precOf x
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  pure (method, x, a, p, rm, res, withOrdering)

/-- A unary operation in the shapes `readFloatUnaryLine` reads, against `f x a p rm`. -/
def checkFloatUnaryArgsWith {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α)
    (f : Fl → α → Nat → RoundingMode → Fl × Ordering) (line : String)
    (aliases : List String := []) (defaultPrec : Option (Fl → α → Nat) := none) :
    Verdict := do
  let (method, x, a, p, rm, res, withOrdering) ←
    readFloatUnaryLine name n parseLead line aliases defaultPrec
  let computed ← roundedResult method (f x a p) rm
  if withOrdering then expectFloatPair method computed (← parseFloatPair res)
  else
    expectFloat method computed.1 (← expect "r" (parseFloat res))
    match assignOrdering line with
    | some o =>
      let o ← expect "ordering" (parseOrdering o)
      if computed.2 != o then
        disagree s!"{method}: Azurite computed {orderingName computed.2}, Malachite printed \
          {orderingName o}"
    | none => pure ()

/-- `checkFloatUnaryArgsWith` for an operation with two results, such as `sin_cos`, printed
`(r, s, o_r, o_s)`, or `(r, s)` with no orderings; its assignments are not read. -/
def checkFloatUnaryArgsWith₂ {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α)
    (f : Fl → α → Nat → RoundingMode → (Fl × Ordering) × (Fl × Ordering))
    (line : String) : Verdict := do
  if line.startsWith "x := " then fail s!"{name}: assignments are not read"
  let (method, x, a, p, rm, res, _) ← readFloatUnaryLine name n parseLead line
  expectFloatPairs method (← roundedResults method (f x a p) rm) res

/-- `checkFloatUnaryArgsWith₂` with no leading arguments. -/
def checkFloatUnaryWith₂ (name : String)
    (f : Fl → Nat → RoundingMode → (Fl × Ordering) × (Fl × Ordering)) :
    String → Verdict :=
  checkFloatUnaryArgsWith₂ name 0 (fun _ => some ()) (fun x _ => f x)

/-- `checkFloatUnaryArgsWith` with no leading arguments. -/
def checkFloatUnaryWith (name : String) (f : Fl → Nat → RoundingMode → Fl × Ordering) :
    String → Verdict :=
  checkFloatUnaryArgsWith name 0 (fun _ => some ()) (fun x _ => f x)

/-- `checkFloatUnaryArgsWith` with one leading integer argument, the `pow` of the
`log_base_power_of_2` families. -/
def checkFloatUnaryPowWith (name : String)
    (f : Fl → AzInt → Nat → RoundingMode → Fl × Ordering) : String → Verdict :=
  checkFloatUnaryArgsWith name 1 (fun | [k] => parseAzInt k | _ => none) f

/-- `Float`'s `ln` family, against `AzFloat.lnPrecRound`. -/
def checkFloatLn : String → Verdict := checkFloatUnaryWith "ln" FloatDialect.lnPrecRound

/-- `Float`'s `ln_1_plus_x` family, against `AzFloat.lnP1PrecRound`. Malachite's
`ln_1_plus_x(-0.0)` is `-0.0`, where Azurite, with no signed zero, gives `0`. -/
def checkFloatLn1PlusX : String → Verdict :=
  checkFloatUnaryWith "ln_1_plus_x" FloatDialect.lnP1PrecRound

/-- `Float::ln_rational_prec[_round][_ref](q, p[, rm]) = (r, o)` and
`ln_unsigned_prec[_round](n, p[, rm]) = (r, o)`, against `AzFloat.lnRatPrecRound`. -/
def checkFloatLnRational (line : String) : Verdict := do
  if line.startsWith "ln_unsigned_prec" then
    let (method, args, res) ←
      match functionCall line "ln_unsigned_prec_round", functionCall line "ln_unsigned_prec" with
      | some (args, res), _ => pure ("ln_unsigned_prec_round", args, res)
      | _, some (args, res) => pure ("ln_unsigned_prec", args, res)
      | _, _ => fail "not an ln_unsigned line"
    let (n, p, rm) ← match args with
      | [n, p, rm] => pure (n, p, some rm)
      | [n, p] => pure (n, p, none)
      | _ => fail s!"{method}: unexpected arguments"
    let n ← expect "n" (parseAzRat n)
    let p ← expect "precision" (parseNat p)
    let rm ← match rm with
      | some rm => expect "rounding mode" (parseRounding rm)
      | none => pure (.mode .Nearest)
    let computed ← roundedResult method (FloatDialect.lnRatPrecRound n p) rm
    expectFloatPair method computed (← parseFloatPair res)
  else checkFloatOfRational "ln_rational" FloatDialect.lnRatPrecRound line

/-- `Float`'s `log_base_2` family, against `AzFloat.log2PrecRound`. -/
def checkFloatLogBase2 : String → Verdict :=
  checkFloatUnaryWith "log_base_2" FloatDialect.log2PrecRound

/-- `Float`'s `log_base_2_1_plus_x` family, against `AzFloat.log2P1PrecRound`. -/
def checkFloatLogBase21PlusX : String → Verdict :=
  checkFloatUnaryWith "log_base_2_1_plus_x" FloatDialect.log2P1PrecRound

/-- `Float::log_base_2_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.log2RatPrecRound`. -/
def checkFloatLogBase2Rational : String → Verdict :=
  checkFloatOfRational "log_base_2_rational" FloatDialect.log2RatPrecRound

/-- `Float`'s `log_base_10` family, against `AzFloat.log10PrecRound`. -/
def checkFloatLogBase10 : String → Verdict :=
  checkFloatUnaryWith "log_base_10" FloatDialect.log10PrecRound

/-- `Float`'s `log_base_10_1_plus_x` family, against `AzFloat.log10P1PrecRound`. -/
def checkFloatLogBase101PlusX : String → Verdict :=
  checkFloatUnaryWith "log_base_10_1_plus_x" FloatDialect.log10P1PrecRound

/-- `Float::log_base_10_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.log10RatPrecRound`. -/
def checkFloatLogBase10Rational : String → Verdict :=
  checkFloatOfRational "log_base_10_rational" FloatDialect.log10RatPrecRound

/-- `Float`'s `log_base_power_of_2` family, against `AzFloat.logBasePow2PrecRound`. -/
def checkFloatLogBasePowerOf2 : String → Verdict :=
  checkFloatUnaryPowWith "log_base_power_of_2" FloatDialect.logBasePow2PrecRound

/-- `Float`'s `log_base_power_of_2_1_plus_x` family, against `AzFloat.logBasePow2P1PrecRound`. -/
def checkFloatLogBasePowerOf21PlusX : String → Verdict :=
  checkFloatUnaryPowWith "log_base_power_of_2_1_plus_x" FloatDialect.logBasePow2P1PrecRound

/-- `Float::log_base_power_of_2_rational_prec[_round][_ref](q, k, p[, rm]) = (r, o)`, against
`AzFloat.logBasePow2RatPrecRound`. -/
def checkFloatLogBasePowerOf2Rational : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_power_of_2_rational" 1
    (fun | [k] => parseAzInt k | _ => none) FloatDialect.logBasePow2RatPrecRound

/-- A 64-bit natural base, the `base` of the `log_base` families. -/
def parseLogBase : List String → Option UInt64
  | [b] => (parseNat b).bind fun n => if n < 2 ^ 64 then some n.toUInt64 else none
  | _ => none

/-- `Float`'s `log_base` family, against `AzFloat.logBasePrecRound`. -/
def checkFloatLogBase : String → Verdict :=
  checkFloatUnaryArgsWith "log_base" 1 parseLogBase FloatDialect.logBasePrecRound

/-- `Float`'s `log_base_1_plus_x` family, against `AzFloat.logBaseP1PrecRound`. -/
def checkFloatLogBase1PlusX : String → Verdict :=
  checkFloatUnaryArgsWith "log_base_1_plus_x" 1 parseLogBase FloatDialect.logBaseP1PrecRound

/-- `Float::log_base_rational_prec[_round][_ref](q, b, p[, rm]) = (r, o)`, against
`AzFloat.logBaseRatPrecRound`. -/
def checkFloatLogBaseRational : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_rational" 1 parseLogBase FloatDialect.logBaseRatPrecRound

/-- A single `Float` argument, possibly printed by reference. -/
def parseFloatArg : List String → Option Fl
  | [b] => parseFloat (stripRef b)
  | _ => none

/-- `Float`'s `log_base_float_base` family and the trait method `log_base` with a `Float` base,
against `AzFloat.logBaseFloatPrecRound`. -/
def checkFloatLogBaseFloatBase (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_float_base" 1 parseFloatArg
    (fun x b => FloatDialect.logBaseFloatPrecRound x b) line ["log_base"]

/-- `Float`'s `log_base_float_base_1_plus_x` family and the trait method `log_base_1_plus_x` with
a `Float` base, against `AzFloat.logBaseFloatP1PrecRound`. -/
def checkFloatLogBaseFloatBase1PlusX (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_float_base_1_plus_x" 1 parseFloatArg
    (fun x b => FloatDialect.logBaseFloatP1PrecRound x b) line ["log_base_1_plus_x"]

/-- `Float::log_base_rational_float_base_prec[_round](q, b, p[, rm]) = (r, o)`, against
`AzFloat.logBaseRatFloatPrecRound`. -/
def checkFloatLogBaseRationalFloatBase : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_rational_float_base" 1 parseFloatArg
    FloatDialect.logBaseRatFloatPrecRound

/-- A single `Rational` argument, possibly printed by reference. -/
def parseRatArg : List String → Option AzRat
  | [b] => parseAzRat (stripRef b)
  | _ => none

/-- `Float`'s `log_base_rational_base` family and the trait method `log_base` with a `Rational`
base, against `AzFloat.logBaseRatBasePrecRound`. -/
def checkFloatLogBaseRationalBase (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_rational_base" 1 parseRatArg
    (fun x b => FloatDialect.logBaseRatBasePrecRound x b) line ["log_base"]

/-- `Float`'s `log_base_rational_base_1_plus_x` family and the trait method `log_base_1_plus_x`
with a `Rational` base, against `AzFloat.logBaseRatBaseP1PrecRound`. -/
def checkFloatLogBaseRationalBase1PlusX (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_rational_base_1_plus_x" 1 parseRatArg
    (fun x b => FloatDialect.logBaseRatBaseP1PrecRound x b) line ["log_base_1_plus_x"]

/-- `Float::log_base_rational_rational_base_prec[_round](q, b, p[, rm]) = (r, o)`, against
`AzFloat.logBaseRatRatPrecRound`. -/
def checkFloatLogBaseRationalRationalBase : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_rational_rational_base" 1 parseRatArg
    FloatDialect.logBaseRatRatPrecRound

/-- `x` replaced by an input whose `e^x` (or `e^x - 1`) Malachite rounds identically, for the
`x` of magnitude so large that Azurite, whose exponent is unbounded, cannot compute `e^x` in
practice. For `x ≥ 2^30`, `e^x ≥ e^(2^30) > 2^(2^30)`, so both overflow Malachite's range, and
an overflow depends only on the sign and the rounding mode: `x` becomes `2^30`. For `x ≤ -2^31`,
`e^x ≤ e^(-2^31) < 2^(-2^31)`, far below half of Malachite's smallest positive value, so `e^x`
underflows the same way in every mode: `x` becomes `-2^31`. Every other `x` is unchanged. -/
def expInput (x : AzBigExpFloat) : AzBigExpFloat :=
  match x with
  | .finite true e _ _ _ =>
    if AzInt.ofInt 31 ≤ e then AzBigExpFloat.one <<< (30 : Nat) else x
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then -(AzBigExpFloat.one <<< (31 : Nat)) else x
  | _ => x

/-- `AzFloat.expPrecRound` at `expInput x`; see `expInput`. -/
def malachiteExp (x : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  FloatDialect.expPrecRound (withInput x (expInput (FloatDialect.big x))) p m

/-- `AzFloat.expM1PrecRound` with the same overflow substitution as `expInput`, and, for
`x ≤ -2^31`, `x` replaced by `-(p + 2)`: then `e^x - 1 = -1 + ε` with `0 < ε < 2^(-p-1)`, which
rounds the same way in every mode for every such `ε`, since `-1` and `-(1 - 2^-p)` are the
neighboring `p`-bit values. -/
def malachiteExpM1 (x : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  match FloatDialect.big x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then
      FloatDialect.expM1PrecRound (ofBigF (AzBigExpFloat.ofAzInt (-(AzNat.ofNat (p + 2)).toAzInt))) p m
    else FloatDialect.expM1PrecRound x p m
  | x' => FloatDialect.expM1PrecRound (withInput x (expInput x')) p m

/-- `Float`'s `exp` family, against `AzFloat.expPrecRound` (through `malachiteExp`). -/
def checkFloatExp : String → Verdict := checkFloatUnaryWith "exp" malachiteExp

/-- `Float`'s `exp_x_minus_1` family, against `AzFloat.expM1PrecRound` (through
`malachiteExpM1`). -/
def checkFloatExpXMinus1 : String → Verdict :=
  checkFloatUnaryWith "exp_x_minus_1" malachiteExpM1

/-- `Float::exp_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.expRatPrecRound`. -/
def checkFloatExpRational : String → Verdict :=
  checkFloatOfRational "exp_rational" FloatDialect.expRatPrecRound

/-- `Float::exp_x_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.expM1RatPrecRound`. -/
def checkFloatExpXMinus1Rational : String → Verdict :=
  checkFloatOfRational "exp_x_minus_1_rational" FloatDialect.expM1RatPrecRound

/-- `Float`'s `lambert_w0` family, against `AzFloat.lambertW0PrecRound`. -/
def checkFloatLambertW0 : String → Verdict :=
  checkFloatUnaryWith "lambert_w0" FloatDialect.lambertW0PrecRound

/-- `Float`'s `lambert_w_minus_1` family, against `AzFloat.lambertWm1PrecRound`. -/
def checkFloatLambertWMinus1 : String → Verdict :=
  checkFloatUnaryWith "lambert_w_minus_1" FloatDialect.lambertWm1PrecRound

/-- `Float::lambert_w0_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.lambertW0RatPrecRound`. -/
def checkFloatLambertW0Rational : String → Verdict :=
  checkFloatOfRational "lambert_w0_rational" FloatDialect.lambertW0RatPrecRound

/-- `Float::lambert_w_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.lambertWm1RatPrecRound`. -/
def checkFloatLambertWMinus1Rational : String → Verdict :=
  checkFloatOfRational "lambert_w_minus_1_rational" FloatDialect.lambertWm1RatPrecRound

/-- `Float`'s `tree_t0` family, against `AzFloat.treeT0PrecRound`. -/
def checkFloatTreeT0 : String → Verdict :=
  checkFloatUnaryWith "tree_t0" FloatDialect.treeT0PrecRound

/-- `Float`'s `tree_t_minus_1` family, against `AzFloat.treeTm1PrecRound`. -/
def checkFloatTreeTMinus1 : String → Verdict :=
  checkFloatUnaryWith "tree_t_minus_1" FloatDialect.treeTm1PrecRound

/-- `Float::tree_t0_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.treeT0RatPrecRound`. -/
def checkFloatTreeT0Rational : String → Verdict :=
  checkFloatOfRational "tree_t0_rational" FloatDialect.treeT0RatPrecRound

/-- `Float::tree_t_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.treeTm1RatPrecRound`. -/
def checkFloatTreeTMinus1Rational : String → Verdict :=
  checkFloatOfRational "tree_t_minus_1_rational" FloatDialect.treeTm1RatPrecRound

/-- `Float`'s `gudermannian` family, against `AzFloat.gdPrecRound`. -/
def checkFloatGudermannian : String → Verdict :=
  checkFloatUnaryWith "gudermannian" FloatDialect.gdPrecRound

/-- `Float::gudermannian_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.gdRatPrecRound`. -/
def checkFloatGudermannianRational : String → Verdict :=
  checkFloatOfRational "gudermannian_rational" FloatDialect.gdRatPrecRound

/-- `Float`'s `inverse_gudermannian` family, against `AzFloat.gdInvPrecRound`. -/
def checkFloatInverseGudermannian : String → Verdict :=
  checkFloatUnaryWith "inverse_gudermannian" FloatDialect.gdInvPrecRound

/-- `Float::inverse_gudermannian_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.gdInvRatPrecRound`. -/
def checkFloatInverseGudermannianRational : String → Verdict :=
  checkFloatOfRational "inverse_gudermannian_rational" FloatDialect.gdInvRatPrecRound

/-- `x` replaced by an input whose `ω(x)` Malachite rounds identically, for the very negative `x`
at which Azurite, whose exponent is unbounded, cannot compute `ω(x)` in practice (it is about
`e^x`, and `e^x` for `x` near `-2^(2^30)` needs on the order of `2^30` bits of `ln 2`). For
`x ≤ -2^31`, `0 < ω(x) < e^x ≤ e^(-2^31) < 2^(-2^31)`, far below half of Malachite's smallest
positive value, so `ω(x)` underflows the same way in every mode: `x` becomes `-2^31`. Every other
`x` is unchanged; a large positive `x` needs no substitute, since `ω(x)` is just below `x`. -/
def wrightOmegaInput (x : AzBigExpFloat) : AzBigExpFloat :=
  match x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then -(AzBigExpFloat.one <<< (31 : Nat)) else x
  | _ => x

/-- `wrightOmegaInput` for a rational: `q ≤ -2^31` becomes `-(2^31 + 2^-7)`. -/
def wrightOmegaRatInput (q : AzRat) : AzRat :=
  if q.num ≠ 0 ∧ q.sign = false ∧ 31 ≤ q.floorLogBase2Abs then
    AzRat.ofAzInts (-(AzNat.ofNat (2 ^ (31 + 7) + 1)).toAzInt) (AzNat.ofNat (2 ^ 7)).toAzInt
  else q

/-- `AzFloat.wrightOmegaPrecRound` at `wrightOmegaInput x`; see `wrightOmegaInput`. -/
def malachiteWrightOmega (x : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  FloatDialect.wrightOmegaPrecRound (withInput x (wrightOmegaInput (FloatDialect.big x))) p m

/-- `AzFloat.wrightOmegaRatPrecRound` at `wrightOmegaRatInput q`. -/
def malachiteWrightOmegaRat (q : AzRat) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  FloatDialect.wrightOmegaRatPrecRound (wrightOmegaRatInput q) p m

/-- `Float`'s `wright_omega` family, against `AzFloat.wrightOmegaPrecRound` (through
`malachiteWrightOmega`). -/
def checkFloatWrightOmega : String → Verdict :=
  checkFloatUnaryWith "wright_omega" malachiteWrightOmega

/-- `Float::wright_omega_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.wrightOmegaRatPrecRound` (through `malachiteWrightOmegaRat`). -/
def checkFloatWrightOmegaRational : String → Verdict :=
  checkFloatOfRational "wright_omega_rational" malachiteWrightOmegaRat

/-- An associated-function line `T::f(x, a…) = r`, `T` the dialect's type, rewritten as the method
line `(x).f(a…) = r`, so the method checkers read it; any other line is unchanged. -/
def assocAsMethod (line : String) : String :=
  let typePrefix := typed ""
  if !line.startsWith typePrefix then line
  else
    let rest := dropChars line typePrefix.length
    match splitParenthesized rest with
    | some (args, after) =>
      match splitArgs args with
      | x :: more => s!"({x}).{(rest.splitOn "(").headD ""}({", ".intercalate more}){after}"
      | [] => line
    | none => line

/-- `AzFloat.pow2PrecRound` at `expInput x`: `2^(2^30)` already overflows Malachite's range and
`2^(-2^31)` underflows far below half its smallest positive value, so the substitution of
`expInput` is exact here too. -/
def malachitePow2 (x : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  FloatDialect.pow2PrecRound (withInput x (expInput (FloatDialect.big x))) p m

/-- `AzFloat.pow2M1PrecRound` with the substitutions of `malachiteExpM1`: for `x ≤ -2^31`,
`2^x - 1 = -1 + ε` with `0 < ε < 2^(-p-1)`, as at `x = -(p + 2)`. -/
def malachitePow2M1 (x : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  match FloatDialect.big x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then
      FloatDialect.pow2M1PrecRound (ofBigF (AzBigExpFloat.ofAzInt (-(AzNat.ofNat (p + 2)).toAzInt))) p m
    else FloatDialect.pow2M1PrecRound x p m
  | x' => FloatDialect.pow2M1PrecRound (withInput x (expInput x')) p m

/-- `Float::power_of_2_of_float[_prec][_round][_ref](x, …)`, `Float::power_of_2(x) = r`, and the
assignments, against `AzFloat.pow2PrecRound` (through `malachitePow2`). -/
def checkFloatPowerOf2OfFloat (line : String) : Verdict :=
  checkFloatUnaryArgsWith "power_of_2_of_float" 0 (fun _ => some ()) (fun x _ => malachitePow2 x)
    (assocAsMethod line) ["power_of_2", "power_of_2_assign"]

/-- `Float`'s `power_of_2_x_minus_1` family, against `AzFloat.pow2M1PrecRound` (through
`malachitePow2M1`). -/
def checkFloatPowerOf2XMinus1 : String → Verdict :=
  checkFloatUnaryWith "power_of_2_x_minus_1" malachitePow2M1

/-- `Float::power_of_2_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.pow2RatPrecRound`. -/
def checkFloatPowerOf2Rational : String → Verdict :=
  checkFloatOfRational "power_of_2_rational" FloatDialect.pow2RatPrecRound

/-- `Float::power_of_2_x_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.pow2M1RatPrecRound`. -/
def checkFloatPowerOf2XMinus1Rational : String → Verdict :=
  checkFloatOfRational "power_of_2_x_minus_1_rational" FloatDialect.pow2M1RatPrecRound

/-- The exponent `±(2^k + 2^-7)`. For `u = r^s` with `r` the primitive root of a `u64` base,
`s ≤ 63 < 2^7`, so `u` to this power is irrational, and Azurite computes it by its Ziv loop
rather than by forming the exact power, an integer of billions of bits. -/
def powSubstitute (neg : Bool) (k : Nat) : AzBigExpFloat :=
  let v := AzBigExpFloat.ofAzRat (AzRat.ofAzInts (AzNat.ofNat (2 ^ (k + 7) + 1)).toAzInt
    (AzNat.ofNat (2 ^ 7)).toAzInt) 64
  if neg then -v else v

/-- `expInput` for `u^x` with `u ≥ 2`: `x ≥ 2^30` becomes `2^30 + 2^-7` (`u^x` overflows) and
`x ≤ -2^31` becomes `-(2^31 + 2^-7)` (`u^x` underflows far below half the smallest positive
value); see `powSubstitute`. -/
def powInput (x : AzBigExpFloat) : AzBigExpFloat :=
  match x with
  | .finite true e _ _ _ => if AzInt.ofInt 31 ≤ e then powSubstitute false 30 else x
  | .finite false e _ _ _ => if AzInt.ofInt 32 ≤ e then powSubstitute true 31 else x
  | _ => x

/-- `f` at `powInput x`, for `f x p m` a correctly rounded `u^x` with `u ≥ 2`: `u^(2^30) ≥ 2^(2^30)`
overflows and `u^(-2^31) ≤ 2^(-2^31)` underflows far below half the smallest positive value, so
the substitution is exact. -/
def powSubstituted (f : Fl → Nat → RoundingMode → Fl × Ordering) (x : Fl) (p : Nat)
    (m : RoundingMode) : Fl × Ordering :=
  f (withInput x (powInput (FloatDialect.big x))) p m

/-- `f` with the substitutions of `malachiteExpM1`, for `f x p m` a correctly rounded `u^x - 1`
with `u ≥ 2`: for `x ≤ -2^31`, `u^x - 1 = -1 + ε` with `0 < ε < 2^(-p-1)`, as at `x = -(p + 2)`. -/
def powM1Substituted (f : Fl → Nat → RoundingMode → Fl × Ordering) (x : Fl)
    (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  match FloatDialect.big x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then f (ofBigF (AzBigExpFloat.ofAzInt (-(AzNat.ofNat (p + 2)).toAzInt))) p m
    else f x p m
  | x' => f (withInput x (powInput x')) p m

/-- `AzFloat.powBasePrecRound u`, through `powSubstituted` for `u ≥ 2`. -/
def malachitePowBase (u : UInt64) : Fl → Nat → RoundingMode → Fl × Ordering :=
  if u.toNat < 2 then FloatDialect.powBasePrecRound u
  else powSubstituted (FloatDialect.powBasePrecRound u)

/-- `AzFloat.powBaseM1PrecRound u`, through `powM1Substituted` for `u ≥ 2`. -/
def malachitePowBaseM1 (u : UInt64) : Fl → Nat → RoundingMode → Fl × Ordering :=
  if u.toNat < 2 then FloatDialect.powBaseM1PrecRound u
  else powM1Substituted (FloatDialect.powBaseM1PrecRound u)

/-- `powInput` for a rational exponent `q`: `q ≥ 2^30` becomes `2^30 + 2^-7` (an overflow) and
`q ≤ -2^31` becomes `-(2^31 + 2^-7)` (an underflow far below half the smallest positive value);
see `powSubstitute`. -/
def ratExpInput (q : AzRat) : AzRat :=
  let sub (neg : Bool) (k : Nat) : AzRat :=
    AzRat.ofAzInts (if neg then -(AzNat.ofNat (2 ^ (k + 7) + 1)).toAzInt
      else (AzNat.ofNat (2 ^ (k + 7) + 1)).toAzInt) (AzNat.ofNat (2 ^ 7)).toAzInt
  if q.num = 0 then q
  else if q.sign then (if 30 ≤ q.floorLogBase2Abs then sub false 30 else q)
  else if 31 ≤ q.floorLogBase2Abs then sub true 31 else q

/-- `f` at `ratExpInput q`, for `f q p m` a correctly rounded `u^q` with `u ≥ 2`; see
`powSubstituted`. -/
def powRatSubstituted (f : AzRat → Nat → RoundingMode → Fl × Ordering) (q : AzRat) (p : Nat)
    (m : RoundingMode) : Fl × Ordering :=
  f (ratExpInput q) p m

/-- `f` with the substitutions of `powM1Substituted`, for `f q p m` a correctly rounded `u^q - 1`
with `u ≥ 2`: `q ≥ 2^30` becomes `2^30 + 2^-7`, and `q ≤ -2^31` becomes `-(p + 2)`. -/
def powM1RatSubstituted (f : AzRat → Nat → RoundingMode → Fl × Ordering) (q : AzRat)
    (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  if q.num = 0 then f q p m
  else if !q.sign && 31 ≤ q.floorLogBase2Abs then
    f (AzRat.ofAzInts (-(AzNat.ofNat (p + 2)).toAzInt) (AzNat.ofNat 1).toAzInt) p m
  else f (ratExpInput q) p m

/-- `AzFloat.powBaseRatPrecRound u`, through `powRatSubstituted` for `u ≥ 2`. -/
def malachitePowBaseRat (u : UInt64) : AzRat → Nat → RoundingMode → Fl × Ordering :=
  if u.toNat < 2 then FloatDialect.powBaseRatPrecRound u
  else powRatSubstituted (FloatDialect.powBaseRatPrecRound u)

/-- `AzFloat.powBaseM1RatPrecRound u`, through `powM1RatSubstituted` for `u ≥ 2`. -/
def malachitePowBaseM1Rat (u : UInt64) : AzRat → Nat → RoundingMode → Fl × Ordering :=
  if u.toNat < 2 then FloatDialect.powBaseM1RatPrecRound u
  else powM1RatSubstituted (FloatDialect.powBaseM1RatPrecRound u)

/-- `Float::{name}_prec_round(u, y, p, rm) = (r, o)` and `Float::{name}_prec(u, y, p) = (r, o)`
for a `u64` base `u` and an exponent `y` read by `parseY`, against `f u y p rm`. -/
def checkFloatUnsignedPowWith {α : Type} (name : String) (parseY : String → Option α)
    (f : UInt64 → α → Nat → RoundingMode → Fl × Ordering) (line : String) : Verdict := do
  let pr := typed s!"{name}_prec_round"
  let pl := typed s!"{name}_prec"
  let (method, args, res) ← match functionCall line pr, functionCall line pl with
    | some (args, res), _ => pure (pr, args, res)
    | _, some (args, res) => pure (pl, args, res)
    | _, _ => fail s!"not a {name} line"
  let (u, y, p, rm) ← match args with
    | [u, y, p, rm] => pure (u, y, p, some rm)
    | [u, y, p] => pure (u, y, p, none)
    | _ => fail s!"{method}: unexpected arguments"
  let u ← expect "u" (parseLogBase [u])
  let y ← expect "y" (parseY (stripRef y))
  let p ← expect "precision" (parseNat p)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult method (f u y p) rm
  expectFloatPair method computed (← parseFloatPair res)

/-- `Float::unsigned_pow_prec[_round](u, x, p[, rm])`, against `AzFloat.powBasePrecRound`
(through `malachitePowBase`). -/
def checkFloatUnsignedPow : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow" parseFloat malachitePowBase

/-- `Float::unsigned_pow_rational_prec[_round](u, q, p[, rm])`, against
`AzFloat.powBaseRatPrecRound` (through `malachitePowBaseRat`). -/
def checkFloatUnsignedPowRational : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow_rational" parseAzRat malachitePowBaseRat

/-- `Float::unsigned_pow_unsigned_prec[_round](u, n, p[, rm])`, the integer power `u^n`, against
`AzFloat.powBaseRatPrecRound` at the rational `n` (through `malachitePowBaseRat`). -/
def checkFloatUnsignedPowUnsigned : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow_unsigned" parseAzRat malachitePowBaseRat

/-- `Float::unsigned_pow_x_minus_1_prec[_round](u, x, p[, rm])`, against
`AzFloat.powBaseM1PrecRound` (through `malachitePowBaseM1`). -/
def checkFloatUnsignedPowXMinus1 : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow_x_minus_1" parseFloat malachitePowBaseM1

/-- `Float::unsigned_pow_x_minus_1_rational_prec[_round](u, q, p[, rm])`, against
`AzFloat.powBaseM1RatPrecRound` (through `malachitePowBaseM1Rat`). -/
def checkFloatUnsignedPowXMinus1Rational : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow_x_minus_1_rational" parseAzRat malachitePowBaseM1Rat

/-- `Float::power_of_10_of_float[_prec][_round][_ref](x, …)`, `Float::power_of_10(x) = r`, and the
assignments, against `AzFloat.pow10PrecRound` (through `powSubstituted`). -/
def checkFloatPowerOf10OfFloat (line : String) : Verdict :=
  checkFloatUnaryArgsWith "power_of_10_of_float" 0 (fun _ => some ())
    (fun x _ => powSubstituted FloatDialect.pow10PrecRound x) (assocAsMethod line)
    ["power_of_10", "power_of_10_assign"]

/-- `Float::power_of_10_rational_prec[_round][_ref](q, p[, rm])`, against
`AzFloat.pow10RatPrecRound` (through `powRatSubstituted`). -/
def checkFloatPowerOf10Rational : String → Verdict :=
  checkFloatOfRational "power_of_10_rational" (powRatSubstituted FloatDialect.pow10RatPrecRound)

/-- `Float`'s `power_of_10_x_minus_1` family, against `AzFloat.pow10M1PrecRound` (through
`powM1Substituted`). -/
def checkFloatPowerOf10XMinus1 : String → Verdict :=
  checkFloatUnaryWith "power_of_10_x_minus_1" (powM1Substituted FloatDialect.pow10M1PrecRound)

/-- `Float::power_of_10_x_minus_1_rational_prec[_round][_ref](q, p[, rm])`, against
`AzFloat.pow10M1RatPrecRound` (through `powM1RatSubstituted`). -/
def checkFloatPowerOf10XMinus1Rational : String → Verdict :=
  checkFloatOfRational "power_of_10_x_minus_1_rational"
    (powM1RatSubstituted FloatDialect.pow10M1RatPrecRound)

/-- The result of a power that the oracle replaced by `s^1` (see `powIntSubstitute` and
`hugePowOf`), with `s` far beyond `AzFloat`'s range: computed with `AzBigExpFloat` and fitted into
the dialect's range, where it overflows or underflows the same way as the power. -/
def hugePowResult (s : AzBigExpFloat) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  FloatDialect.fit (AzBigExpFloat.powPrecRound s AzBigExpFloat.one p m) p m true

/-- The substitute for Malachite's `x^n` when it certainly overflows or underflows. When
`n · log₂|x|`, bracketed by 64-bit directed roundings, is at least `2^30`, `x^n` overflows
Malachite's range in every mode, as `(±2^(2^30))^1` does; when it is at most `-2^31`, `x^n`
underflows far below half the smallest positive value, as `(±2^(-2^31))^1` does, the sign being
that of `x^n`. Azurite would otherwise form the exact power `m^|n|` of the significand, of up to
`2^63` times its bits. -/
def powIntSubstitute (x : AzBigExpFloat) (n : AzInt) : Option AzBigExpFloat :=
  match x with
  | .finite s _ _ _ _ =>
    if n = 0 then none
    else
      let a := AzBigExpFloat.abs x
      let nf := AzBigExpFloat.ofAzInt n
      let (l₁, l₂) :=
        ((AzBigExpFloat.log2PrecRound a 64 .Floor).1, (AzBigExpFloat.log2PrecRound a 64 .Ceiling).1)
      let (l₁, l₂) := if n.sign then (l₁, l₂) else (l₂, l₁)
      let lo := (AzBigExpFloat.mulPrecRound nf l₁ 64 .Floor).1
      let hi := (AzBigExpFloat.mulPrecRound nf l₂ 64 .Ceiling).1
      let neg := !s && n.abs.isOdd
      let sub (e : AzInt) : AzBigExpFloat :=
        if neg then -(AzBigExpFloat.powerOf2 e) else AzBigExpFloat.powerOf2 e
      if AzBigExpFloat.ge lo (AzBigExpFloat.powerOf2 30) then some (sub (AzInt.ofInt (2 ^ 30)))
      else if AzBigExpFloat.le hi (-(AzBigExpFloat.powerOf2 31)) then
        some (sub (AzInt.ofInt (-(2 ^ 31))))
      else none
  | _ => none

/-- `AzFloat.powIntPrecRound`, or `hugePowResult` at `powIntSubstitute x n`. -/
def powIntOrSubstitute (x : Fl) (n : AzInt) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  match powIntSubstitute (FloatDialect.big x) n with
  | some s => hugePowResult s p m
  | none => FloatDialect.powIntPrecRound x n p m

/-- `Float`'s `{name}` family (`pow_integer`, `pow_s`, or `pow_u`, all printed as `pow` without
tags), against `AzFloat.powIntPrecRound` (through `powIntOrSubstitute`). -/
def checkFloatPowIntWith (name : String) (line : String) : Verdict :=
  checkFloatUnaryArgsWith name 1 (fun | [k] => parseAzInt k | _ => none) powIntOrSubstitute line
    ["pow"]

/-- `Float`'s `pow_integer` family, against `AzFloat.powIntPrecRound`. -/
def checkFloatPowInteger : String → Verdict := checkFloatPowIntWith "pow_integer"

/-- `Float`'s `pow_s` family (an `i64` exponent), against `AzFloat.powIntPrecRound`. -/
def checkFloatPowS : String → Verdict := checkFloatPowIntWith "pow_s"

/-- `Float`'s `compound` family, `(1 + x)^n` for an `i64` `n`, against
`AzFloat.compoundPrecRound`. -/
def checkFloatCompound : String → Verdict :=
  checkFloatUnaryPowWith "compound" FloatDialect.compoundPrecRound

/-- `Float::compound_rational_prec[_round][_ref](q, n, p[, rm])`, `(1 + q)^n`, against
`AzFloat.compoundRatPrecRound`. -/
def checkFloatCompoundRational : String → Verdict :=
  checkFloatOfRationalArgsWith "compound_rational" 1 (fun | [k] => parseAzInt k | _ => none)
    FloatDialect.compoundRatPrecRound

/-- `Float`'s `pow_u` family (a `u64` exponent), against `AzFloat.powIntPrecRound`. -/
def checkFloatPowU : String → Verdict := checkFloatPowIntWith "pow_u"

/-- `Float`'s `cbrt` family, against `AzFloat.cbrtPrecRound`. -/
def checkFloatCbrt : String → Verdict := checkFloatUnaryWith "cbrt" FloatDialect.cbrtPrecRound

/-- `Float::cbrt_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cbrtRatPrecRound`. -/
def checkFloatCbrtRational : String → Verdict :=
  checkFloatOfRational "cbrt_rational" FloatDialect.cbrtRatPrecRound

/-- The product of the intervals `[a₁, a₂]` and `[b₁, b₂]`, widened outward at 64 bits. -/
def intervalMul (a₁ a₂ b₁ b₂ : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  let ps := [(a₁, b₁), (a₁, b₂), (a₂, b₁), (a₂, b₂)]
  let lows := ps.map fun (a, b) => (AzBigExpFloat.mulPrecRound a b 64 .Floor).1
  let highs := ps.map fun (a, b) => (AzBigExpFloat.mulPrecRound a b 64 .Ceiling).1
  (lows.foldl AzBigExpFloat.minOf (lows.headD AzBigExpFloat.zero),
    highs.foldl AzBigExpFloat.maxOf (highs.headD AzBigExpFloat.zero))

/-- The substitute for a power `b^y` known, by the bracket `[lo, hi]` of `y log₂|b|`, to overflow
(`lo ≥ 2^30`) or to underflow far below half the smallest positive value (`hi ≤ -2^31`) in every
mode: `±2^(2^30)` or `±2^(-2^31)` (raised to the power `1`), with the sign `neg` of `b^y`, which
Malachite rounds identically. -/
def hugePowSubstitute (neg : Bool) (lo hi : AzBigExpFloat) : Option AzBigExpFloat :=
  let sub (e : AzInt) := if neg then -(AzBigExpFloat.powerOf2 e) else AzBigExpFloat.powerOf2 e
  if AzBigExpFloat.ge lo (AzBigExpFloat.powerOf2 30) then some (sub (AzInt.ofInt (2 ^ 30)))
  else if AzBigExpFloat.le hi (-(AzBigExpFloat.powerOf2 31)) then
    some (sub (AzInt.ofInt (-(2 ^ 31))))
  else none

/-- The 64-bit bracket of `log₂|x|` for a finite nonzero float `x`. -/
def log2AbsBracket (x : AzBigExpFloat) : AzBigExpFloat × AzBigExpFloat :=
  let a := AzBigExpFloat.abs x
  ((AzBigExpFloat.log2PrecRound a 64 .Floor).1, (AzBigExpFloat.log2PrecRound a 64 .Ceiling).1)

/-- The 64-bit bracket of `log₂|q|` for a nonzero rational `q`. -/
def log2AbsRatBracket (q : AzRat) : AzBigExpFloat × AzBigExpFloat :=
  let a := if q.sign then q else -q
  ((AzBigExpFloat.log2RatPrecRound a 64 .Floor).1, (AzBigExpFloat.log2RatPrecRound a 64 .Ceiling).1)

/-- The 64-bit bracket of a rational. -/
def ratBracket (q : AzRat) : AzBigExpFloat × AzBigExpFloat :=
  ((AzBigExpFloat.ofAzRatRound q 64 .Floor).1, (AzBigExpFloat.ofAzRatRound q 64 .Ceiling).1)

/-- Whether a float is an odd integer. -/
def isOddIntegerFloat (y : AzBigExpFloat) : Bool :=
  match y with
  | .finite _ e _ m _ =>
    -- `y = ±m' 2^t` with `m'` the odd part of the significand: odd exactly when `t = 0`
    e - (AzNat.ofNat m.size).toAzInt + (AzNat.ofNat (m.trailingZeros.getD 0)).toAzInt = 0
  | _ => false

/-- Whether a rational is an odd integer. -/
def isOddIntegerRat (q : AzRat) : Bool := decide (q.den = 1) && q.num.isOdd

/-- A finite nonzero `b` with bracket `[l₁, l₂]` of `log₂|b|`, raised to an exponent with bracket
`[y₁, y₂]`: the overflow or underflow substitute, if the power is certain to be one. -/
def hugePowOf (neg : Bool) (l : AzBigExpFloat × AzBigExpFloat) (y : AzBigExpFloat × AzBigExpFloat) :
    Option AzBigExpFloat :=
  let (lo, hi) := intervalMul l.1 l.2 y.1 y.2
  hugePowSubstitute neg lo hi

/-- `AzFloat.powPrecRound` for Malachite's `x^y`, with `hugePowResult` at `hugePowOf` for a
finite nonzero `x` and `y`. -/
def malachitePow (x y : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  let (x', y') := (FloatDialect.big x, FloatDialect.big y)
  let negative := AzBigExpFloat.lt x' AzBigExpFloat.zero
  if !x'.isZero && x'.isFinite && y'.isFinite && !y'.isZero &&
      !(negative && !AzBigExpFloat.isInteger y') then
    match hugePowOf (negative && isOddIntegerFloat y') (log2AbsBracket x') (y', y') with
    | some s => hugePowResult s p m
    | none => FloatDialect.powPrecRound x y p m
  else FloatDialect.powPrecRound x y p m

/-- `AzFloat.powRatPrecRound` for Malachite's `x^q`, with the substitutions of `malachitePow`. -/
def malachitePowRat (x : Fl) (q : AzRat) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  let x' := FloatDialect.big x
  let negative := AzBigExpFloat.lt x' AzBigExpFloat.zero
  if !x'.isZero && x'.isFinite && decide (q.num ≠ 0) && !(negative && decide (q.den ≠ 1)) then
    match hugePowOf (negative && isOddIntegerRat q) (log2AbsBracket x') (ratBracket q) with
    | some s => hugePowResult s p m
    | none => FloatDialect.powRatPrecRound x q p m
  else FloatDialect.powRatPrecRound x q p m

/-- `AzFloat.ratPowPrecRound` for Malachite's `q^y`, with the substitutions of `malachitePow`. -/
def malachiteRatPow (q : AzRat) (y : Fl) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  let y' := FloatDialect.big y
  if decide (q.num ≠ 0) && y'.isFinite && !y'.isZero && !(!q.sign && !AzBigExpFloat.isInteger y')
  then
    match hugePowOf (!q.sign && isOddIntegerFloat y') (log2AbsRatBracket q) (y', y') with
    | some s => hugePowResult s p m
    | none => FloatDialect.ratPowPrecRound q y p m
  else FloatDialect.ratPowPrecRound q y p m

/-- `AzFloat.ratPowRatPrecRound` for Malachite's `q^r`, with the substitutions of `malachitePow`. -/
def malachiteRatPowRat (q r : AzRat) (p : Nat) (m : RoundingMode) : Fl × Ordering :=
  if decide (q.num ≠ 0) && decide (r.num ≠ 0) && !(!q.sign && decide (r.den ≠ 1)) then
    match hugePowOf (!q.sign && isOddIntegerRat r) (log2AbsRatBracket q) (ratBracket r) with
    | some s => hugePowResult s p m
    | none => FloatDialect.ratPowRatPrecRound q r p m
  else FloatDialect.ratPowRatPrecRound q r p m

/-- `Float`'s `pow` family (`pow(x, y) = r`, `(x).pow[_prec][_round][…](y, …)`, and the
assignments), against `AzFloat.powPrecRound` (through `malachitePow`); the precision defaults to
the larger of the two. -/
def checkFloatPow (line : String) : Verdict :=
  checkFloatAgmWith "pow" parseFloat maxPrec malachitePow (plain := "pow") line

/-- `Float`'s `pow_rational` family and `pow` with a `Rational`, against `AzFloat.powRatPrecRound`
(through `malachitePowRat`); the precision defaults to `x`'s. -/
def checkFloatPowRational (line : String) : Verdict :=
  checkFloatUnaryArgsWith "pow_rational" 1 (fun | [q] => parseAzRat (stripRef q) | _ => none)
    malachitePowRat line ["pow"]

/-- `Float::rational_pow_prec[_round][_ref](q, y, p[, rm])`, against `AzFloat.ratPowPrecRound`
(through `malachiteRatPow`). -/
def checkFloatRationalPow : String → Verdict :=
  checkFloatOfRationalArgsWith "rational_pow" 1
    (fun | [y] => parseFloat (stripRef y) | _ => none) malachiteRatPow

/-- `Float::rational_pow_rational_prec[_round][_ref](q, r, p[, rm])`, against
`AzFloat.ratPowRatPrecRound` (through `malachiteRatPowRat`). -/
def checkFloatRationalPowRational : String → Verdict :=
  checkFloatOfRationalArgsWith "rational_pow_rational" 1
    (fun | [r] => parseAzRat (stripRef r) | _ => none) malachiteRatPowRat

/-- `Float`'s `cos` family, against `AzFloat.cosPrecRound`. -/
def checkFloatCos : String → Verdict := checkFloatUnaryWith "cos" FloatDialect.cosPrecRound

/-- `Float::cos_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cosRatPrecRound`. -/
def checkFloatCosRational : String → Verdict :=
  checkFloatOfRational "cos_rational" FloatDialect.cosRatPrecRound

/-- `Float`'s `cos_with_period` family (`(x).cos_with_period[…](u, …)`), against
`AzFloat.cosWithPeriodPrecRound`. -/
def checkFloatCosWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "cos_with_period" 1 parseLogBase
    (fun x u => FloatDialect.cosWithPeriodPrecRound x u)

/-- `Float::cos_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.cosRatWithPeriodPrecRound`. -/
def checkFloatCosWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "cos_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.cosRatWithPeriodPrecRound q u)

/-- `Float`'s `cos_pi` family, against `AzFloat.cosPiPrecRound`. -/
def checkFloatCosPi : String → Verdict := checkFloatUnaryWith "cos_pi" FloatDialect.cosPiPrecRound

/-- `Float::cos_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.cosPiRatPrecRound`. -/
def checkFloatCosPiRational : String → Verdict :=
  checkFloatOfRational "cos_pi_rational" FloatDialect.cosPiRatPrecRound

/-- `Float`'s `sin` family, against `AzFloat.sinPrecRound`. -/
def checkFloatSin : String → Verdict := checkFloatUnaryWith "sin" FloatDialect.sinPrecRound

/-- `Float::sin_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sinRatPrecRound`. -/
def checkFloatSinRational : String → Verdict :=
  checkFloatOfRational "sin_rational" FloatDialect.sinRatPrecRound

/-- `Float`'s `sin_with_period` family (`(x).sin_with_period[…](u, …)`), against
`AzFloat.sinWithPeriodPrecRound`. -/
def checkFloatSinWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "sin_with_period" 1 parseLogBase
    (fun x u => FloatDialect.sinWithPeriodPrecRound x u)

/-- `Float::sin_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.sinRatWithPeriodPrecRound`. -/
def checkFloatSinWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "sin_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.sinRatWithPeriodPrecRound q u)

/-- `Float`'s `sin_pi` family, against `AzFloat.sinPiPrecRound`. -/
def checkFloatSinPi : String → Verdict := checkFloatUnaryWith "sin_pi" FloatDialect.sinPiPrecRound

/-- `Float::sin_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.sinPiRatPrecRound`. -/
def checkFloatSinPiRational : String → Verdict :=
  checkFloatOfRational "sin_pi_rational" FloatDialect.sinPiRatPrecRound

/-- `Float`'s `sin_cos` family, against `AzFloat.sinCosPrecRound`. -/
def checkFloatSinCos : String → Verdict :=
  checkFloatUnaryWith₂ "sin_cos" FloatDialect.sinCosPrecRound

/-- `Float::sin_cos_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sinCosRatPrecRound`.
-/
def checkFloatSinCosRational : String → Verdict :=
  checkFloatOfRational₂ "sin_cos_rational" FloatDialect.sinCosRatPrecRound

/-- `Float`'s `sin_cos_with_period` family (`(x).sin_cos_with_period[…](u, …)`), against
`AzFloat.sinCosWithPeriodPrecRound`. -/
def checkFloatSinCosWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith₂ "sin_cos_with_period" 1 parseLogBase
    (fun x u => FloatDialect.sinCosWithPeriodPrecRound x u)

/-- `Float::sin_cos_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.sinCosRatWithPeriodPrecRound`. -/
def checkFloatSinCosWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith₂ "sin_cos_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.sinCosRatWithPeriodPrecRound q u)

/-- `Float`'s `sin_cos_pi` family, against `AzFloat.sinCosPiPrecRound`. -/
def checkFloatSinCosPi : String → Verdict :=
  checkFloatUnaryWith₂ "sin_cos_pi" FloatDialect.sinCosPiPrecRound

/-- `Float::sin_cos_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.sinCosPiRatPrecRound`.
-/
def checkFloatSinCosPiRational : String → Verdict :=
  checkFloatOfRational₂ "sin_cos_pi_rational" FloatDialect.sinCosPiRatPrecRound

/-- `Float`'s `tan` family, against `AzFloat.tanPrecRound`. -/
def checkFloatTan : String → Verdict := checkFloatUnaryWith "tan" FloatDialect.tanPrecRound

/-- `Float::tan_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.tanRatPrecRound`. -/
def checkFloatTanRational : String → Verdict :=
  checkFloatOfRational "tan_rational" FloatDialect.tanRatPrecRound

/-- `Float`'s `tan_with_period` family (`(x).tan_with_period[…](u, …)`), against
`AzFloat.tanWithPeriodPrecRound`. -/
def checkFloatTanWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "tan_with_period" 1 parseLogBase
    (fun x u => FloatDialect.tanWithPeriodPrecRound x u)

/-- `Float::tan_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.tanRatWithPeriodPrecRound`. -/
def checkFloatTanWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "tan_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.tanRatWithPeriodPrecRound q u)

/-- `Float`'s `tan_pi` family, against `AzFloat.tanPiPrecRound`. -/
def checkFloatTanPi : String → Verdict := checkFloatUnaryWith "tan_pi" FloatDialect.tanPiPrecRound

/-- `Float::tan_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.tanPiRatPrecRound`. -/
def checkFloatTanPiRational : String → Verdict :=
  checkFloatOfRational "tan_pi_rational" FloatDialect.tanPiRatPrecRound

/-- `Float`'s `sec` family, against `AzFloat.secPrecRound`. -/
def checkFloatSec : String → Verdict := checkFloatUnaryWith "sec" FloatDialect.secPrecRound

/-- `Float::sec_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.secRatPrecRound`. -/
def checkFloatSecRational : String → Verdict :=
  checkFloatOfRational "sec_rational" FloatDialect.secRatPrecRound

/-- `Float`'s `sec_with_period` family (`(x).sec_with_period[…](u, …)`), against
`AzFloat.secWithPeriodPrecRound`. -/
def checkFloatSecWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "sec_with_period" 1 parseLogBase
    (fun x u => FloatDialect.secWithPeriodPrecRound x u)

/-- `Float::sec_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.secRatWithPeriodPrecRound`. -/
def checkFloatSecWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "sec_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.secRatWithPeriodPrecRound q u)

/-- `Float`'s `sec_pi` family, against `AzFloat.secPiPrecRound`. -/
def checkFloatSecPi : String → Verdict := checkFloatUnaryWith "sec_pi" FloatDialect.secPiPrecRound

/-- `Float::sec_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.secPiRatPrecRound`. -/
def checkFloatSecPiRational : String → Verdict :=
  checkFloatOfRational "sec_pi_rational" FloatDialect.secPiRatPrecRound

/-- `Float`'s `gamma` family, against `AzFloat.gammaPrecRound`. -/
def checkFloatGamma : String → Verdict := checkFloatUnaryWith "gamma" FloatDialect.gammaPrecRound

/-- `Float::gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.gammaRatPrecRound`. -/
def checkFloatGammaRational : String → Verdict :=
  checkFloatOfRational "gamma_rational" FloatDialect.gammaRatPrecRound

/-- `Float`'s `digamma` family, against `AzFloat.digammaPrecRound`. -/
def checkFloatDigamma : String → Verdict :=
  checkFloatUnaryWith "digamma" FloatDialect.digammaPrecRound

/-- `Float::digamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.digammaRatPrecRound`. -/
def checkFloatDigammaRational : String → Verdict :=
  checkFloatOfRational "digamma_rational" FloatDialect.digammaRatPrecRound

/-- `Float`'s `trigamma` family, against `AzFloat.trigammaPrecRound`. -/
def checkFloatTrigamma : String → Verdict :=
  checkFloatUnaryWith "trigamma" FloatDialect.trigammaPrecRound

/-- `Float::trigamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.trigammaRatPrecRound`. -/
def checkFloatTrigammaRational : String → Verdict :=
  checkFloatOfRational "trigamma_rational" FloatDialect.trigammaRatPrecRound

/-- `Float`'s `barnes_g` family, against `AzFloat.barnesGPrecRound`. -/
def checkFloatBarnesG : String → Verdict :=
  checkFloatUnaryWith "barnes_g" FloatDialect.barnesGPrecRound

/-- `Float::barnes_g_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.barnesGRatPrecRound`. -/
def checkFloatBarnesGRational : String → Verdict :=
  checkFloatOfRational "barnes_g_rational" FloatDialect.barnesGRatPrecRound

/-- `name_prec_round[_ref](n, p, rm) = (z, o)` or `name_prec[_ref](n, p) = (z, o)`, possibly after
`Float::`, and with an `&` before `n` in the `_ref` forms: a sequence of numbers with the index `n`,
against `f n p`. -/
def checkFloatSequence (name : String) (f : Nat → Nat → RoundingMode → Fl × Ordering)
    (line : String) : Verdict := do
  let line := if line.startsWith "Float::" then (line.drop 7).toString else line
  let line := (line.replace "_ref(&" "(")
  let (what, args, res) ←
    match functionCall line s!"{name}_prec_round", functionCall line s!"{name}_prec" with
    | some (args, res), _ => pure (s!"{name}_prec_round", args, res)
    | none, some (args, res) => pure (s!"{name}_prec", args, res)
    | none, none => fail s!"not a {name} line"
  let (n, p, rm) ← match args with
    | [n, p, rm] => pure (n, p, ← expect "rounding mode" (parseRounding rm))
    | [n, p] => pure (n, p, .mode .Nearest)
    | _ => fail s!"{what}: wrong number of arguments"
  let n ← expect "index" (parseNat n)
  let p ← expect "precision" (parseNat p)
  if p == 0 then fail "the precision is zero"
  let printed ← parseFloatPair res
  let computed ← roundedResult what (f n p) rm
  expectFloatPair what computed printed

/-- The zeros of the digamma function, against `AzFloat.psiZeroPrecRound`. -/
def checkFloatDigammaZero : String → Verdict :=
  checkFloatSequence "digamma_zero" FloatDialect.psiZeroPrecRound

/-- The local extrema of the gamma function, against `AzFloat.gammaExtremumPrecRound`. -/
def checkFloatGammaExtremum : String → Verdict :=
  checkFloatSequence "gamma_extremum" FloatDialect.gammaExtremumPrecRound

/-- Factorials, against `AzFloat.factorialPrecRound`. -/
def checkFloatFactorial : String → Verdict :=
  checkFloatSequence "factorial" (fun n => FloatDialect.factorialPrecRound (AzNat.ofNat n))

/-- `Float`'s `reciprocal_gamma` family, against `AzFloat.reciprocalGammaPrecRound`. -/
def checkFloatReciprocalGamma : String → Verdict :=
  checkFloatUnaryWith "reciprocal_gamma" FloatDialect.reciprocalGammaPrecRound

/-- `Float::reciprocal_gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.reciprocalGammaRatPrecRound`. -/
def checkFloatReciprocalGammaRational : String → Verdict :=
  checkFloatOfRational "reciprocal_gamma_rational" FloatDialect.reciprocalGammaRatPrecRound

/-- `Float`'s `ln_gamma` family, against `AzFloat.lnGammaPrecRound`. -/
def checkFloatLnGamma : String → Verdict :=
  checkFloatUnaryWith "ln_gamma" FloatDialect.lnGammaPrecRound

/-- `Float::ln_gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.lnGammaRatPrecRound`. -/
def checkFloatLnGammaRational : String → Verdict :=
  checkFloatOfRational "ln_gamma_rational" FloatDialect.lnGammaRatPrecRound

/-- A result printed with the sign of the gamma function, `(r, sign, o)` or `(r, sign)`: the
result without the sign, `(r, o)` or `r`, and the sign. -/
def splitSignedResult (what res : String) : Except Failure (String × Bool) := do
  let res := trim res
  if !isWrapped res '(' ')' then fail s!"{what}: the result is not a tuple"
  let sign (s : String) : Except Failure Bool :=
    if s == "true" then pure true
    else if s == "false" then pure false
    else fail s!"{what}: unreadable sign"
  match (splitTopLevel (dropRightChars (dropChars res 1) 1) ',').map trim with
  | [r, s, o] => pure (s!"({r}, {o})", ← sign s)
  | [r, s] => pure (r, ← sign s)
  | _ => fail s!"{what}: unexpected result"

/-- Compares a result that `splitSignedResult` read, and its sign, with Azurite's. -/
def expectSignedResult (method : String) (computed : Fl × Ordering) (sign : Bool)
    (res : String) : Verdict := do
  let (res, printedSign) ← splitSignedResult method res
  if printedSign != sign then
    disagree s!"{method}: Azurite computed the sign {sign}, Malachite printed {printedSign}"
  if isWrapped res '(' ')' then expectFloatPair method computed (← parseFloatPair res)
  else expectFloat method computed.1 (← expect "r" (parseFloat res))

/-- `Float`'s `ln_abs_gamma` family, `(x).ln_abs_gamma[…](…) = (r, sign, o)` (or `(r, sign)`),
against `AzFloat.lnAbsGammaPrecRound`, and its assignments
`x := x; x.ln_abs_gamma[…]_assign(…) = sign; x = r` (or with `= (sign, o)`). The sign is the one
`lnAbsGammaPrecRound` returns. -/
def checkFloatLnAbsGamma (line : String) : Verdict := do
  let (method, x, _, p, rm, res, _) ←
    readFloatUnaryLine "ln_abs_gamma" 0 (fun _ => some ()) line
  let (r, sign) := FloatDialect.lnAbsGammaPrecRound x p (roundingModeOf rm)
  let computed ← roundedResult method (fun _ => r) rm
  if line.startsWith "x := " then
    let some returned := assignOrdering line | fail s!"{method}: the sign is not printed"
    let returned := if isWrapped returned '(' ')' then returned else s!"({returned})"
    match (splitTopLevel (dropRightChars (dropChars returned 1) 1) ',').map trim with
    | [s, o] => expectSignedResult method computed sign s!"({res}, {s}, {o})"
    | [s] => expectSignedResult method computed sign s!"({res}, {s})"
    | _ => fail s!"{method}: unexpected result"
  else expectSignedResult method computed sign res

/-- `Float::ln_abs_gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, sign, o)`, against
`AzFloat.lnAbsGammaRatPrecRound`. -/
def checkFloatLnAbsGammaRational (line : String) : Verdict := do
  let (method, q, _, p, rm, res) ←
    readFloatOfRationalLine "ln_abs_gamma_rational" 0 (fun _ => some ()) line
  let (r, sign) := FloatDialect.lnAbsGammaRatPrecRound q p (roundingModeOf rm)
  expectSignedResult method (← roundedResult method (fun _ => r) rm) sign res

/-- `Float`'s `csc` family, against `AzFloat.cscPrecRound`. -/
def checkFloatCsc : String → Verdict := checkFloatUnaryWith "csc" FloatDialect.cscPrecRound

/-- `Float::csc_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cscRatPrecRound`. -/
def checkFloatCscRational : String → Verdict :=
  checkFloatOfRational "csc_rational" FloatDialect.cscRatPrecRound

/-- `Float`'s `csc_with_period` family (`(x).csc_with_period[…](u, …)`), against
`AzFloat.cscWithPeriodPrecRound`. -/
def checkFloatCscWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "csc_with_period" 1 parseLogBase FloatDialect.cscWithPeriodPrecRound

/-- `Float::csc_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.cscRatWithPeriodPrecRound`. -/
def checkFloatCscWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "csc_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.cscRatWithPeriodPrecRound q u)

/-- `Float`'s `csc_pi` family, against `AzFloat.cscPiPrecRound`. -/
def checkFloatCscPi : String → Verdict := checkFloatUnaryWith "csc_pi" FloatDialect.cscPiPrecRound

/-- `Float::csc_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.cscPiRatPrecRound`. -/
def checkFloatCscPiRational : String → Verdict :=
  checkFloatOfRational "csc_pi_rational" FloatDialect.cscPiRatPrecRound

/-- `Float`'s `cot` family, against `AzFloat.cotPrecRound`. -/
def checkFloatCot : String → Verdict := checkFloatUnaryWith "cot" FloatDialect.cotPrecRound

/-- `Float::cot_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cotRatPrecRound`. -/
def checkFloatCotRational : String → Verdict :=
  checkFloatOfRational "cot_rational" FloatDialect.cotRatPrecRound

/-- `Float`'s `cot_with_period` family (`(x).cot_with_period[…](u, …)`), against
`AzFloat.cotWithPeriodPrecRound`. -/
def checkFloatCotWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "cot_with_period" 1 parseLogBase FloatDialect.cotWithPeriodPrecRound

/-- `Float::cot_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.cotRatWithPeriodPrecRound`. -/
def checkFloatCotWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "cot_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.cotRatWithPeriodPrecRound q u)

/-- `Float`'s `cot_pi` family, against `AzFloat.cotPiPrecRound`. -/
def checkFloatCotPi : String → Verdict := checkFloatUnaryWith "cot_pi" FloatDialect.cotPiPrecRound

/-- `Float::cot_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.cotPiRatPrecRound`. -/
def checkFloatCotPiRational : String → Verdict :=
  checkFloatOfRational "cot_pi_rational" FloatDialect.cotPiRatPrecRound

/-- `Float`'s `atan` family, against `AzFloat.atanPrecRound`. -/
def checkFloatAtan : String → Verdict := checkFloatUnaryWith "atan" FloatDialect.atanPrecRound

/-- `Float::atan_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.atanRatPrecRound`. -/
def checkFloatAtanRational : String → Verdict :=
  checkFloatOfRational "atan_rational" FloatDialect.atanRatPrecRound

/-- `Float`'s `atan_with_period` family (`(x).atan_with_period[…](u, …)`), against
`AzFloat.atanWithPeriodPrecRound`. -/
def checkFloatAtanWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "atan_with_period" 1 parseLogBase
    (fun x u => FloatDialect.atanWithPeriodPrecRound x u)

/-- `Float::atan_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.atanRatWithPeriodPrecRound`. -/
def checkFloatAtanWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.atanRatWithPeriodPrecRound q u)

/-- `Float`'s `atan_pi` family, against `AzFloat.atanPiPrecRound`. -/
def checkFloatAtanPi : String → Verdict :=
  checkFloatUnaryWith "atan_pi" FloatDialect.atanPiPrecRound

/-- `Float::atan_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.atanPiRatPrecRound`. -/
def checkFloatAtanPiRational : String → Verdict :=
  checkFloatOfRational "atan_pi_rational" FloatDialect.atanPiRatPrecRound

/-- The precision of Malachite's `atan2` without a precision: the larger of the arguments'. -/
def atan2Precision (y x : Fl) : Nat := combined y x

/-- `Float`'s `atan2` family, `(y).atan2[…](x, …)`, against `AzFloat.atan2PrecRound`. -/
def checkFloatAtan2 (line : String) : Verdict :=
  checkFloatUnaryArgsWith "atan2" 1 (fun | [x] => parseFloat (stripRef x) | _ => none)
    FloatDialect.atan2PrecRound line [] (some atan2Precision)

/-- `Float::atan2_rational_prec[_round][_ref](y, x, p[, rm])`, against
`AzFloat.atan2RatPrecRound`. -/
def checkFloatAtan2Rational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan2_rational" 1 (fun | [x] => parseAzRat (stripRef x) | _ => none)
    FloatDialect.atan2RatPrecRound

/-- `x` and the period `u` of an `atan2_with_period` line. -/
def parseAtan2Period (parseX : String → Option α) : List String → Option (α × UInt64)
  | [x, u] => do pure ((← parseX (stripRef x)), (← parseLogBase [u]))
  | _ => none

/-- `Float`'s `atan2_with_period` family, `(y).atan2_with_period[…](x, u, …)`, against
`AzFloat.atan2WithPeriodPrecRound`. -/
def checkFloatAtan2WithPeriod (line : String) : Verdict :=
  checkFloatUnaryArgsWith "atan2_with_period" 2 (parseAtan2Period parseFloat)
    (fun y xu => FloatDialect.atan2WithPeriodPrecRound y xu.1 xu.2) line []
    (some fun y xu => atan2Precision y xu.1)

/-- `Float::atan2_with_period_rational_prec[_round][_ref](y, x, u, p[, rm])`, against
`AzFloat.atan2RatWithPeriodPrecRound`. -/
def checkFloatAtan2WithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan2_with_period_rational" 2 (parseAtan2Period parseAzRat)
    (fun y xu => FloatDialect.atan2RatWithPeriodPrecRound y xu.1 xu.2)

/-- `Float`'s `atan2_pi` family, `(y).atan2_pi[…](x, …)`, against `AzFloat.atan2PiPrecRound`. -/
def checkFloatAtan2Pi (line : String) : Verdict :=
  checkFloatUnaryArgsWith "atan2_pi" 1 (fun | [x] => parseFloat (stripRef x) | _ => none)
    FloatDialect.atan2PiPrecRound line [] (some atan2Precision)

/-- `Float::atan2_pi_rational_prec[_round][_ref](y, x, p[, rm])`, against
`AzFloat.atan2PiRatPrecRound`. -/
def checkFloatAtan2PiRational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan2_pi_rational" 1
    (fun | [x] => parseAzRat (stripRef x) | _ => none) FloatDialect.atan2PiRatPrecRound

/-- `Float`'s `asin` family, against `AzFloat.asinPrecRound`. -/
def checkFloatAsin : String → Verdict := checkFloatUnaryWith "asin" FloatDialect.asinPrecRound

/-- `Float::asin_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asinRatPrecRound`. -/
def checkFloatAsinRational : String → Verdict :=
  checkFloatOfRational "asin_rational" FloatDialect.asinRatPrecRound

/-- `Float`'s `asin_with_period` family (`(x).asin_with_period[…](u, …)`), against
`AzFloat.asinWithPeriodPrecRound`. -/
def checkFloatAsinWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "asin_with_period" 1 parseLogBase
    (fun x u => FloatDialect.asinWithPeriodPrecRound x u)

/-- `Float::asin_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.asinRatWithPeriodPrecRound`. -/
def checkFloatAsinWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "asin_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.asinRatWithPeriodPrecRound q u)

/-- `Float`'s `asin_pi` family, against `AzFloat.asinPiPrecRound`. -/
def checkFloatAsinPi : String → Verdict :=
  checkFloatUnaryWith "asin_pi" FloatDialect.asinPiPrecRound

/-- `Float::asin_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.asinPiRatPrecRound`. -/
def checkFloatAsinPiRational : String → Verdict :=
  checkFloatOfRational "asin_pi_rational" FloatDialect.asinPiRatPrecRound

/-- `Float`'s `acos` family, against `AzFloat.acosPrecRound`. -/
def checkFloatAcos : String → Verdict := checkFloatUnaryWith "acos" FloatDialect.acosPrecRound

/-- `Float::acos_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acosRatPrecRound`. -/
def checkFloatAcosRational : String → Verdict :=
  checkFloatOfRational "acos_rational" FloatDialect.acosRatPrecRound

/-- `Float`'s `acos_with_period` family (`(x).acos_with_period[…](u, …)`), against
`AzFloat.acosWithPeriodPrecRound`. -/
def checkFloatAcosWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "acos_with_period" 1 parseLogBase
    (fun x u => FloatDialect.acosWithPeriodPrecRound x u)

/-- `Float::acos_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.acosRatWithPeriodPrecRound`. -/
def checkFloatAcosWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "acos_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.acosRatWithPeriodPrecRound q u)

/-- `Float`'s `acos_pi` family, against `AzFloat.acosPiPrecRound`. -/
def checkFloatAcosPi : String → Verdict :=
  checkFloatUnaryWith "acos_pi" FloatDialect.acosPiPrecRound

/-- `Float::acos_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.acosPiRatPrecRound`. -/
def checkFloatAcosPiRational : String → Verdict :=
  checkFloatOfRational "acos_pi_rational" FloatDialect.acosPiRatPrecRound

/-- `Float`'s `asec` family, against `AzFloat.asecPrecRound`. -/
def checkFloatAsec : String → Verdict := checkFloatUnaryWith "asec" FloatDialect.asecPrecRound

/-- `Float::asec_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asecRatPrecRound`. -/
def checkFloatAsecRational : String → Verdict :=
  checkFloatOfRational "asec_rational" FloatDialect.asecRatPrecRound

/-- `Float`'s `asec_with_period` family (`(x).asec_with_period[…](u, …)`), against
`AzFloat.asecWithPeriodPrecRound`. -/
def checkFloatAsecWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "asec_with_period" 1 parseLogBase
    (fun x u => FloatDialect.asecWithPeriodPrecRound x u)

/-- `Float::asec_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.asecRatWithPeriodPrecRound`. -/
def checkFloatAsecWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "asec_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.asecRatWithPeriodPrecRound q u)

/-- `Float`'s `asec_pi` family, against `AzFloat.asecPiPrecRound`. -/
def checkFloatAsecPi : String → Verdict :=
  checkFloatUnaryWith "asec_pi" FloatDialect.asecPiPrecRound

/-- `Float::asec_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.asecPiRatPrecRound`. -/
def checkFloatAsecPiRational : String → Verdict :=
  checkFloatOfRational "asec_pi_rational" FloatDialect.asecPiRatPrecRound

/-- `Float`'s `acsc` family, against `AzFloat.acscPrecRound`. -/
def checkFloatAcsc : String → Verdict := checkFloatUnaryWith "acsc" FloatDialect.acscPrecRound

/-- `Float::acsc_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acscRatPrecRound`. -/
def checkFloatAcscRational : String → Verdict :=
  checkFloatOfRational "acsc_rational" FloatDialect.acscRatPrecRound

/-- `Float`'s `acsc_with_period` family (`(x).acsc_with_period[…](u, …)`), against
`AzFloat.acscWithPeriodPrecRound`. -/
def checkFloatAcscWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "acsc_with_period" 1 parseLogBase
    (fun x u => FloatDialect.acscWithPeriodPrecRound x u)

/-- `Float::acsc_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.acscRatWithPeriodPrecRound`. -/
def checkFloatAcscWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "acsc_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.acscRatWithPeriodPrecRound q u)

/-- `Float`'s `acsc_pi` family, against `AzFloat.acscPiPrecRound`. -/
def checkFloatAcscPi : String → Verdict :=
  checkFloatUnaryWith "acsc_pi" FloatDialect.acscPiPrecRound

/-- `Float::acsc_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.acscPiRatPrecRound`. -/
def checkFloatAcscPiRational : String → Verdict :=
  checkFloatOfRational "acsc_pi_rational" FloatDialect.acscPiRatPrecRound

/-- `Float`'s `acot` family, against `AzFloat.acotPrecRound`. -/
def checkFloatAcot : String → Verdict := checkFloatUnaryWith "acot" FloatDialect.acotPrecRound

/-- `Float::acot_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acotRatPrecRound`. -/
def checkFloatAcotRational : String → Verdict :=
  checkFloatOfRational "acot_rational" FloatDialect.acotRatPrecRound

/-- `Float`'s `acot_with_period` family (`(x).acot_with_period[…](u, …)`), against
`AzFloat.acotWithPeriodPrecRound`. -/
def checkFloatAcotWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "acot_with_period" 1 parseLogBase FloatDialect.acotWithPeriodPrecRound

/-- `Float::acot_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.acotRatWithPeriodPrecRound`. -/
def checkFloatAcotWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "acot_with_period_rational" 1 parseLogBase
    (fun q u => FloatDialect.acotRatWithPeriodPrecRound q u)

/-- `Float`'s `acot_pi` family, against `AzFloat.acotPiPrecRound`. -/
def checkFloatAcotPi : String → Verdict :=
  checkFloatUnaryWith "acot_pi" FloatDialect.acotPiPrecRound

/-- `Float::acot_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.acotPiRatPrecRound`. -/
def checkFloatAcotPiRational : String → Verdict :=
  checkFloatOfRational "acot_pi_rational" FloatDialect.acotPiRatPrecRound

/-- `Float`'s `sinh` family, against `AzFloat.sinhPrecRound`. -/
def checkFloatSinh : String → Verdict := checkFloatUnaryWith "sinh" FloatDialect.sinhPrecRound

/-- `Float::sinh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sinhRatPrecRound`. -/
def checkFloatSinhRational : String → Verdict :=
  checkFloatOfRational "sinh_rational" FloatDialect.sinhRatPrecRound

/-- `Float`'s `cosh` family, against `AzFloat.coshPrecRound`. -/
def checkFloatCosh : String → Verdict := checkFloatUnaryWith "cosh" FloatDialect.coshPrecRound

/-- `Float::cosh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.coshRatPrecRound`. -/
def checkFloatCoshRational : String → Verdict :=
  checkFloatOfRational "cosh_rational" FloatDialect.coshRatPrecRound

/-- `Float`'s `sinh_cosh` family, against `AzFloat.sinhCoshPrecRound`. -/
def checkFloatSinhCosh : String → Verdict :=
  checkFloatUnaryWith₂ "sinh_cosh" FloatDialect.sinhCoshPrecRound

/-- `Float::sinh_cosh_rational_prec[_round][_ref](q, p[, rm])`, against
`AzFloat.sinhCoshRatPrecRound`. -/
def checkFloatSinhCoshRational : String → Verdict :=
  checkFloatOfRational₂ "sinh_cosh_rational" FloatDialect.sinhCoshRatPrecRound

/-- `Float`'s `tanh` family, against `AzFloat.tanhPrecRound`. -/
def checkFloatTanh : String → Verdict := checkFloatUnaryWith "tanh" FloatDialect.tanhPrecRound

/-- `Float::tanh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.tanhRatPrecRound`. -/
def checkFloatTanhRational : String → Verdict :=
  checkFloatOfRational "tanh_rational" FloatDialect.tanhRatPrecRound

/-- `Float`'s `sech` family, against `AzFloat.sechPrecRound`. -/
def checkFloatSech : String → Verdict := checkFloatUnaryWith "sech" FloatDialect.sechPrecRound

/-- `Float::sech_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sechRatPrecRound`. -/
def checkFloatSechRational : String → Verdict :=
  checkFloatOfRational "sech_rational" FloatDialect.sechRatPrecRound

/-- `Float`'s `csch` family, against `AzFloat.cschPrecRound`. -/
def checkFloatCsch : String → Verdict := checkFloatUnaryWith "csch" FloatDialect.cschPrecRound

/-- `Float::csch_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cschRatPrecRound`. -/
def checkFloatCschRational : String → Verdict :=
  checkFloatOfRational "csch_rational" FloatDialect.cschRatPrecRound

/-- `Float`'s `coth` family, against `AzFloat.cothPrecRound`. -/
def checkFloatCoth : String → Verdict := checkFloatUnaryWith "coth" FloatDialect.cothPrecRound

/-- `Float::coth_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cothRatPrecRound`. -/
def checkFloatCothRational : String → Verdict :=
  checkFloatOfRational "coth_rational" FloatDialect.cothRatPrecRound

/-- `Float`'s `asinh` family, against `AzFloat.asinhPrecRound`. -/
def checkFloatAsinh : String → Verdict := checkFloatUnaryWith "asinh" FloatDialect.asinhPrecRound

/-- `Float::asinh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asinhRatPrecRound`. -/
def checkFloatAsinhRational : String → Verdict :=
  checkFloatOfRational "asinh_rational" FloatDialect.asinhRatPrecRound

/-- `Float`'s `acosh` family, against `AzFloat.acoshPrecRound`. -/
def checkFloatAcosh : String → Verdict := checkFloatUnaryWith "acosh" FloatDialect.acoshPrecRound

/-- `Float::acosh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acoshRatPrecRound`. -/
def checkFloatAcoshRational : String → Verdict :=
  checkFloatOfRational "acosh_rational" FloatDialect.acoshRatPrecRound

/-- `Float`'s `atanh` family, against `AzFloat.atanhPrecRound`. -/
def checkFloatAtanh : String → Verdict := checkFloatUnaryWith "atanh" FloatDialect.atanhPrecRound

/-- `Float::atanh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.atanhRatPrecRound`. -/
def checkFloatAtanhRational : String → Verdict :=
  checkFloatOfRational "atanh_rational" FloatDialect.atanhRatPrecRound

/-- `Float`'s `asech` family, against `AzFloat.asechPrecRound`. -/
def checkFloatAsech : String → Verdict := checkFloatUnaryWith "asech" FloatDialect.asechPrecRound

/-- `Float::asech_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asechRatPrecRound`. -/
def checkFloatAsechRational : String → Verdict :=
  checkFloatOfRational "asech_rational" FloatDialect.asechRatPrecRound

/-- `Float`'s `acsch` family, against `AzFloat.acschPrecRound`. -/
def checkFloatAcsch : String → Verdict := checkFloatUnaryWith "acsch" FloatDialect.acschPrecRound

/-- `Float::acsch_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acschRatPrecRound`. -/
def checkFloatAcschRational : String → Verdict :=
  checkFloatOfRational "acsch_rational" FloatDialect.acschRatPrecRound

/-- `Float`'s `acoth` family, against `AzFloat.acothPrecRound`. -/
def checkFloatAcoth : String → Verdict := checkFloatUnaryWith "acoth" FloatDialect.acothPrecRound

/-- `Float::acoth_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acothRatPrecRound`. -/
def checkFloatAcothRational : String → Verdict :=
  checkFloatOfRational "acoth_rational" FloatDialect.acothRatPrecRound

/-- `Float`'s `sqrt` family in every shape (`_ref`, assign, …), against `AzFloat.sqrtPrecRound`. -/
def checkFloatSqrtAll : String → Verdict := checkFloatUnaryWith "sqrt" FloatDialect.sqrtPrecRound

/-- `Float`'s `reciprocal_sqrt` family in every shape, against `AzFloat.rsqrtPrecRound`. -/
def checkFloatReciprocalSqrtAll : String → Verdict :=
  checkFloatUnaryWith "reciprocal_sqrt" FloatDialect.rsqrtPrecRound

/-- `sqrt_unsigned_prec[_round](n, p[, rm]) = (r, o)`, against `AzFloat.sqrtRatPrecRound`. -/
def checkFloatSqrtUnsigned (line : String) : Verdict := do
  let (method, args, res) ←
    match functionCall line "sqrt_unsigned_prec_round", functionCall line "sqrt_unsigned_prec" with
    | some (args, res), _ => pure ("sqrt_unsigned_prec_round", args, res)
    | _, some (args, res) => pure ("sqrt_unsigned_prec", args, res)
    | _, _ => fail "not a sqrt_unsigned line"
  let (n, p, rm) ← match args with
    | [n, p, rm] => pure (n, p, some rm)
    | [n, p] => pure (n, p, none)
    | _ => fail s!"{method}: unexpected arguments"
  let n ← expect "n" (parseAzRat n)
  let p ← expect "precision" (parseNat p)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult method (FloatDialect.sqrtRatPrecRound n p) rm
  expectFloatPair method computed (← parseFloatPair res)

/-- The default precision of Malachite's functions of three floats, the largest of theirs
(`AzBigExpFloat.fusedPrecision`). -/
def fusedPrec (x y z : Fl) : Nat :=
  AzBigExpFloat.fusedPrecision (FloatDialect.big x) (FloatDialect.big y) (FloatDialect.big z)

/-- `checkFloatFusedWith` for three floats. -/
def checkFloatFused (name : String)
    (f : Fl → Fl → Fl → Nat → RoundingMode → Fl × Ordering) :
    String → Verdict :=
  checkFloatFusedWith name name parseFloat fusedPrec f

def checkFloatAddMul : String → Verdict := checkFloatFused "add_mul" FloatDialect.addMulPrecRound

def checkFloatSubMul : String → Verdict := checkFloatFused "sub_mul" FloatDialect.subMulPrecRound

/-- `x + y·z` and `x − y·z` with a rational `z`: Malachite's `add_mul_rational_*` methods and its
`add_mul` with a `Rational` argument, against `AzFloat.addMulRatPrecRound` and
`subMulRatPrecRound`; the default precision is the larger of `x`'s and `y`'s. -/
def checkFloatAddMulRational : String → Verdict :=
  checkFloatFusedWith "add_mul" "add_mul_rational" parseAzRat
    (fun x y _ => maxPrec x y) FloatDialect.addMulRatPrecRound

def checkFloatSubMulRational : String → Verdict :=
  checkFloatFusedWith "sub_mul" "sub_mul_rational" parseAzRat
    (fun x y _ => maxPrec x y) FloatDialect.subMulRatPrecRound

/-- `x·y ± z·w` in any of the demos' shapes: `(x).method(y, z, w, …) = r` or
`a := x; a.method(y, z, w, …); a = r`, the method `name` followed by any of `_prec`, `_round`,
`_assign`, and the `_val_ref`-style suffixes, with the precision and rounding mode read off the
method name as in `checkFloatFusedWith`; the default precision is the largest of the four. -/
def checkFloatFused4With {α : Type} (name altName : String) (parseW : String → Option α)
    (defaultPrec : Fl → Fl → Fl → α → Nat)
    (f : Fl → Fl → Fl → α → Nat → RoundingMode → Fl × Ordering)
    (line : String) : Verdict := do
  let (x, method, args, res, withOrdering) ← if line.startsWith "a := " then
      match line.splitOn "; " with
      | [a, b, c] =>
        if !(b.startsWith "a." && c.startsWith "a = ") then fail "not an assignment line"
        let call := dropChars b 2
        let some (args, _) := splitParenthesized call | fail "not a method call"
        pure (dropChars a 5, (call.splitOn "(").headD "", args, dropChars c 4, false)
      | _ => fail "not an assignment line"
    else do
      let (lhs, rhs) ← expect "an `x.f(…) = r` line" (splitEquals line)
      let some (x, rest) := splitParenthesized lhs | fail "no receiver"
      if !rest.startsWith "." then fail "not a method call"
      let call := dropChars rest 1
      let some (args, _) := splitParenthesized call | fail "not a method call"
      pure (x, (call.splitOn "(").headD "", args, rhs, (trim rhs).startsWith "(")
  let base ← if method == altName || method.startsWith s!"{altName}_" then pure altName
    else if method == name || method.startsWith s!"{name}_" then pure name
    else fail s!"not a {name} line"
  let tags := (dropChars method base.length).splitOn "_"
  let hasPrec := tags.contains "prec"
  let hasRound := tags.contains "round"
  let x ← expect "x" (parseFloat (stripRef x))
  let (y, z, w, p, rm) ← match splitArgs args, hasPrec, hasRound with
    | [y, z, w, p, rm], true, true => pure (y, z, w, some p, some rm)
    | [y, z, w, p], true, false => pure (y, z, w, some p, none)
    | [y, z, w, rm], false, true => pure (y, z, w, none, some rm)
    | [y, z, w], false, false => pure (y, z, w, none, none)
    | _, _, _ => fail s!"{method}: wrong number of arguments"
  let y ← expect "y" (parseFloat y)
  let z ← expect "z" (parseFloat z)
  let w ← expect "w" (parseW w)
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure (defaultPrec x y z w)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult name (f x y z w p) rm
  if withOrdering then expectFloatPair method computed (← parseFloatPair res)
  else
    expectFloat method computed.1 (← expect "r" (parseFloat res))
    match assignOrdering line with
    | some o =>
      let o ← expect "ordering" (parseOrdering o)
      if computed.2 != o then
        disagree s!"{method}: Azurite computed {orderingName computed.2}, Malachite printed \
          {orderingName o}"
    | none => pure ()

/-- `checkFloatFused4With` for four floats. -/
def checkFloatFused4 (name : String)
    (f : Fl → Fl → Fl → Fl → Nat → RoundingMode → Fl × Ordering) :
    String → Verdict :=
  checkFloatFused4With name name parseFloat
    (fun x y z w => AzBigExpFloat.fusedPrecision₄ (FloatDialect.big x) (FloatDialect.big y)
      (FloatDialect.big z) (FloatDialect.big w)) f

def checkFloatMulAddMul : String → Verdict :=
  checkFloatFused4 "mul_add_mul" FloatDialect.mulAddMulPrecRound

def checkFloatMulSubMul : String → Verdict :=
  checkFloatFused4 "mul_sub_mul" FloatDialect.mulSubMulPrecRound

/-- `x·y ± z·w` with a rational `w`: Malachite's `mul_add_mul_rational_*` methods and its
`mul_add_mul` with a `Rational` argument, against `AzFloat.mulAddMulRatPrecRound` and
`mulSubMulRatPrecRound`; the default precision is the largest of the three floats'. -/
def checkFloatMulAddMulRational : String → Verdict :=
  checkFloatFused4With "mul_add_mul" "mul_add_mul_rational" parseAzRat
    (fun x y z _ => fusedPrec x y z) FloatDialect.mulAddMulRatPrecRound

def checkFloatMulSubMulRational : String → Verdict :=
  checkFloatFused4With "mul_sub_mul" "mul_sub_mul_rational" parseAzRat
    (fun x y z _ => fusedPrec x y z) FloatDialect.mulSubMulRatPrecRound

/-! ### Remainder and rounding to an integer -/

/-- The truncated remainder `x % y` and its `_prec`, `_round`, and `_prec_round` forms:
`AzFloat.remPrecRound`. -/
def checkFloatRem : String → Verdict := checkFloatBinary "%" "rem" FloatDialect.remPrecRound

/-- `(x).round_to_integer[_prec|_round|_prec_round](…) = (r, o, b)`: `roundToIntegerPrecRound`,
which returns the rounded integer, its comparison with `x`, and whether `x` was an integer; the
precision defaults to `x`'s and the mode to `Nearest`. -/
def checkFloatRoundToInteger (line : String) : Verdict := do
  let (lhs, rhs) ← expect "an `x.round_to_integer…(…) = (r, o, b)` line" (splitEquals line)
  let some (x, rest) := splitParenthesized lhs | fail "no receiver"
  if !rest.startsWith ".round_to_integer" then fail "not a round_to_integer line"
  let call := dropChars rest 1
  let method := (call.splitOn "(").headD ""
  let some (args, _) := splitParenthesized call | fail "not a method call"
  let x ← expect "x" (parseFloat (stripRef x))
  let (p, rm) ← match method, splitArgs args with
    | "round_to_integer", [] => pure (none, none)
    | "round_to_integer_prec", [p] => pure (some p, none)
    | "round_to_integer_round", [rm] => pure (none, some rm)
    | "round_to_integer_prec_round", [p, rm] => pure (some p, some rm)
    | _, _ => fail s!"{method}: unexpected arguments"
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure (precOf x)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let (r, o, b) ← match splitTopLevel (dropRightChars (dropChars (trim rhs) 1) 1) ',' with
    | [r, o, b] => pure (trim r, trim o, trim b)
    | _ => fail "not an `(r, o, b)` result"
  let printed ← expect "r" (parseFloat r)
  let o ← expect "ordering" (parseOrdering o)
  let b ← expect "bool" (parseBool b)
  let isInt := (FloatDialect.roundToIntegerPrecRound x p .Nearest).2.2
  let computed ← roundedResult method
    (fun m => let (v, c, _) := FloatDialect.roundToIntegerPrecRound x p m; (v, c)) rm
  expectFloatPair method computed (printed, o)
  expectEq s!"{method}: is an integer" isInt b

/-- `(x).round_to_integer_then_prec_round(irm, p, rm) = (r, o)`: `roundToIntegerThenPrecRound`,
the integer rounding in `irm` followed by the rounding to `p` bits in `rm`. -/
def checkFloatRoundToIntegerThen (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.round_to_integer_then_prec_round(irm, p, rm) = (r, o)` line"
    (methodCall line "round_to_integer_then_prec_round")
  let (irm, p, rm) ← match args with
    | [irm, p, rm] => pure (irm, p, rm)
    | _ => fail "round_to_integer_then_prec_round takes three arguments"
  let x ← expect "x" (parseFloat x)
  let irm ← match ← expect "integer rounding mode" (parseRounding irm) with
    | .mode m => pure m
    | .exact => disagree "Malachite printed an Exact integer rounding"
  let p ← expect "precision" (parseNat p)
  let rm ← expect "rounding mode" (parseRounding rm)
  let computed ← roundedResult "round_to_integer_then_prec_round"
    (FloatDialect.roundToIntegerThenPrecRound x irm p) rm
  expectFloatPair "round_to_integer_then_prec_round" computed (← parseFloatPair res)

end Azurite.Oracle
