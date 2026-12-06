/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Elementary
public import Azurite.AzFloat.Conversion
public import Azurite.AzNat.TestBit
public import Azurite.AzRat.Mul
public import Azurite.AzRat.Construct
public import Azurite.AzBigExpFloat.Acos
public import Azurite.AzBigExpFloat.AcosPi
public import Azurite.AzBigExpFloat.AcosRat
public import Azurite.AzBigExpFloat.AcosRatWithPeriod
public import Azurite.AzBigExpFloat.AcosWithPeriod
public import Azurite.AzBigExpFloat.Acot
public import Azurite.AzBigExpFloat.AcotPi
public import Azurite.AzBigExpFloat.AcotRat
public import Azurite.AzBigExpFloat.AcotWithPeriod
public import Azurite.AzBigExpFloat.Acsc
public import Azurite.AzBigExpFloat.AcscPi
public import Azurite.AzBigExpFloat.AcscRat
public import Azurite.AzBigExpFloat.AcscWithPeriod
public import Azurite.AzBigExpFloat.Asec
public import Azurite.AzBigExpFloat.AsecPi
public import Azurite.AzBigExpFloat.AsecRat
public import Azurite.AzBigExpFloat.AsecWithPeriod
public import Azurite.AzBigExpFloat.Asin
public import Azurite.AzBigExpFloat.AsinPi
public import Azurite.AzBigExpFloat.AsinRat
public import Azurite.AzBigExpFloat.AsinRatWithPeriod
public import Azurite.AzBigExpFloat.AsinWithPeriod
public import Azurite.AzBigExpFloat.Atan
public import Azurite.AzBigExpFloat.Atan2
public import Azurite.AzBigExpFloat.Atan2Pi
public import Azurite.AzBigExpFloat.Atan2Rat
public import Azurite.AzBigExpFloat.Atan2RatWithPeriod
public import Azurite.AzBigExpFloat.Atan2WithPeriod
public import Azurite.AzBigExpFloat.AtanPi
public import Azurite.AzBigExpFloat.AtanRat
public import Azurite.AzBigExpFloat.AtanRatWithPeriod
public import Azurite.AzBigExpFloat.AtanWithPeriod
public import Azurite.AzBigExpFloat.Cos
public import Azurite.AzBigExpFloat.CosPi
public import Azurite.AzBigExpFloat.CosRat
public import Azurite.AzBigExpFloat.CosRatWithPeriod
public import Azurite.AzBigExpFloat.CosWithPeriod
public import Azurite.AzBigExpFloat.Cot
public import Azurite.AzBigExpFloat.Csc
public import Azurite.AzBigExpFloat.Sec
public import Azurite.AzBigExpFloat.SecWithPeriod
public import Azurite.AzBigExpFloat.Sin
public import Azurite.AzBigExpFloat.SinCos
public import Azurite.AzBigExpFloat.SinCosPi
public import Azurite.AzBigExpFloat.SinCosRat
public import Azurite.AzBigExpFloat.SinCosRatWithPeriod
public import Azurite.AzBigExpFloat.SinCosWithPeriod
public import Azurite.AzBigExpFloat.SinPi
public import Azurite.AzBigExpFloat.SinRat
public import Azurite.AzBigExpFloat.SinRatWithPeriod
public import Azurite.AzBigExpFloat.SinWithPeriod
public import Azurite.AzBigExpFloat.Tan
public import Azurite.AzBigExpFloat.TanPi
public import Azurite.AzBigExpFloat.TanRat
public import Azurite.AzBigExpFloat.TanRatWithPeriod
public import Azurite.AzBigExpFloat.TanWithPeriod

@[expose] public section

/-!
# Trigonometric functions on `AzFloat`

Each function is the `AzBigExpFloat` function followed by `fitRange`, with the signed zeros of
Malachite's documentation (the `AzBigExpFloat` functions already give the poles their signs):

* odd functions keep the sign of a zero argument: `sin`, `tan`, `asin`, `atan`, `acsc`, `acot`
  and their `π` and period variants, and the sine of `sinCos`;
* `csc(±0) = cot(±0) = ±∞` and `acot(±0) = ±π/2`: at `−0` these are the reflection
  `f(−0, m) = −f(+0, −m)` (`reflectNeg`);
* the exact zeros of the period variants (`x/u` a multiple of `1/2` for the sine and tangent, an
  odd multiple of `1/4` for the cosine and cotangent): the sine's zero has the sign of `x`, the
  tangent's the sign of `x` at an even multiple and the opposite one at an odd multiple
  (`tanZeroSign`), the cotangent's the sign of the sine there (`cotZeroSign`), and the cosine's
  is `+0`; the `π` variants are the period variants with `u = 2`;
* `atan2` follows the IEEE table: `atan2(±0, x)` is `±0` for `x` positive or `+0` and `±π` for
  `x` negative or `−0`;
* a rational argument has no signed zero, so the zeros of the rational variants take the sign of
  the rational (`+0` at `0`), and every other exact zero is `+0`.
-/

namespace Azurite.AzFloat

/-! ### Helpers -/

/-- The exact rational value of a finite float (`0` otherwise). -/
def ratOf (x : AzFloat) : AzRat := x.toAzRat?.getD (AzRat.ofAzNats 0 1)

/-- `c · q / u`: a rational argument rescaled to `c`-ths of a period `u`. -/
def scaleTurns (q : AzRat) (c u : Nat) : AzRat :=
  q * AzRat.ofAzNats (AzNat.ofNat c) (AzNat.ofNat u)

/-- The sign of an exact zero of a tangent at `k = 2x/u` half-periods (an integer): the sign of
`x` at an even `k`, the opposite sign at an odd one (Malachite's `tan_with_period`). -/
def tanZeroSign (s : Bool) (k : AzRat) : Bool := s != ratIsOddInteger k

/-- The sign of an exact zero of a cotangent at `m = 4x/u` quarter-periods (an odd integer): the
sign of the sine there, positive exactly when `m ≡ 1 (mod 4)`. -/
def cotZeroSign (m : AzRat) : Bool := m.num.testBit 1 == !m.sign

/-- `fitRange` whose zero sign is only computed for an exact zero result. -/
def fitRangeL (r : AzBigExpFloat × Ordering) (p : Nat) (mode : RoundingMode)
    (zs : Unit → Bool) : AzFloat × Ordering :=
  fitRange r p mode (match r.1 with | .zero => zs () | _ => true)

/-- Reflect an odd function's result through zero: evaluate with the negated rounding mode,
negate, and reverse the comparison (`f(−x, m) = −f(x, −m)`). -/
def reflectNeg (f : RoundingMode → AzFloat × Ordering) (mode : RoundingMode) :
    AzFloat × Ordering :=
  let r := f mode.neg
  (-r.1, r.2.swap)


/-- `acos(x)`, rounded to precision `p` with `mode` (Malachite's `acos_prec_round`). -/
def acosPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acosPrecRound x.big p mode) p mode true

/-- `acos(x) / π`, rounded to precision `p` with `mode` (Malachite's `acos_pi_prec_round`). -/
def acosPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acosPiPrecRound x.big p mode) p mode true

/-- `acos(q) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`acos_pi_rational_prec_round`). -/
def acosPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acosPiRatPrecRound q p mode) p mode true

/-- `acos(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`acos_rational_prec_round`). -/
def acosRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acosRatPrecRound q p mode) p mode true

/-- `acos(q) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `acos_with_period_rational_prec_round`). -/
def acosRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acosRatWithPeriodPrecRound q u p mode) p mode true

/-- `acos(x) · u/(2π), in `u`ths of a turn`, rounded to precision `p` with `mode` (Malachite's
`acos_with_period_prec_round`). -/
def acosWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acosWithPeriodPrecRound x.big u p mode) p mode true

/-- `acot(x)`, rounded to precision `p` with `mode` (Malachite's `acot_prec_round`). -/
def acotPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.acotPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.acotPrecRound x.big p mode) p mode x.signBit

/-- `acot(x) / π`, rounded to precision `p` with `mode` (Malachite's `acot_pi_prec_round`). -/
def acotPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.acotPiPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.acotPiPrecRound x.big p mode) p mode x.signBit

/-- `acot(q) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`acot_pi_rational_prec_round`). -/
def acotPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acotPiRatPrecRound q p mode) p mode q.sign

/-- `acot(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`acot_rational_prec_round`). -/
def acotRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acotRatPrecRound q p mode) p mode q.sign

/-- `acot(q) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `acot_with_period_rational_prec_round`). -/
def acotRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acotRatWithPeriodPrecRound q u p mode) p mode q.sign

/-- `acot(x) · u/(2π), in `u`ths of a turn`, rounded to precision `p` with `mode` (Malachite's
`acot_with_period_prec_round`). -/
def acotWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.acotWithPeriodPrecRound .zero u p
      m) p m true) mode
  else fitRange (AzBigExpFloat.acotWithPeriodPrecRound x.big u p mode) p mode x.signBit

/-- `acsc(x)`, rounded to precision `p` with `mode` (Malachite's `acsc_prec_round`). -/
def acscPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acscPrecRound x.big p mode) p mode x.signBit

/-- `acsc(x) / π`, rounded to precision `p` with `mode` (Malachite's `acsc_pi_prec_round`). -/
def acscPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acscPiPrecRound x.big p mode) p mode x.signBit

/-- `acsc(q) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`acsc_pi_rational_prec_round`). -/
def acscPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acscPiRatPrecRound q p mode) p mode q.sign

/-- `acsc(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`acsc_rational_prec_round`). -/
def acscRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acscRatPrecRound q p mode) p mode q.sign

/-- `acsc(q) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `acsc_with_period_rational_prec_round`). -/
def acscRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acscRatWithPeriodPrecRound q u p mode) p mode q.sign

/-- `acsc(x) · u/(2π), in `u`ths of a turn`, rounded to precision `p` with `mode` (Malachite's
`acsc_with_period_prec_round`). -/
def acscWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acscWithPeriodPrecRound x.big u p mode) p mode x.signBit

/-- `asec(x)`, rounded to precision `p` with `mode` (Malachite's `asec_prec_round`). -/
def asecPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asecPrecRound x.big p mode) p mode true

/-- `asec(x) / π`, rounded to precision `p` with `mode` (Malachite's `asec_pi_prec_round`). -/
def asecPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asecPiPrecRound x.big p mode) p mode true

/-- `asec(q) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`asec_pi_rational_prec_round`). -/
def asecPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asecPiRatPrecRound q p mode) p mode true

/-- `asec(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`asec_rational_prec_round`). -/
def asecRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asecRatPrecRound q p mode) p mode true

/-- `asec(q) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `asec_with_period_rational_prec_round`). -/
def asecRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asecRatWithPeriodPrecRound q u p mode) p mode true

/-- `asec(x) · u/(2π), in `u`ths of a turn`, rounded to precision `p` with `mode` (Malachite's
`asec_with_period_prec_round`). -/
def asecWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asecWithPeriodPrecRound x.big u p mode) p mode true

/-- `asin(x)`, rounded to precision `p` with `mode` (Malachite's `asin_prec_round`). -/
def asinPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinPrecRound x.big p mode) p mode x.signBit

/-- `asin(x) / π`, rounded to precision `p` with `mode` (Malachite's `asin_pi_prec_round`). -/
def asinPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinPiPrecRound x.big p mode) p mode x.signBit

/-- `asin(q) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`asin_pi_rational_prec_round`). -/
def asinPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinPiRatPrecRound q p mode) p mode q.sign

/-- `asin(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`asin_rational_prec_round`). -/
def asinRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinRatPrecRound q p mode) p mode q.sign

/-- `asin(q) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `asin_with_period_rational_prec_round`). -/
def asinRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinRatWithPeriodPrecRound q u p mode) p mode q.sign

/-- `asin(x) · u/(2π), in `u`ths of a turn`, rounded to precision `p` with `mode` (Malachite's
`asin_with_period_prec_round`). -/
def asinWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinWithPeriodPrecRound x.big u p mode) p mode x.signBit

/-- `atan(x)`, rounded to precision `p` with `mode` (Malachite's `atan_prec_round`). -/
def atanPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanPrecRound x.big p mode) p mode x.signBit

/-- `atan2(y) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`atan2_pi_rational_prec_round`). -/
def atan2PiRatPrecRound (y x : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atan2PiRatPrecRound y x p mode) p mode true

/-- `atan2(y)` of a rational, rounded to precision `p` with `mode` (Malachite's
`atan2_rational_prec_round`). -/
def atan2RatPrecRound (y x : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atan2RatPrecRound y x p mode) p mode true

/-- `atan2(y) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `atan2_with_period_rational_prec_round`). A zero result has the sign of `y` (it is
`−0` only for `u = 0` and `y < 0`, as in the `Float` form `f(y, x, 0) = ±0`; a rational `0` is
unsigned, so `y = 0` gives `+0`). -/
def atan2RatWithPeriodPrecRound (y x : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atan2RatWithPeriodPrecRound y x u p mode) p mode y.sign

/-- `atan(x) / π`, rounded to precision `p` with `mode` (Malachite's `atan_pi_prec_round`). -/
def atanPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanPiPrecRound x.big p mode) p mode x.signBit

/-- `atan(q) / π` of a rational, rounded to precision `p` with `mode` (Malachite's
`atan_pi_rational_prec_round`). -/
def atanPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanPiRatPrecRound q p mode) p mode q.sign

/-- `atan(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`atan_rational_prec_round`). -/
def atanRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanRatPrecRound q p mode) p mode q.sign

/-- `atan(q) · u/(2π), in `u`ths of a turn` of a rational, rounded to precision `p` with `mode`
(Malachite's `atan_with_period_rational_prec_round`). -/
def atanRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanRatWithPeriodPrecRound q u p mode) p mode q.sign

/-- `atan(x) · u/(2π), in `u`ths of a turn`, rounded to precision `p` with `mode` (Malachite's
`atan_with_period_prec_round`). -/
def atanWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanWithPeriodPrecRound x.big u p mode) p mode x.signBit

/-- `cos(x)`, rounded to precision `p` with `mode` (Malachite's `cos_prec_round`). -/
def cosPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cosPrecRound x.big p mode) p mode true

/-- `cos(πx)`, rounded to precision `p` with `mode` (Malachite's `cos_pi_prec_round`). -/
def cosPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cosPiPrecRound x.big p mode) p mode true

/-- `cos(πq)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cos_pi_rational_prec_round`). -/
def cosPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cosPiRatPrecRound q p mode) p mode true

/-- `cos(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cos_rational_prec_round`). -/
def cosRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cosRatPrecRound q p mode) p mode true

/-- `cos(2πq/u)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cos_with_period_rational_prec_round`). -/
def cosRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cosRatWithPeriodPrecRound q u p mode) p mode true

/-- `cos(2πx/u)`, rounded to precision `p` with `mode` (Malachite's `cos_with_period_prec_round`).
-/
def cosWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cosWithPeriodPrecRound x.big u p mode) p mode true

/-- `cot(x)`, rounded to precision `p` with `mode` (Malachite's `cot_prec_round`). -/
def cotPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m =>
      fitRange (AzBigExpFloat.cotLimPrecRound .zero p m) p m true) mode
  else fitRange (AzBigExpFloat.cotLimPrecRound x.big p mode) p mode true

/-- `cot(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cot_rational_prec_round`). -/
def cotRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cotRatLimPrecRound q p mode) p mode true

/-- `cot(2πx/u)`, rounded to precision `p` with `mode` (Malachite's `cot_with_period_prec_round`).
-/
def cotWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m =>
      fitRangeL (AzBigExpFloat.cotWithPeriodLimPrecRound .zero u p m) p m
        (fun _ => cotZeroSign (scaleTurns (ratOf posZero) 4 u.toNat))) mode
  else fitRangeL (AzBigExpFloat.cotWithPeriodLimPrecRound x.big u p mode)
      p mode (fun _ => cotZeroSign (scaleTurns (ratOf x) 4 u.toNat))

/-- `cot(2πq/u)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cot_with_period_rational_prec_round`). -/
def cotRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRangeL (AzBigExpFloat.cotRatWithPeriodLimPrecRound q u p mode)
      p mode (fun _ => cotZeroSign (scaleTurns q 4 u.toNat))

/-- `cot(πx)`, rounded to precision `p` with `mode` (Malachite's `cot_pi_prec_round`). -/
def cotPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRangeL (AzBigExpFloat.cotPiLimPrecRound .zero p m)
      p m (fun _ => cotZeroSign (scaleTurns (ratOf posZero) 2 1))) mode
  else fitRangeL (AzBigExpFloat.cotPiLimPrecRound x.big p mode)
      p mode (fun _ => cotZeroSign (scaleTurns (ratOf x) 2 1))

/-- `cot(πq)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cot_pi_rational_prec_round`). -/
def cotPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRangeL (AzBigExpFloat.cotPiRatLimPrecRound q p mode)
      p mode (fun _ => cotZeroSign (scaleTurns q 2 1))

/-- `csc(x)`, rounded to precision `p` with `mode` (Malachite's `csc_prec_round`). -/
def cscPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m =>
      fitRange (AzBigExpFloat.cscLimPrecRound .zero p m) p m true) mode
  else fitRange (AzBigExpFloat.cscLimPrecRound x.big p mode) p mode true

/-- `csc(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`csc_rational_prec_round`). -/
def cscRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cscRatLimPrecRound q p mode) p mode true

/-- `csc(2πx/u)`, rounded to precision `p` with `mode` (Malachite's `csc_with_period_prec_round`).
-/
def cscWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.cscWithPeriodLimPrecRound .zero u p
      m) p m true) mode
  else fitRange (AzBigExpFloat.cscWithPeriodLimPrecRound x.big u p mode) p mode true

/-- `csc(2πq/u)` of a rational, rounded to precision `p` with `mode` (Malachite's
`csc_with_period_rational_prec_round`). -/
def cscRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cscRatWithPeriodLimPrecRound q u p mode) p mode true

/-- `csc(πx)`, rounded to precision `p` with `mode` (Malachite's `csc_pi_prec_round`). -/
def cscPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.cscPiLimPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.cscPiLimPrecRound x.big p mode) p mode true

/-- `csc(πq)` of a rational, rounded to precision `p` with `mode` (Malachite's
`csc_pi_rational_prec_round`). -/
def cscPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cscPiRatLimPrecRound q p mode) p mode true

/-- `sec(x)`, rounded to precision `p` with `mode` (Malachite's `sec_prec_round`). -/
def secPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.secPrecRound x.big p mode) p mode true

/-- `sec(2πx/u)`, rounded to precision `p` with `mode` (Malachite's `sec_with_period_prec_round`).
-/
def secWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.secWithPeriodLimPrecRound x.big u p mode) p mode true

/-- `sec(2πq/u)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sec_with_period_rational_prec_round`). -/
def secRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.secRatWithPeriodLimPrecRound q u p mode) p mode true

/-- `sec(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sec_rational_prec_round`). -/
def secRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.secRatPrecRound q p mode) p mode true

/-- `sec(πx)`, rounded to precision `p` with `mode` (Malachite's `sec_pi_prec_round`). -/
def secPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.secPiLimPrecRound x.big p mode) p mode true

/-- `sec(πq)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sec_pi_rational_prec_round`). -/
def secPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.secPiRatLimPrecRound q p mode) p mode true

/-- `sin(x)`, rounded to precision `p` with `mode` (Malachite's `sin_prec_round`). -/
def sinPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinPrecRound x.big p mode) p mode x.signBit

/-- `sin(πx)`, rounded to precision `p` with `mode` (Malachite's `sin_pi_prec_round`). -/
def sinPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinPiPrecRound x.big p mode) p mode x.signBit

/-- `sin(πq)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sin_pi_rational_prec_round`). -/
def sinPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinPiRatPrecRound q p mode) p mode q.sign

/-- `sin(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sin_rational_prec_round`). -/
def sinRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinRatPrecRound q p mode) p mode q.sign

/-- `sin(2πq/u)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sin_with_period_rational_prec_round`). -/
def sinRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinRatWithPeriodPrecRound q u p mode) p mode q.sign

/-- `sin(2πx/u)`, rounded to precision `p` with `mode` (Malachite's `sin_with_period_prec_round`).
-/
def sinWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinWithPeriodPrecRound x.big u p mode) p mode x.signBit

/-- `tan(x)`, rounded to precision `p` with `mode` (Malachite's `tan_prec_round`). -/
def tanPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.tanPrecRound x.big p mode) p mode x.signBit

/-- `tan(πx)`, rounded to precision `p` with `mode` (Malachite's `tan_pi_prec_round`). -/
def tanPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRangeL (AzBigExpFloat.tanPiLimPrecRound x.big p mode)
      p mode (fun _ => tanZeroSign x.signBit (ratOf x))

/-- `tan(πq)` of a rational, rounded to precision `p` with `mode` (Malachite's
`tan_pi_rational_prec_round`). -/
def tanPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRangeL (AzBigExpFloat.tanPiRatLimPrecRound q p mode) p mode (fun _ => tanZeroSign q.sign q)

/-- `tan(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`tan_rational_prec_round`). -/
def tanRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.tanRatPrecRound q p mode) p mode q.sign

/-- `tan(2πq/u)` of a rational, rounded to precision `p` with `mode` (Malachite's
`tan_with_period_rational_prec_round`). -/
def tanRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRangeL (AzBigExpFloat.tanRatWithPeriodLimPrecRound q u p mode)
      p mode (fun _ => tanZeroSign q.sign (scaleTurns q 2 u.toNat))

/-- `tan(2πx/u)`, rounded to precision `p` with `mode` (Malachite's `tan_with_period_prec_round`).
-/
def tanWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRangeL (AzBigExpFloat.tanWithPeriodLimPrecRound x.big u p mode)
      p mode (fun _ => tanZeroSign x.signBit (scaleTurns (ratOf x) 2 u.toNat))


/-! ### `atan2` -/

/-- `atan2(y, x)`, rounded to precision `p` with `mode` (Malachite's `atan2_prec_round`), with
Malachite's signed zeros: `atan2(±0, x) = ±0` for `x` positive or `+0`, `±π` for `x` negative or
`−0`; `atan2(y, +∞) = ±0` with the sign of `y`. The `y = −0` case is the reflection of `y = +0`;
`atan2(+0, −0)` is computed as `atan2(+0, −1) = π`. -/
def atan2PrecRound (y x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if y.negZero then
    reflectNeg (fun m => if x.negZero then
        fitRange (AzBigExpFloat.atan2PrecRound .zero AzBigExpFloat.negOne p m) p m true
      else fitRange (AzBigExpFloat.atan2PrecRound .zero x.big p m) p m true) mode
  else if y.isZero && x.negZero then
    fitRange (AzBigExpFloat.atan2PrecRound .zero AzBigExpFloat.negOne p mode) p mode true
  else fitRange (AzBigExpFloat.atan2PrecRound y.big x.big p mode) p mode y.signBit

/-- `atan2(y, x) / π`, with the signed zeros of `atan2PrecRound` (Malachite's
`atan2_pi_prec_round`). -/
def atan2PiPrecRound (y x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if y.negZero then
    reflectNeg (fun m => if x.negZero then
        fitRange (AzBigExpFloat.atan2PiPrecRound .zero AzBigExpFloat.negOne p m) p m true
      else fitRange (AzBigExpFloat.atan2PiPrecRound .zero x.big p m) p m true) mode
  else if y.isZero && x.negZero then
    fitRange (AzBigExpFloat.atan2PiPrecRound .zero AzBigExpFloat.negOne p mode) p mode true
  else fitRange (AzBigExpFloat.atan2PiPrecRound y.big x.big p mode) p mode y.signBit

/-- `atan2(y, x) · u/(2π)`, in `u`ths of a turn, with the signed zeros of `atan2PrecRound`
(Malachite's `atan2_with_period_prec_round`). -/
def atan2WithPeriodPrecRound (y x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  if y.negZero then
    reflectNeg (fun m => if x.negZero then
        fitRange (AzBigExpFloat.atan2WithPeriodPrecRound .zero AzBigExpFloat.negOne u p m) p m
          true
      else fitRange (AzBigExpFloat.atan2WithPeriodPrecRound .zero x.big u p m) p m true) mode
  else if y.isZero && x.negZero then
    fitRange (AzBigExpFloat.atan2WithPeriodPrecRound .zero AzBigExpFloat.negOne u p mode) p mode
      true
  else fitRange (AzBigExpFloat.atan2WithPeriodPrecRound y.big x.big u p mode) p mode y.signBit

/-! ### Sine and cosine together -/

/-- `(sin x, cos x)` (Malachite's `sin_cos_prec_round`). -/
def sinCosPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinCosPrecRound x.big p mode
  (fitRange r.1 p mode x.signBit, fitRange r.2 p mode true)

/-- `(sin πx, cos πx)` (Malachite's `sin_cos_pi_prec_round`). -/
def sinCosPiPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinCosPiPrecRound x.big p mode
  (fitRange r.1 p mode x.signBit, fitRange r.2 p mode true)

/-- `(sin(2πx/u), cos(2πx/u))` (Malachite's `sin_cos_with_period_prec_round`). -/
def sinCosWithPeriodPrecRound (x : AzFloat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinCosWithPeriodPrecRound x.big u p mode
  (fitRange r.1 p mode x.signBit, fitRange r.2 p mode true)

/-- `(sin q, cos q)` of a rational (Malachite's `sin_cos_rational_prec_round`). -/
def sinCosRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinCosRatPrecRound q p mode
  (fitRange r.1 p mode q.sign, fitRange r.2 p mode true)

/-- `(sin πq, cos πq)` of a rational (Malachite's `sin_cos_pi_rational_prec_round`). -/
def sinCosPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinCosPiRatPrecRound q p mode
  (fitRange r.1 p mode q.sign, fitRange r.2 p mode true)

/-- `(sin(2πq/u), cos(2πq/u))` of a rational (Malachite's
`sin_cos_with_period_rational_prec_round`). -/
def sinCosRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinCosRatWithPeriodPrecRound q u p mode
  (fitRange r.1 p mode q.sign, fitRange r.2 p mode true)

end Azurite.AzFloat
