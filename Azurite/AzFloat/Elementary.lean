/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Arith
public import Azurite.AzNat.Parity
public import Azurite.AzBigExpFloat.Cbrt
public import Azurite.AzBigExpFloat.CbrtRat
public import Azurite.AzBigExpFloat.Exp
public import Azurite.AzBigExpFloat.ExpM1
public import Azurite.AzBigExpFloat.ExpM1Rat
public import Azurite.AzBigExpFloat.ExpRat
public import Azurite.AzBigExpFloat.Ln
public import Azurite.AzBigExpFloat.LnP1
public import Azurite.AzBigExpFloat.LnRat
public import Azurite.AzBigExpFloat.Log10
public import Azurite.AzBigExpFloat.Log2
public import Azurite.AzBigExpFloat.Log2P1
public import Azurite.AzBigExpFloat.Log2Rat
public import Azurite.AzBigExpFloat.LogBase
public import Azurite.AzBigExpFloat.LogBaseFloat
public import Azurite.AzBigExpFloat.LogBaseFloatP1
public import Azurite.AzBigExpFloat.LogBaseP1
public import Azurite.AzBigExpFloat.LogBasePow2
public import Azurite.AzBigExpFloat.LogBasePow2P1
public import Azurite.AzBigExpFloat.LogBasePow2Rat
public import Azurite.AzBigExpFloat.LogBaseRat
public import Azurite.AzBigExpFloat.LogBaseRatBase
public import Azurite.AzBigExpFloat.LogBaseRatBaseP1
public import Azurite.AzBigExpFloat.LogBaseRatFloat
public import Azurite.AzBigExpFloat.LogBaseRatRat
public import Azurite.AzBigExpFloat.Pow
public import Azurite.AzBigExpFloat.Pow10
public import Azurite.AzBigExpFloat.Pow2
public import Azurite.AzBigExpFloat.Pow2M1
public import Azurite.AzBigExpFloat.Pow2M1Rat
public import Azurite.AzBigExpFloat.Pow2Rat
public import Azurite.AzBigExpFloat.PowBase
public import Azurite.AzBigExpFloat.PowBaseM1
public import Azurite.AzBigExpFloat.PowBaseM1Rat
public import Azurite.AzBigExpFloat.PowBaseRat
public import Azurite.AzBigExpFloat.PowInt
public import Azurite.AzBigExpFloat.PowRat
public import Azurite.AzBigExpFloat.Recip
public import Azurite.AzBigExpFloat.Rsqrt

@[expose] public section

/-!
# Exponentials, logarithms and powers on `AzFloat`

Each function is the `AzBigExpFloat` function followed by `fitRange`, with the sign of an exact
zero result taken from Malachite's documentation: functions with `f(±0) = ±0` (`eˣ − 1`,
`ln(1 + x)`, the other `log(1 + x)`, `2ˣ − 1`, `10ˣ − 1`, `uˣ − 1`, `∛x`) keep the sign of a zero
argument; the other exact zeros (`ln 1`, `e^(−∞)`, …) are `+0`; `1/x` and `x^y` follow the
IEEE-style rules for signed zeros and infinities.
-/

namespace Azurite.AzFloat

/-- `eˣ` (Malachite's `exp_prec_round`); `e^(±0) = 1`, `e^(−∞) = +0`. -/
def expPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.expPrecRound x.big p mode) p mode true

/-- `e^q` for a rational `q` (Malachite's `exp_rational_prec_round`). -/
def expRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.expRatPrecRound q p mode) p mode true

/-- `eˣ − 1` (Malachite's `exp_x_minus_1_prec_round`); `f(±0) = ±0`. -/
def expM1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.expM1PrecRound x.big p mode) p mode (!x.negZero)

/-- `e^q − 1` for a rational `q` (Malachite's `exp_x_minus_1_rational_prec_round`). -/
def expM1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.expM1RatPrecRound q p mode) p mode true

/-- `ln x` (Malachite's `ln_prec_round`); `ln(±0) = −∞`, `ln 1 = +0`. -/
def lnPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnPrecRound x.big p mode) p mode true

/-- `ln q` for a rational `q` (Malachite's `ln_rational_prec_round`). -/
def lnRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnRatPrecRound q p mode) p mode true

/-- `ln(1 + x)` (Malachite's `ln_1_plus_x_prec_round`); `f(±0) = ±0`. -/
def lnP1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnP1PrecRound x.big p mode) p mode (!x.negZero)

/-- `log₂ x` (Malachite's `log_base_2_prec_round`). -/
def log2PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log2PrecRound x.big p mode) p mode true

/-- `log₂ q` for a rational `q` (Malachite's `log_base_2_rational_prec_round`). -/
def log2RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log2RatPrecRound q p mode) p mode true

/-- `log₂(1 + x)` (Malachite's `log_base_2_1_plus_x_prec_round`); `f(±0) = ±0`. -/
def log2P1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log2P1PrecRound x.big p mode) p mode (!x.negZero)

/-- `log₁₀ x` (Malachite's `log_base_10_prec_round`). -/
def log10PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log10PrecRound x.big p mode) p mode true

/-- `log₁₀ q` for a rational `q` (Malachite's `log_base_10_rational_prec_round`). -/
def log10RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log10RatPrecRound q p mode) p mode true

/-- `log₁₀(1 + x)` (Malachite's `log_base_10_1_plus_x_prec_round`); `f(±0) = ±0`. -/
def log10P1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log10P1PrecRound x.big p mode) p mode (!x.negZero)

/-- `log_b x` for an integer base `b ≥ 2` (Malachite's `log_base_prec_round`). -/
def logBasePrecRound (x : AzFloat) (b : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBasePrecRound x.big b p mode) p mode true

/-- `log_b q` for a rational `q` (Malachite's `log_base_rational_prec_round`). -/
def logBaseRatPrecRound (q : AzRat) (b : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseRatPrecRound q b p mode) p mode true

/-- `log_b(1 + x)` (Malachite's `log_base_1_plus_x_prec_round`); `f(±0) = ±0`. -/
def logBaseP1PrecRound (x : AzFloat) (b : UInt64) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseP1PrecRound x.big b p mode) p mode (!x.negZero)

/-- The sign of an exact zero `log_b x` (`true` for `+0`): that of `ln x / ln b`, with `ln 1`
counted as `+0`, `ln 0 = −∞` and `ln ∞ = +∞` — positive exactly when `x ≥ 1` and `b > 1` agree
(Malachite's `log_base_float_base_prec_round`: `log_b 1` has the sign of `1/ln b`). -/
def logZeroSign (xGeOne bGtOne : Bool) : Bool := xGeOne == bGtOne

/-- `log_b x` for a float base `b` (Malachite's `log_base_float_base_prec_round`); at `b = 1`
the one-sided limits `±∞` (`NaN` at `x = 1`), and an exact zero signed by `logZeroSign`. -/
def logBaseFloatPrecRound (x b : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseFloatLimPrecRound x.big b.big p mode) p mode
    (logZeroSign (AzBigExpFloat.le AzBigExpFloat.one x.big)
      (AzBigExpFloat.lt AzBigExpFloat.one b.big))

/-- `log_b(1 + x)` for a float base (Malachite's `log_base_float_base_1_plus_x_prec_round`); at
`b = 1` the one-sided limits `±∞`; an exact zero has the sign of `x` times that of `1/ln b`
(`f(±0) = ±0` for `b > 1`). -/
def logBaseFloatP1PrecRound (x b : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseFloatP1LimPrecRound x.big b.big p mode)
      p mode (logZeroSign x.signBit (AzBigExpFloat.lt AzBigExpFloat.one b.big))

/-- `log_{2^k} x` (Malachite's `log_base_power_of_2_prec_round`). -/
def logBasePow2PrecRound (x : AzFloat) (k : AzInt) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBasePow2PrecRound x.big k p mode) p mode true

/-- `log_{2^k}(1 + x)` (Malachite's `log_base_power_of_2_1_plus_x_prec_round`); `f(±0)` is `±0`,
flipped for `k < 0`. -/
def logBasePow2P1PrecRound (x : AzFloat) (k : AzInt) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBasePow2P1PrecRound x.big k p mode) p mode ((!x.negZero) == k.sign)

/-- `log_{2^k} q` for a rational `q` (Malachite's `log_base_power_of_2_rational_prec_round`). -/
def logBasePow2RatPrecRound (q : AzRat) (k : AzInt) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBasePow2RatPrecRound q k p mode) p mode true

/-- `log_b x` for a rational base `b` (Malachite's `log_base_rational_base_prec_round`). -/
def logBaseRatBasePrecRound (x : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseRatBaseLimPrecRound x.big b p mode) p mode true

/-- `log_b(1 + x)` for a rational base (Malachite's `log_base_rational_base_1_plus_x_prec_round`);
`f(±0) = ±0`. -/
def logBaseRatBaseP1PrecRound (x : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseRatBaseP1LimPrecRound x.big b p mode) p mode (!x.negZero)

/-- `log_b q` for a rational `q` and a float base (Malachite's
`log_base_rational_float_base_prec_round`); at `b = 1` the one-sided limits `±∞`, and an exact
zero signed by `logZeroSign`. -/
def logBaseRatFloatPrecRound (q : AzRat) (b : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseRatFloatLimPrecRound q b.big p mode) p mode
    (logZeroSign (decide (1 ≤ q)) (AzBigExpFloat.lt AzBigExpFloat.one b.big))

/-- `log_b q` for rationals `q`, `b` (Malachite's `log_base_rational_rational_base_prec_round`). -/
def logBaseRatRatPrecRound (q b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.logBaseRatRatLimPrecRound q b p mode) p mode true

/-- `10ˣ` (Malachite's `power_of_10_of_float_prec_round`). -/
def pow10PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow10PrecRound x.big p mode) p mode true

/-- `10^q` for a rational `q` (Malachite's `power_of_10_rational_prec_round`). -/
def pow10RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow10RatPrecRound q p mode) p mode true

/-- `10ˣ − 1` (Malachite's `power_of_10_x_minus_1_prec_round`); `f(±0) = ±0`. -/
def pow10M1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow10M1PrecRound x.big p mode) p mode (!x.negZero)

/-- `10^q − 1` for a rational `q` (Malachite's `power_of_10_x_minus_1_rational_prec_round`). -/
def pow10M1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow10M1RatPrecRound q p mode) p mode true

/-- `2ˣ` (Malachite's `power_of_2_of_float_prec_round`). -/
def pow2PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow2PrecRound x.big p mode) p mode true

/-- `2^q` for a rational `q` (Malachite's `power_of_2_rational_prec_round`). -/
def pow2RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow2RatPrecRound q p mode) p mode true

/-- `2ˣ − 1` (Malachite's `power_of_2_x_minus_1_prec_round`); `f(±0) = ±0`. -/
def pow2M1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow2M1PrecRound x.big p mode) p mode (!x.negZero)

/-- `2^q − 1` for a rational `q` (Malachite's `power_of_2_x_minus_1_rational_prec_round`). -/
def pow2M1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pow2M1RatPrecRound q p mode) p mode true

/-- `uˣ` for an integer base `u` (Malachite's `unsigned_pow_prec_round`). -/
def powBasePrecRound (u : UInt64) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.powBaseLimPrecRound u x.big p mode) p mode true

/-- `u^q` for a rational `q` (Malachite's `unsigned_pow_rational_prec_round`). -/
def powBaseRatPrecRound (u : UInt64) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.powBaseRatLimPrecRound u q p mode) p mode true

/-- `uˣ − 1` for an integer base `u`; `f(±0) = ±0`. -/
def powBaseM1PrecRound (u : UInt64) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.powBaseM1LimPrecRound u x.big p mode) p mode (!x.negZero)

/-- `u^q − 1` for a rational `q`. -/
def powBaseM1RatPrecRound (u : UInt64) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.powBaseM1RatLimPrecRound u q p mode) p mode true

/-- `∛x` (Malachite's `cbrt_prec_round`); `∛(±0) = ±0`. -/
def cbrtPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cbrtPrecRound x.big p mode) p mode (!x.negZero)

/-- `∛q` for a rational `q` (Malachite's `cbrt_rational_prec_round`). -/
def cbrtRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cbrtRatPrecRound q p mode) p mode true

/-- `1/√x` (Malachite's `reciprocal_sqrt_prec_round`); `f(±0) = +∞`. -/
def rsqrtPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.rsqrtPrecRound x.big p mode) p mode true

/-- `1/x` (Malachite's `reciprocal_prec_round`); `1/(±0) = ±∞` and `1/(±∞) = ±0`. -/
def recipPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.isZero then (infinity x.signBit, .eq)
  else fitRange (AzBigExpFloat.recipPrecRound x.big p mode) p mode x.signBit

/-- `x^y` (Malachite's `pow_prec_round`). The signed zeros and infinities follow Malachite's
special cases: `(−0)^y = −0` and `(−∞)^(−y) = −0` for a positive odd integer `y`, and
`(−0)^y = −∞` for a negative odd integer `y`; `(−0)^y` is `(+0)^y` otherwise. -/
def powPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  let odd := AzBigExpFloat.isOddInteger y.big
  if x.negZero && odd then
    let r := fitRange (AzBigExpFloat.powLimPrecRound .zero y.big p mode) p mode true
    (-r.1, r.2.swap)
  else fitRange (AzBigExpFloat.powLimPrecRound x.big y.big p mode) p mode
    (!(x.signBit == false && odd))

/-- Whether a rational is an odd integer. -/
def ratIsOddInteger (q : AzRat) : Bool := q.den == 1 && q.num.isOdd

/-- `x^q` for a rational `q` (Malachite's `pow_rational_prec_round`), with the same signed-zero
rules as `powPrecRound`. -/
def powRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  let odd := ratIsOddInteger q
  if x.negZero && odd then
    let r := fitRange (AzBigExpFloat.powRatLimPrecRound .zero q p mode) p mode true
    (-r.1, r.2.swap)
  else fitRange (AzBigExpFloat.powRatLimPrecRound x.big q p mode) p mode
    (!(x.signBit == false && odd))

/-- `xⁿ` for an integer `n` (Malachite's `pow_integer_prec_round`), with the same signed-zero
rules as `powPrecRound`; `NaN⁰ = 1`. -/
def powIntPrecRound (x : AzFloat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  let odd := n.abs.isOdd
  if (x.isNaN && n == 0) = true then
    fitRange (AzBigExpFloat.powIntPrecRound x.big n p mode) p mode true
  else if x.negZero && odd then
    let r := fitRange (AzBigExpFloat.powIntLimPrecRound .zero n p mode) p mode true
    (-r.1, r.2.swap)
  else fitRange (AzBigExpFloat.powIntLimPrecRound x.big n p mode) p mode
    (!(x.signBit == false && odd))

/-- `xⁿ` for an integer `n` by the exact-power path of `AzBigExpFloat.powIntExactPrecRound`, with
the same signed-zero rules as `powPrecRound`. -/
def powIntExactPrecRound (x : AzFloat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  let odd := n.abs.isOdd
  if x.negZero && odd then
    let r := fitRange (AzBigExpFloat.powIntExactPrecRound .zero n p mode) p mode true
    (-r.1, r.2.swap)
  else fitRange (AzBigExpFloat.powIntExactPrecRound x.big n p mode) p mode
    (!(x.signBit == false && odd))

end Azurite.AzFloat
