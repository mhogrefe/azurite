/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzFloat

/-!
# Checks for Malachite's `BigExponentFloat` against `AzBigExpFloat`

Malachite's `BigExponentFloat` is a binary floating-point number with an unbounded (`Integer`)
exponent, no stored precision, and no negative zero, like FLINT's `arf_t`. Its `_debug` demos print
every value in Malachite's exact hexadecimal format without a precision (`0x1.8`), and their lines
otherwise have the shapes of the `Float` demos'. So the `Float` checks of `Azurite.Oracle.AzFloat`
are reused under the `BigExponentFloat` dialect (`bigExponentFloatDialect`), whose float type is
`AzBigExpFloat` and whose operations are `AzBigExpFloat`'s: values are read at their own precision,
their number of significant bits; results are compared by value; and, since `AzBigExpFloat`'s
exponent is unbounded too, nothing is fitted into a range. Under the local instance below, the
dialect's float type is `AzBigExpFloat`, so the checks here call `AzBigExpFloat` directly. The
checks here cover the shapes the
`BigExponentFloat` demos print differently: its `+`, `-`, `*`, `square`, `sum`, and `product` are
exact, and some of its lines name their operations differently.
-/

namespace Azurite.Oracle

open Azurite

local instance (priority := high) : FloatDialect := bigExponentFloatDialect

/-! ### Reading `BigExponentFloat` names

The `BigExponentFloat` demos name some operations differently from the `Float` demos: they always
prefix an associated function with the type (`BigExponentFloat::pi_prec(p)`, where the `Float` demo
prints `pi_prec(p)`), and an operation whose name contains the type says `big_exponent_float` where
the `Float` one says `float` (`agm_big_exponent_float_rational`,
`log_base_big_exponent_float_base`).
`withBigExponentFloatNames` runs a `Float` check on a line as printed and, while the check cannot
read it, on the line with the prefix removed, with the type's name shortened, and with both. A
disagreement is never retried, and a line no reading accepts is reported as the first reading's
failure; the printed values (hexadecimal, decimal, or rational) never contain these names. -/

def withoutTypePrefix (line : String) : String :=
  if line.startsWith "BigExponentFloat::" then dropChars line "BigExponentFloat::".length else line

def withFloatNames (line : String) : String := line.replace "_big_exponent_float" "_float"

def withBigExponentFloatNames (check : String → Verdict) (line : String) : Verdict :=
  let readings := [withoutTypePrefix line, withFloatNames line,
    withFloatNames (withoutTypePrefix line)].filter (· != line)
  match check line with
  | .error (.unreadable msg) =>
    match readings.find? (fun l => !(check l matches .error (.unreadable _))) with
    | some l => check l
    | none => .error (.unreadable msg)
  | v => v

/-! ### Arithmetic -/

/-- `x + y = z` (exact), `(x).add_prec(y, p) = (z, o)`, or
`(x).add_prec_round(y, p, rm) = (z, o)`. -/
def checkBigExponentFloatAdd : String → Verdict := withBigExponentFloatNames checkFloatAdd

def checkBigExponentFloatSub : String → Verdict := withBigExponentFloatNames checkFloatSub

def checkBigExponentFloatMul : String → Verdict := withBigExponentFloatNames checkFloatMul

/-- `(x).div_prec(y, p) = (z, o)` or `(x).div_prec_round(y, p, rm) = (z, o)`. -/
def checkBigExponentFloatDiv : String → Verdict :=
  checkFloatBinary "/" "div" AzBigExpFloat.divPrecRound

/-- `(x).square() = z`, exact, or `(x).square_prec[_round](…)`. -/
def checkBigExponentFloatSquare (line : String) : Verdict := do
  match methodCall line "square" with
  | some (x, [], z) =>
    let x ← expect "x" (parseFloat x)
    let z ← expect "z" (parseFloat z)
    let p := 2 * x.precision?.getD 1
    expectFloat "square" (AzBigExpFloat.sqrPrecRound x p .Nearest).1 z
  | _ => checkFloatSquare line

def checkBigExponentFloatSqrt : String → Verdict := withBigExponentFloatNames checkFloatSqrt

def checkBigExponentFloatReciprocalSqrt : String → Verdict :=
  withBigExponentFloatNames checkFloatReciprocalSqrt

/-- `(x).reciprocal_prec[_round](…)`. -/
def checkBigExponentFloatReciprocal : String → Verdict :=
  checkFloatUnary "reciprocal" reciprocalLine AzBigExpFloat.recipPrecRound

/-- `-x = z`. -/
def checkBigExponentFloatNeg : String → Verdict := withBigExponentFloatNames checkFloatNeg

/-- `(x).abs() = z`. -/
def checkBigExponentFloatAbs (line : String) : Verdict := do
  let (x, args, z) ← expect "an `(x).abs() = z` line" (methodCall line "abs")
  if !args.isEmpty then fail "abs takes no arguments"
  let x ← expect "x" (parseFloat x)
  let z ← expect "z" (parseFloat z)
  expectFloat "abs" (AzBigExpFloat.abs x) z

def checkBigExponentFloatShl : String → Verdict := withBigExponentFloatNames checkFloatShl

def checkBigExponentFloatShr : String → Verdict := withBigExponentFloatNames checkFloatShr

/-- The precision of an exact sum of the finite elements of `xs`: enough bits to span all their
significant bits, plus one for each element to absorb carries. -/
def exactSumPrecision (xs : List AzBigExpFloat) : Nat :=
  let bounds := xs.filterMap fun
    | .finite _ e p _ _ => some (e, e - (AzNat.ofNat p).toAzInt)
    | _ => none
  match bounds with
  | [] => 1
  | (hi, lo) :: rest =>
    let (hi, lo) := rest.foldl (fun (h, l) (h', l') => (max h h', min l l')) (hi, lo)
    (hi - lo).natAbs.toNat + xs.length + 1

/-- The precision of an exact product of the elements of `xs`: the sum of their precisions. -/
def exactProductPrecision (xs : List AzBigExpFloat) : Nat :=
  max 1 (xs.foldl (fun p x => p + x.precision?.getD 0) 0)

/-- A fold over a list in one of its three shapes: `name([x, …]) = z`, exact;
`name_prec([x, …], p) = (z, o)`; or `name_prec_round([x, …], p, rm) = (z, o)`. -/
def checkBigExponentFloatListFold (name : String) (exact : List AzBigExpFloat → Nat)
    (f : List AzBigExpFloat → Nat → RoundingMode → AzBigExpFloat × Ordering) (line : String) :
    Verdict := do
  match functionCall line s!"{name}_prec_round", functionCall line s!"{name}_prec" with
  | some ([xs, p, rm], res), _ =>
    let xs ← expect "list" (parseFloatList xs)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f xs p) rm
    expectFloatPair s!"{name}_prec_round" computed printed
  | _, some ([xs, p], res) =>
    let xs ← expect "list" (parseFloatList xs)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult name (f xs p) (.mode .Nearest)
    expectFloatPair s!"{name}_prec" computed printed
  | _, _ =>
    let (args, res) ← expect s!"a `{name}([x, …]) = z` line" (functionCall line name)
    let xs ← match args with
      | [xs] => expect "list" (parseFloatList xs)
      | _ => fail s!"{name} takes one list"
    let z ← expect "z" (parseFloat res)
    expectFloat name (f xs (exact xs) .Nearest).1 z

def checkBigExponentFloatSum : String → Verdict :=
  checkBigExponentFloatListFold "sum" exactSumPrecision AzBigExpFloat.sumPrecRound

def checkBigExponentFloatProduct : String → Verdict :=
  checkBigExponentFloatListFold "product" exactProductPrecision AzBigExpFloat.productPrecRound

/-! ### Logarithms with a `BigExponentFloat` base -/

def checkBigExponentFloatLogBaseFloatBase : String → Verdict :=
  withBigExponentFloatNames fun line => checkFloatUnaryArgsWith "log_base_float_base" 1
    parseFloatArg AzBigExpFloat.logBaseFloatPrecRound line ["log_base"]

def checkBigExponentFloatLogBaseFloatBase1PlusX : String → Verdict :=
  withBigExponentFloatNames fun line => checkFloatUnaryArgsWith "log_base_float_base_1_plus_x" 1
    parseFloatArg AzBigExpFloat.logBaseFloatP1PrecRound line ["log_base_1_plus_x"]

def checkBigExponentFloatLogBaseRationalFloatBase : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "log_base_rational_float_base" 1
    parseFloatArg AzBigExpFloat.logBaseRatFloatPrecRound

/-! ### Checks reused unchanged

These `Float` checks read the `BigExponentFloat` demos' lines as they are, under the
`BigExponentFloat` dialect. -/

def checkBigExponentFloatAddRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAddRational

def checkBigExponentFloatSubRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSubRational

def checkBigExponentFloatMulRational : String → Verdict :=
  withBigExponentFloatNames checkFloatMulRational

/-- `x / q`, `q / x`, and their `_prec` and `_prec_round` forms. -/
def checkBigExponentFloatDivRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatRationalBinary "/" "div_rational"
    AzBigExpFloat.divRatPrecRound AzBigExpFloat.ratDivPrecRound
    (some "rational_div_float")

def checkBigExponentFloatSqrtRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSqrtRational

def checkBigExponentFloatReciprocalSqrtRational : String → Verdict :=
  withBigExponentFloatNames checkFloatReciprocalSqrtRational

def checkBigExponentFloatAgm : String → Verdict := withBigExponentFloatNames checkFloatAgm

def checkBigExponentFloatAgmRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAgmRational

def checkBigExponentFloatAgmFloatRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAgmFloatRational

def checkBigExponentFloatBeta : String → Verdict := withBigExponentFloatNames checkFloatBeta

def checkBigExponentFloatBetaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatBetaRational

def checkBigExponentFloatBetaFloatRational : String → Verdict :=
  withBigExponentFloatNames checkFloatBetaFloatRational

def checkBigExponentFloatLnBeta : String → Verdict :=
  withBigExponentFloatNames checkFloatLnBeta

def checkBigExponentFloatLnBetaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnBetaRational

def checkBigExponentFloatPochhammer : String → Verdict :=
  withBigExponentFloatNames checkFloatPochhammer

def checkBigExponentFloatPochhammerRational : String → Verdict :=
  withBigExponentFloatNames checkFloatPochhammerRational

def checkBigExponentFloatFallingFactorial : String → Verdict :=
  withBigExponentFloatNames checkFloatFallingFactorial

def checkBigExponentFloatFallingFactorialRational : String → Verdict :=
  withBigExponentFloatNames checkFloatFallingFactorialRational

def checkBigExponentFloatGeneralizedPochhammer : String → Verdict :=
  withBigExponentFloatNames checkFloatGeneralizedPochhammer

def checkBigExponentFloatGeneralizedPochhammerRational : String → Verdict :=
  withBigExponentFloatNames checkFloatGeneralizedPochhammerRational

def checkBigExponentFloatPolygamma : String → Verdict :=
  withBigExponentFloatNames checkFloatPolygamma

def checkBigExponentFloatPolygammaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatPolygammaRational

def checkBigExponentFloatTrigamma : String → Verdict :=
  withBigExponentFloatNames checkFloatTrigamma

def checkBigExponentFloatTrigammaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatTrigammaRational

def checkBigExponentFloatBarnesG : String → Verdict :=
  withBigExponentFloatNames checkFloatBarnesG

def checkBigExponentFloatBarnesGRational : String → Verdict :=
  withBigExponentFloatNames checkFloatBarnesGRational

def checkBigExponentFloatFactorial : String → Verdict :=
  withBigExponentFloatNames checkFloatFactorial

def checkBigExponentFloatLnBetaFloatRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnBetaFloatRational

def checkBigExponentFloatLnAbsBeta : String → Verdict :=
  withBigExponentFloatNames checkFloatLnAbsBeta

def checkBigExponentFloatLnAbsBetaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnAbsBetaRational

def checkBigExponentFloatLnAbsBetaFloatRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnAbsBetaFloatRational

def checkBigExponentFloatHypot : String → Verdict := withBigExponentFloatNames checkFloatHypot

def checkBigExponentFloatHypotFloatRational : String → Verdict :=
  withBigExponentFloatNames checkFloatHypotFloatRational

def checkBigExponentFloatHypotRational : String → Verdict :=
  withBigExponentFloatNames checkFloatHypotRational

def checkBigExponentFloatCompound : String → Verdict := withBigExponentFloatNames checkFloatCompound

def checkBigExponentFloatCompoundRational : String → Verdict :=
  withBigExponentFloatNames checkFloatCompoundRational

def checkBigExponentFloatSqrtAll : String → Verdict := withBigExponentFloatNames checkFloatSqrtAll

def checkBigExponentFloatReciprocalSqrtAll : String → Verdict :=
  withBigExponentFloatNames checkFloatReciprocalSqrtAll

def checkBigExponentFloatSqrtUnsigned : String → Verdict :=
  withBigExponentFloatNames checkFloatSqrtUnsigned

def checkBigExponentFloatLn : String → Verdict := withBigExponentFloatNames checkFloatLn

def checkBigExponentFloatLnRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnRational

def checkBigExponentFloatLn1PlusX : String → Verdict := withBigExponentFloatNames checkFloatLn1PlusX

def checkBigExponentFloatLogBase2 : String → Verdict := withBigExponentFloatNames checkFloatLogBase2

def checkBigExponentFloatLogBase2Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBase2Rational

def checkBigExponentFloatLogBase21PlusX : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBase21PlusX

def checkBigExponentFloatLogBase10 : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBase10

def checkBigExponentFloatLogBase10Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBase10Rational

def checkBigExponentFloatLogBase101PlusX : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBase101PlusX

def checkBigExponentFloatLogBasePowerOf2 : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBasePowerOf2

def checkBigExponentFloatLogBasePowerOf2Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBasePowerOf2Rational

def checkBigExponentFloatLogBasePowerOf21PlusX : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBasePowerOf21PlusX

def checkBigExponentFloatLogBase : String → Verdict := withBigExponentFloatNames checkFloatLogBase

def checkBigExponentFloatLogBaseRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBaseRational

def checkBigExponentFloatLogBase1PlusX : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBase1PlusX




def checkBigExponentFloatLogBaseRationalBase : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBaseRationalBase

def checkBigExponentFloatLogBaseRationalBase1PlusX : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBaseRationalBase1PlusX

def checkBigExponentFloatLogBaseRationalRationalBase : String → Verdict :=
  withBigExponentFloatNames checkFloatLogBaseRationalRationalBase

/-! ### Exponentials and powers
`Float`'s checks replace an input whose result is beyond `Float`'s exponent range by one that
rounds the same way there; a `BigExponentFloat`'s exponent is unbounded, so these call Azurite at
the input itself. -/

def checkBigExponentFloatExp : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "exp" AzBigExpFloat.expPrecRound

def checkBigExponentFloatExpRational : String → Verdict :=
  withBigExponentFloatNames checkFloatExpRational

def checkBigExponentFloatExpXMinus1 : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "exp_x_minus_1" AzBigExpFloat.expM1PrecRound

def checkBigExponentFloatExpXMinus1Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatExpXMinus1Rational

def checkBigExponentFloatLambertW0 : String → Verdict :=
  withBigExponentFloatNames checkFloatLambertW0

def checkBigExponentFloatLambertWMinus1 : String → Verdict :=
  withBigExponentFloatNames checkFloatLambertWMinus1

def checkBigExponentFloatLambertW0Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatLambertW0Rational

def checkBigExponentFloatLambertWMinus1Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatLambertWMinus1Rational

def checkBigExponentFloatTreeT0 : String → Verdict :=
  withBigExponentFloatNames checkFloatTreeT0

def checkBigExponentFloatTreeTMinus1 : String → Verdict :=
  withBigExponentFloatNames checkFloatTreeTMinus1

def checkBigExponentFloatTreeT0Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatTreeT0Rational

def checkBigExponentFloatTreeTMinus1Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatTreeTMinus1Rational

def checkBigExponentFloatGudermannian : String → Verdict :=
  withBigExponentFloatNames checkFloatGudermannian

def checkBigExponentFloatGudermannianRational : String → Verdict :=
  withBigExponentFloatNames checkFloatGudermannianRational

def checkBigExponentFloatInverseGudermannian : String → Verdict :=
  withBigExponentFloatNames checkFloatInverseGudermannian

def checkBigExponentFloatInverseGudermannianRational : String → Verdict :=
  withBigExponentFloatNames checkFloatInverseGudermannianRational

def checkBigExponentFloatGamma : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "gamma" AzBigExpFloat.gammaPrecRound

def checkBigExponentFloatGammaRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "gamma_rational" AzBigExpFloat.gammaRatPrecRound

def checkBigExponentFloatDigamma : String → Verdict :=
  withBigExponentFloatNames checkFloatDigamma

def checkBigExponentFloatDigammaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatDigammaRational

def checkBigExponentFloatDigammaZero : String → Verdict :=
  withBigExponentFloatNames checkFloatDigammaZero

def checkBigExponentFloatGammaExtremum : String → Verdict :=
  withBigExponentFloatNames checkFloatGammaExtremum

def checkBigExponentFloatReciprocalGamma : String → Verdict :=
  withBigExponentFloatNames checkFloatReciprocalGamma

def checkBigExponentFloatReciprocalGammaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatReciprocalGammaRational

def checkBigExponentFloatLnGamma : String → Verdict :=
  withBigExponentFloatNames checkFloatLnGamma

def checkBigExponentFloatLnGammaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnGammaRational

def checkBigExponentFloatLnAbsGamma : String → Verdict :=
  withBigExponentFloatNames checkFloatLnAbsGamma

def checkBigExponentFloatLnAbsGammaRational : String → Verdict :=
  withBigExponentFloatNames checkFloatLnAbsGammaRational

/-- `Float`'s `wright_omega` checks replace a very negative input (`x ≤ -2^31`) by `-2^31`, where
`ω(x)` underflows `Float`'s range the same way; a `BigExponentFloat` has no underflow, so these
call Azurite at the input itself, as the exponential checks do. -/
def checkBigExponentFloatWrightOmega : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "wright_omega" AzBigExpFloat.wrightOmegaPrecRound

def checkBigExponentFloatWrightOmegaRational : String → Verdict :=
  withBigExponentFloatNames <|
    checkFloatOfRational "wright_omega_rational" AzBigExpFloat.wrightOmegaRatPrecRound

def checkBigExponentFloatPowerOf2OfFloat : String → Verdict :=
  withBigExponentFloatNames fun line =>
    checkFloatUnaryArgsWith "power_of_2_of_float" 0 (fun _ => some ())
      (fun x _ => AzBigExpFloat.pow2PrecRound x) (assocAsMethod line)
      ["power_of_2", "power_of_2_assign"]

def checkBigExponentFloatPowerOf2Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatPowerOf2Rational

def checkBigExponentFloatPowerOf2XMinus1 : String → Verdict :=
  withBigExponentFloatNames <|
    checkFloatUnaryWith "power_of_2_x_minus_1" AzBigExpFloat.pow2M1PrecRound

def checkBigExponentFloatPowerOf2XMinus1Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatPowerOf2XMinus1Rational

def checkBigExponentFloatUnsignedPow : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnsignedPowWith "unsigned_pow"
    parseFloat AzBigExpFloat.powBasePrecRound

def checkBigExponentFloatUnsignedPowRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnsignedPowWith "unsigned_pow_rational" parseAzRat
    AzBigExpFloat.powBaseRatPrecRound

def checkBigExponentFloatUnsignedPowUnsigned : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnsignedPowWith "unsigned_pow_unsigned" parseAzRat
    AzBigExpFloat.powBaseRatPrecRound

/-- `BigExponentFloat::unsigned_pow_x_minus_1_prec[_round](u, x, p[, rm])`, against
`AzBigExpFloat.powBaseM1PrecRound`. -/
def checkBigExponentFloatUnsignedPowXMinus1 : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnsignedPowWith "unsigned_pow_x_minus_1" parseFloat
    AzBigExpFloat.powBaseM1PrecRound

/-- `BigExponentFloat::unsigned_pow_x_minus_1_rational_prec[_round](u, q, p[, rm])`, against
`AzBigExpFloat.powBaseM1RatPrecRound`. -/
def checkBigExponentFloatUnsignedPowXMinus1Rational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnsignedPowWith "unsigned_pow_x_minus_1_rational"
    parseAzRat AzBigExpFloat.powBaseM1RatPrecRound

def checkBigExponentFloatPowerOf10OfFloat : String → Verdict :=
  withBigExponentFloatNames fun line =>
    checkFloatUnaryArgsWith "power_of_10_of_float" 0 (fun _ => some ())
      (fun x _ => AzBigExpFloat.pow10PrecRound x) (assocAsMethod line)
      ["power_of_10", "power_of_10_assign"]

def checkBigExponentFloatPowerOf10Rational : String → Verdict :=
  withBigExponentFloatNames <|
    checkFloatOfRational "power_of_10_rational" AzBigExpFloat.pow10RatPrecRound

def checkBigExponentFloatPowerOf10XMinus1 : String → Verdict :=
  withBigExponentFloatNames <|
    checkFloatUnaryWith "power_of_10_x_minus_1" AzBigExpFloat.pow10M1PrecRound

def checkBigExponentFloatPowerOf10XMinus1Rational : String → Verdict :=
  withBigExponentFloatNames <|
    checkFloatOfRational "power_of_10_x_minus_1_rational" AzBigExpFloat.pow10M1RatPrecRound

def checkBigExponentFloatPowInteger : String → Verdict :=
  withBigExponentFloatNames fun line =>
    checkFloatUnaryArgsWith "pow_integer" 1 (fun | [k] => parseAzInt k | _ => none)
      AzBigExpFloat.powIntPrecRound line ["pow"]

def checkBigExponentFloatPowS : String → Verdict :=
  withBigExponentFloatNames fun line =>
    checkFloatUnaryArgsWith "pow_s" 1 (fun | [k] => parseAzInt k | _ => none)
      AzBigExpFloat.powIntPrecRound line ["pow"]

def checkBigExponentFloatPowU : String → Verdict :=
  withBigExponentFloatNames fun line =>
    checkFloatUnaryArgsWith "pow_u" 1 (fun | [k] => parseAzInt k | _ => none)
      AzBigExpFloat.powIntPrecRound line ["pow"]

def checkBigExponentFloatCbrt : String → Verdict := withBigExponentFloatNames checkFloatCbrt

def checkBigExponentFloatCbrtRational : String → Verdict :=
  withBigExponentFloatNames checkFloatCbrtRational

/-- `(x).pow(n) = z` for an unsigned `n`: exact. -/
def checkBigExponentFloatPowUnsignedExact (line : String) : Verdict := do
  let (x, args, z) ← expect "an `(x).pow(n) = z` line" (methodCall line "pow")
  let n ← match args with
    | [n] => expect "n" (parseAzNat n)
    | _ => fail "pow takes one argument"
  let x ← expect "x" (parseFloat x)
  let z ← expect "z" (parseFloat z)
  let n := n.toAzInt
  let p := max 1 (x.precision?.getD 1 * n.natAbs.toNat)
  expectFloat "pow" (AzBigExpFloat.powIntPrecRound x n p .Nearest).1 z

def checkBigExponentFloatPow : String → Verdict :=
  withBigExponentFloatNames fun line =>
    match methodCall line "pow" with
    | some (_, [n], _) =>
      if (parseAzNat n).isSome then checkBigExponentFloatPowUnsignedExact line
      else checkFloatAgmWith "pow" parseFloat combined
        AzBigExpFloat.powPrecRound
        (plain := "pow") line
    | _ => checkFloatAgmWith "pow" parseFloat combined
        AzBigExpFloat.powPrecRound
        (plain := "pow") line

def checkBigExponentFloatPowRational : String → Verdict :=
  withBigExponentFloatNames fun line =>
    checkFloatUnaryArgsWith "pow_rational" 1 (fun | [q] => parseAzRat (stripRef q) | _ => none)
      AzBigExpFloat.powRatPrecRound line ["pow"]

def checkBigExponentFloatRationalPow : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "rational_pow" 1
    (fun | [y] => parseFloat (stripRef y) | _ => none) AzBigExpFloat.ratPowPrecRound

def checkBigExponentFloatRationalPowRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "rational_pow_rational" 1
    (fun | [r] => parseAzRat (stripRef r) | _ => none) AzBigExpFloat.ratPowRatPrecRound

def checkBigExponentFloatCos : String → Verdict := withBigExponentFloatNames checkFloatCos

def checkBigExponentFloatCosRational : String → Verdict :=
  withBigExponentFloatNames checkFloatCosRational

def checkBigExponentFloatCosWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatCosWithPeriod

def checkBigExponentFloatCosWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatCosWithPeriodRational

def checkBigExponentFloatCosPi : String → Verdict := withBigExponentFloatNames checkFloatCosPi

def checkBigExponentFloatCosPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatCosPiRational

def checkBigExponentFloatSin : String → Verdict := withBigExponentFloatNames checkFloatSin

def checkBigExponentFloatSinRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinRational

def checkBigExponentFloatSinWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatSinWithPeriod

def checkBigExponentFloatSinWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinWithPeriodRational

def checkBigExponentFloatSinPi : String → Verdict := withBigExponentFloatNames checkFloatSinPi

def checkBigExponentFloatSinPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinPiRational

def checkBigExponentFloatSinCos : String → Verdict := withBigExponentFloatNames checkFloatSinCos

def checkBigExponentFloatSinCosRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinCosRational

def checkBigExponentFloatSinCosWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatSinCosWithPeriod

def checkBigExponentFloatSinCosWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinCosWithPeriodRational

def checkBigExponentFloatSinCosPi : String → Verdict := withBigExponentFloatNames checkFloatSinCosPi

def checkBigExponentFloatSinCosPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinCosPiRational

def checkBigExponentFloatTan : String → Verdict := withBigExponentFloatNames checkFloatTan

def checkBigExponentFloatTanRational : String → Verdict :=
  withBigExponentFloatNames checkFloatTanRational

def checkBigExponentFloatTanWithPeriod : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryArgsWith "tan_with_period" 1 parseLogBase
    AzBigExpFloat.tanWithPeriodPrecRound

def checkBigExponentFloatTanWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "tan_with_period_rational" 1
    parseLogBase AzBigExpFloat.tanRatWithPeriodPrecRound

def checkBigExponentFloatTanPi : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "tan_pi" AzBigExpFloat.tanPiPrecRound

def checkBigExponentFloatTanPiRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "tan_pi_rational"
    AzBigExpFloat.tanPiRatPrecRound

def checkBigExponentFloatSec : String → Verdict := withBigExponentFloatNames checkFloatSec

def checkBigExponentFloatSecRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSecRational

def checkBigExponentFloatSecWithPeriod : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryArgsWith "sec_with_period" 1 parseLogBase
    AzBigExpFloat.secWithPeriodPrecRound

def checkBigExponentFloatSecWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "sec_with_period_rational" 1
    parseLogBase AzBigExpFloat.secRatWithPeriodPrecRound

def checkBigExponentFloatSecPi : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "sec_pi" AzBigExpFloat.secPiPrecRound

def checkBigExponentFloatSecPiRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "sec_pi_rational"
    AzBigExpFloat.secPiRatPrecRound

def checkBigExponentFloatCsc : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "csc" AzBigExpFloat.cscPrecRound

def checkBigExponentFloatCscRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "csc_rational" AzBigExpFloat.cscRatPrecRound

def checkBigExponentFloatCscWithPeriod : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryArgsWith "csc_with_period" 1 parseLogBase
    AzBigExpFloat.cscWithPeriodPrecRound

def checkBigExponentFloatCscWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "csc_with_period_rational" 1
    parseLogBase AzBigExpFloat.cscRatWithPeriodPrecRound

def checkBigExponentFloatCscPi : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "csc_pi" AzBigExpFloat.cscPiPrecRound

def checkBigExponentFloatCscPiRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "csc_pi_rational"
    AzBigExpFloat.cscPiRatPrecRound

def checkBigExponentFloatCot : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "cot" AzBigExpFloat.cotPrecRound

def checkBigExponentFloatCotRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "cot_rational" AzBigExpFloat.cotRatPrecRound

def checkBigExponentFloatCotWithPeriod : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryArgsWith "cot_with_period" 1 parseLogBase
    AzBigExpFloat.cotWithPeriodPrecRound

def checkBigExponentFloatCotWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRationalArgsWith "cot_with_period_rational" 1
    parseLogBase AzBigExpFloat.cotRatWithPeriodPrecRound

def checkBigExponentFloatCotPi : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "cot_pi" AzBigExpFloat.cotPiPrecRound

def checkBigExponentFloatCotPiRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "cot_pi_rational"
    AzBigExpFloat.cotPiRatPrecRound

def checkBigExponentFloatAtan : String → Verdict := withBigExponentFloatNames checkFloatAtan

def checkBigExponentFloatAtanRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtanRational

def checkBigExponentFloatAtanWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAtanWithPeriod

def checkBigExponentFloatAtanWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtanWithPeriodRational

def checkBigExponentFloatAtanPi : String → Verdict := withBigExponentFloatNames checkFloatAtanPi

def checkBigExponentFloatAtanPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtanPiRational

def checkBigExponentFloatAtan2 : String → Verdict := withBigExponentFloatNames checkFloatAtan2

def checkBigExponentFloatAtan2Rational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtan2Rational

def checkBigExponentFloatAtan2WithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAtan2WithPeriod

def checkBigExponentFloatAtan2WithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtan2WithPeriodRational

def checkBigExponentFloatAtan2Pi : String → Verdict := withBigExponentFloatNames checkFloatAtan2Pi

def checkBigExponentFloatAtan2PiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtan2PiRational

def checkBigExponentFloatAsin : String → Verdict :=
  withBigExponentFloatNames checkFloatAsin

def checkBigExponentFloatAsinRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinRational

def checkBigExponentFloatAsinWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinWithPeriod

def checkBigExponentFloatAsinWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinWithPeriodRational

def checkBigExponentFloatAsinPi : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinPi

def checkBigExponentFloatAsinPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinPiRational

def checkBigExponentFloatAcos : String → Verdict :=
  withBigExponentFloatNames checkFloatAcos

def checkBigExponentFloatAcosRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcosRational

def checkBigExponentFloatAcosWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAcosWithPeriod

def checkBigExponentFloatAcosWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcosWithPeriodRational

def checkBigExponentFloatAcosPi : String → Verdict :=
  withBigExponentFloatNames checkFloatAcosPi

def checkBigExponentFloatAcosPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcosPiRational

def checkBigExponentFloatAsec : String → Verdict :=
  withBigExponentFloatNames checkFloatAsec

def checkBigExponentFloatAsecRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsecRational

def checkBigExponentFloatAsecWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAsecWithPeriod

def checkBigExponentFloatAsecWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsecWithPeriodRational

def checkBigExponentFloatAsecPi : String → Verdict :=
  withBigExponentFloatNames checkFloatAsecPi

def checkBigExponentFloatAsecPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsecPiRational

def checkBigExponentFloatAcsc : String → Verdict :=
  withBigExponentFloatNames checkFloatAcsc

def checkBigExponentFloatAcscRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcscRational

def checkBigExponentFloatAcscWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAcscWithPeriod

def checkBigExponentFloatAcscWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcscWithPeriodRational

def checkBigExponentFloatAcscPi : String → Verdict :=
  withBigExponentFloatNames checkFloatAcscPi

def checkBigExponentFloatAcscPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcscPiRational

def checkBigExponentFloatAcot : String → Verdict :=
  withBigExponentFloatNames checkFloatAcot

def checkBigExponentFloatAcotRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcotRational

def checkBigExponentFloatAcotWithPeriod : String → Verdict :=
  withBigExponentFloatNames checkFloatAcotWithPeriod

def checkBigExponentFloatAcotWithPeriodRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcotWithPeriodRational

def checkBigExponentFloatAcotPi : String → Verdict :=
  withBigExponentFloatNames checkFloatAcotPi

def checkBigExponentFloatAcotPiRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcotPiRational

def checkBigExponentFloatSinh : String → Verdict :=
  withBigExponentFloatNames checkFloatSinh

def checkBigExponentFloatSinhRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinhRational

def checkBigExponentFloatCosh : String → Verdict :=
  withBigExponentFloatNames checkFloatCosh

def checkBigExponentFloatCoshRational : String → Verdict :=
  withBigExponentFloatNames checkFloatCoshRational

def checkBigExponentFloatSinhCosh : String → Verdict :=
  withBigExponentFloatNames checkFloatSinhCosh

def checkBigExponentFloatSinhCoshRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSinhCoshRational

def checkBigExponentFloatTanh : String → Verdict :=
  withBigExponentFloatNames checkFloatTanh

def checkBigExponentFloatTanhRational : String → Verdict :=
  withBigExponentFloatNames checkFloatTanhRational

def checkBigExponentFloatSech : String → Verdict :=
  withBigExponentFloatNames checkFloatSech

def checkBigExponentFloatSechRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSechRational

def checkBigExponentFloatCsch : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "csch" AzBigExpFloat.cschPrecRound

def checkBigExponentFloatCschRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "csch_rational" AzBigExpFloat.cschRatPrecRound

def checkBigExponentFloatCoth : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "coth" AzBigExpFloat.cothPrecRound

def checkBigExponentFloatCothRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "coth_rational" AzBigExpFloat.cothRatPrecRound

def checkBigExponentFloatAsinh : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinh

def checkBigExponentFloatAsinhRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsinhRational

def checkBigExponentFloatAcosh : String → Verdict :=
  withBigExponentFloatNames checkFloatAcosh

def checkBigExponentFloatAcoshRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcoshRational

def checkBigExponentFloatAtanh : String → Verdict :=
  withBigExponentFloatNames checkFloatAtanh

def checkBigExponentFloatAtanhRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAtanhRational

def checkBigExponentFloatAsech : String → Verdict :=
  withBigExponentFloatNames checkFloatAsech

def checkBigExponentFloatAsechRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAsechRational

def checkBigExponentFloatAcsch : String → Verdict :=
  withBigExponentFloatNames <| checkFloatUnaryWith "acsch" AzBigExpFloat.acschPrecRound

def checkBigExponentFloatAcschRational : String → Verdict :=
  withBigExponentFloatNames <| checkFloatOfRational "acsch_rational" AzBigExpFloat.acschRatPrecRound

def checkBigExponentFloatAcoth : String → Verdict :=
  withBigExponentFloatNames checkFloatAcoth

def checkBigExponentFloatAcothRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAcothRational

/-- `y·z`, formed exactly. -/
def exactProduct (y z : AzBigExpFloat) : AzBigExpFloat :=
  (AzBigExpFloat.mulPrecRound y z (exactProductPrecision [y, z]) .Nearest).1

/-- The plain `add_mul` and `sub_mul` are exact: a precision that holds `x ± y·z` exactly. -/
def exactFusedPrecision (x y z : AzBigExpFloat) : Nat := exactSumPrecision [x, exactProduct y z]

/-- The plain `mul_add_mul` and `mul_sub_mul` are exact: a precision that holds `x·y ± z·w`
exactly. -/
def exactFusedPrecision₄ (x y z w : AzBigExpFloat) : Nat :=
  exactSumPrecision [exactProduct x y, exactProduct z w]

def checkBigExponentFloatAddMul : String → Verdict :=
  withBigExponentFloatNames <| checkFloatFusedWith "add_mul" "add_mul"
    parseFloat exactFusedPrecision AzBigExpFloat.addMulPrecRound

def checkBigExponentFloatSubMul : String → Verdict :=
  withBigExponentFloatNames <| checkFloatFusedWith "sub_mul" "sub_mul"
    parseFloat exactFusedPrecision AzBigExpFloat.subMulPrecRound

def checkBigExponentFloatAddMulRational : String → Verdict :=
  withBigExponentFloatNames checkFloatAddMulRational

def checkBigExponentFloatSubMulRational : String → Verdict :=
  withBigExponentFloatNames checkFloatSubMulRational

def checkBigExponentFloatMulAddMul : String → Verdict :=
  withBigExponentFloatNames <| checkFloatFused4With "mul_add_mul" "mul_add_mul"
    parseFloat exactFusedPrecision₄ AzBigExpFloat.mulAddMulPrecRound

def checkBigExponentFloatMulSubMul : String → Verdict :=
  withBigExponentFloatNames <| checkFloatFused4With "mul_sub_mul" "mul_sub_mul"
    parseFloat exactFusedPrecision₄ AzBigExpFloat.mulSubMulPrecRound

def checkBigExponentFloatMulAddMulRational : String → Verdict :=
  withBigExponentFloatNames checkFloatMulAddMulRational

def checkBigExponentFloatMulSubMulRational : String → Verdict :=
  withBigExponentFloatNames checkFloatMulSubMulRational

/-- A precision that holds `x % y` exactly. For `|x| < |y|` the remainder is `x`; otherwise `x`'s
exponent is at least `y`'s, the remainder is below `|y|` and a multiple of the lower of the two
operands' last bits, so the span from that bit to `y`'s exponent, at most the sum of the
precisions, suffices. -/
def exactRemPrecision (x y : AzBigExpFloat) : Nat :=
  match x, y with
  | .finite _ e p _ _, .finite _ e' p' _ _ =>
    if AzBigExpFloat.lt (AzBigExpFloat.abs x) (AzBigExpFloat.abs y) then p
    else
      let low := min (e - (AzNat.ofNat p).toAzInt) (e' - (AzNat.ofNat p').toAzInt)
      max 1 (e' - low).natAbs.toNat
  | .finite _ _ p _ _, _ => p
  | _, _ => 1

/-- `x % y = z`, exact, else `Float`'s `rem_prec[_round]` forms. -/
def checkBigExponentFloatRem : String → Verdict :=
  withBigExponentFloatNames fun line =>
    match binaryOp line "%" with
    | some (x, y, z) => do
      let x ← expect "x" (parseFloat x)
      let y ← expect "y" (parseFloat y)
      let z ← expect "z" (parseFloat z)
      expectFloat "%" (AzBigExpFloat.remPrecRound x y (exactRemPrecision x y) .Nearest).1 z
    | none => checkFloatRem line

def checkBigExponentFloatRoundToInteger : String → Verdict :=
  withBigExponentFloatNames checkFloatRoundToInteger

def checkBigExponentFloatRoundToIntegerThen : String → Verdict :=
  withBigExponentFloatNames checkFloatRoundToIntegerThen

def checkBigExponentFloatPowerOf2 : String → Verdict := withBigExponentFloatNames checkFloatPowerOf2

/-- `(x).name() = b`, BEF's form of a predicate. -/
def checkBigExponentFloatPredicate (name : String) (f : AzBigExpFloat → Bool) (line : String) :
    Verdict := do
  let (x, args, b) ← expect s!"an `(x).{name}() = b` line" (methodCall line name)
  if !args.isEmpty then fail s!"{name} takes no arguments"
  let x ← expect "x" (parseFloat x)
  let b ← expect "bool" (parseBool b)
  expectEq name (f x) b

def checkBigExponentFloatIsNan : String → Verdict :=
  checkBigExponentFloatPredicate "is_nan" fun x => x.isNaN

def checkBigExponentFloatIsFinite : String → Verdict :=
  checkBigExponentFloatPredicate "is_finite" fun x => x.isFinite

def checkBigExponentFloatIsInfinite : String → Verdict :=
  checkBigExponentFloatPredicate "is_infinite" fun x => x.isInfinite

def checkBigExponentFloatIsZero : String → Verdict :=
  checkBigExponentFloatPredicate "is_zero" fun x => x.isZero

def checkBigExponentFloatIsNormal : String → Verdict :=
  checkBigExponentFloatPredicate "is_normal" fun x => x.isNormal

def checkBigExponentFloatIsInteger : String → Verdict :=
  checkBigExponentFloatPredicate "is_integer" fun x => x.isInteger

def checkBigExponentFloatIsPowerOf2 : String → Verdict :=
  withBigExponentFloatNames checkFloatIsPowerOf2

/-- `(x).sign() = Less|Equal|Greater`: with no negative zero, zero's sign is `Equal`. -/
def checkBigExponentFloatSign (line : String) : Verdict := do
  let (x, args, o) ← expect "an `(x).sign() = o` line" (methodCall line "sign")
  if !args.isEmpty then fail "sign takes no arguments"
  let x ← expect "x" (parseFloat x)
  let o ← expect "ordering" (parseOrdering o)
  let computed ← match x with
    | .zero => pure Ordering.eq
    | .nan => fail "NaN has no sign"
    | x => pure (if x.isPositive then Ordering.gt else .lt)
  expectEq "sign" (orderingName computed) (orderingName o)

/-- `(x).name() = Some(n)` or `None`, rewritten as `name(x) = …` for the `Float` check. -/
def asFunctionLine (name line : String) : String :=
  match methodCall line name with
  | some (x, [], r) => s!"{name}({x}) = {r}"
  | _ => line

def checkBigExponentFloatGetExponent : String → Verdict :=
  fun line => checkFloatGetExponent (asFunctionLine "get_exponent" line)

def checkBigExponentFloatGetPrec : String → Verdict :=
  fun line => checkFloatGetPrec (asFunctionLine "get_prec" line)

def checkBigExponentFloatToSignificand : String → Verdict :=
  fun line => checkFloatToSignificand (asFunctionLine "to_significand" line)

def checkBigExponentFloatConstant : String → Verdict := withBigExponentFloatNames checkFloatConstant

def checkBigExponentFloatIrrationalConstant : String → Verdict :=
  withBigExponentFloatNames checkFloatIrrationalConstant

def checkBigExponentFloatPartialCmp : String → Verdict :=
  withBigExponentFloatNames checkFloatPartialCmp

def checkBigExponentFloatComparablePartialCmp : String → Verdict := checkComparableFloatPartialCmp

def checkBigExponentFloatEq : String → Verdict := withBigExponentFloatNames checkFloatEq

def checkBigExponentFloatComparableEq : String → Verdict := checkComparableFloatEq

/-- A float compared with a natural or an integer, which BEF's demos print in decimal. -/
def checkBigExponentFloatPartialCmpInteger (line : String) : Verdict := do
  let (x, y, o) ← floatComparisonLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseAzInt y)
  expectEq "partial_cmp"
    (partialOrderingName (AzBigExpFloat.partialCompare x (AzBigExpFloat.ofAzInt y)))
    (partialOrderingName o)

def checkBigExponentFloatPartialEqInteger (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseAzInt y)
  expectEq "partial_eq" (AzBigExpFloat.eqIEEE x (AzBigExpFloat.ofAzInt y)) e

/-- `BigExponentFloat::from(n) = z`, `n` a decimal integer of any type: exact. -/
def checkBigExponentFloatFromExact (line : String) : Verdict := do
  let (args, res) ←
    expect "a `BigExponentFloat::from(n) = z` line" (functionCall line (typed "from"))
  let n ← match args with
    | [n] => expect "n" (parseAzInt n)
    | _ => fail "from takes one argument"
  let z ← expect "z" (parseFloat res)
  expectFloat "from" (AzBigExpFloat.ofAzInt n) z

/-- The exact `from` form, else `Float`'s `from_T_prec[_round]` and `try_from` forms. -/
def checkBigExponentFloatFromIntegerWith (typeName : String) (line : String) : Verdict :=
  if (functionCall line (typed "from")).isSome then checkBigExponentFloatFromExact line
  else withBigExponentFloatNames (checkFloatFromInteger typeName) line

def checkBigExponentFloatFromNatural : String → Verdict :=
  checkBigExponentFloatFromIntegerWith "natural"

def checkBigExponentFloatFromInteger : String → Verdict :=
  checkBigExponentFloatFromIntegerWith "integer"

/-- `BigExponentFloat::from(u)`/`const_from_unsigned(u)`, exact, and
`from_unsigned_prec[_round](u, p[, rm]) = (z, o)`, `u` in decimal. -/
def checkBigExponentFloatFromUnsigned (line : String) : Verdict :=
  match functionCall line (typed "const_from_unsigned") with
  | some (args, res) =>
    checkBigExponentFloatFromExact s!"{typed "from"}({", ".intercalate args}) = {res}"
  | none =>
    if (functionCall line (typed "from")).isSome then checkBigExponentFloatFromExact line
    else checkFloatFromInteger "unsigned" line

def checkBigExponentFloatFromRational : String → Verdict :=
  withBigExponentFloatNames checkFloatFromRational

end Azurite.Oracle
