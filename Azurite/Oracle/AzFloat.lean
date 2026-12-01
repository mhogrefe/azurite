/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzRat
import Azurite.Oracle.MalachiteFloat
import Azurite.AzFloat.Add
import Azurite.AzFloat.AddSubRat
import Azurite.AzFloat.Div
import Azurite.AzFloat.DivRat
import Azurite.AzFloat.Mul
import Azurite.AzFloat.MulRat
import Azurite.AzFloat.PrimeConstant
import Azurite.AzFloat.ProuhetThueMorse
import Azurite.AzFloat.Rsqrt
import Azurite.AzFloat.Sqrt
import Azurite.AzFloat.Compare
import Azurite.AzFloat.Constants
import Azurite.AzFloat.Phi
import Azurite.AzFloat.Conversion
import Azurite.AzFloat.HexString
import Azurite.AzFloat.Shift
import Azurite.AzFloat.Sum
import Azurite.AzFloat.Product
import Azurite.AzFloat.ExpConstants
import Azurite.AzFloat.Ln2
import Azurite.AzFloat.Lemniscate
import Azurite.AzFloat.GaussConstant
import Azurite.AzFloat.PiConstants
import Azurite.AzFloat.Pi
import Azurite.AzFloat.Catalan
import Azurite.AzFloat.EulerGamma
import Azurite.AzFloat.GelfondSchneider
import Azurite.AzFloat.Ramanujan
import Azurite.AzFloat.Gelfond
import Azurite.AzFloat.Recip
import Azurite.AzFloat.AddMul
import Azurite.AzFloat.AddMulRat
import Azurite.AzFloat.MulAddMul
import Azurite.AzFloat.MulAddMulRat
import Azurite.AzFloat.RoundToInteger
import Azurite.AzFloat.Rem
import Azurite.AzFloat.SqrtRat
import Azurite.AzFloat.Agm
import Azurite.AzFloat.Ln
import Azurite.AzFloat.LambertW
import Azurite.AzFloat.TreeT
import Azurite.AzFloat.Gd
import Azurite.AzFloat.GdRat
import Azurite.AzFloat.GdInv
import Azurite.AzFloat.GdInvRat
import Azurite.AzFloat.Gamma
import Azurite.AzFloat.GammaRat
import Azurite.AzFloat.LnGamma
import Azurite.AzFloat.LnGammaRat
import Azurite.AzFloat.WrightOmega
import Azurite.AzFloat.LnRat
import Azurite.AzFloat.LnP1
import Azurite.AzFloat.Log2
import Azurite.AzFloat.Log2Rat
import Azurite.AzFloat.Log2P1
import Azurite.AzFloat.Log10
import Azurite.AzFloat.LogBasePow2
import Azurite.AzFloat.LogBasePow2Rat
import Azurite.AzFloat.LogBasePow2P1
import Azurite.AzFloat.LogBase
import Azurite.AzFloat.LogBaseRat
import Azurite.AzFloat.LogBaseP1
import Azurite.AzFloat.LogBaseFloat
import Azurite.AzFloat.LogBaseFloatP1
import Azurite.AzFloat.LogBaseRatFloat
import Azurite.AzFloat.LogBaseRatBase
import Azurite.AzFloat.LogBaseRatBaseP1
import Azurite.AzFloat.LogBaseRatRat
import Azurite.AzFloat.Dottie
import Azurite.AzFloat.Exp
import Azurite.AzFloat.ExpRat
import Azurite.AzFloat.ExpM1
import Azurite.AzFloat.ExpM1Rat
import Azurite.AzFloat.Pow2
import Azurite.AzFloat.Pow2Rat
import Azurite.AzFloat.Pow2M1
import Azurite.AzFloat.Pow2M1Rat
import Azurite.AzFloat.PowBase
import Azurite.AzFloat.PowBaseRat
import Azurite.AzFloat.PowBaseM1
import Azurite.AzFloat.PowBaseM1Rat
import Azurite.AzFloat.Pow10
import Azurite.AzFloat.PowInt
import Azurite.AzFloat.Cbrt
import Azurite.AzFloat.CbrtRat
import Azurite.AzFloat.Pow
import Azurite.AzFloat.PowRat
import Azurite.AzFloat.RatPow
import Azurite.AzFloat.RatPowRat
import Azurite.AzFloat.Cos
import Azurite.AzFloat.CosRat
import Azurite.AzFloat.CosPi
import Azurite.AzFloat.CosWithPeriod
import Azurite.AzFloat.CosRatWithPeriod
import Azurite.AzFloat.Sin
import Azurite.AzFloat.SinRat
import Azurite.AzFloat.SinPi
import Azurite.AzFloat.SinWithPeriod
import Azurite.AzFloat.SinRatWithPeriod
import Azurite.AzFloat.SinCos
import Azurite.AzFloat.SinCosRat
import Azurite.AzFloat.SinCosWithPeriod
import Azurite.AzFloat.SinCosRatWithPeriod
import Azurite.AzFloat.SinCosPi
import Azurite.AzFloat.Tan
import Azurite.AzFloat.TanRat
import Azurite.AzFloat.TanWithPeriod
import Azurite.AzFloat.TanRatWithPeriod
import Azurite.AzFloat.TanPi
import Azurite.AzFloat.Sec
import Azurite.AzFloat.SecWithPeriod
import Azurite.AzFloat.Csc
import Azurite.AzFloat.Cot
import Azurite.AzFloat.Atan
import Azurite.AzFloat.AtanRat
import Azurite.AzFloat.AtanWithPeriod
import Azurite.AzFloat.AtanRatWithPeriod
import Azurite.AzFloat.AtanPi
import Azurite.AzFloat.Atan2
import Azurite.AzFloat.Atan2Rat
import Azurite.AzFloat.Atan2WithPeriod
import Azurite.AzFloat.Atan2RatWithPeriod
import Azurite.AzFloat.Atan2Pi
import Azurite.AzFloat.Asin
import Azurite.AzFloat.AsinRat
import Azurite.AzFloat.AsinWithPeriod
import Azurite.AzFloat.AsinRatWithPeriod
import Azurite.AzFloat.AsinPi
import Azurite.AzFloat.Acos
import Azurite.AzFloat.AcosRat
import Azurite.AzFloat.AcosWithPeriod
import Azurite.AzFloat.AcosRatWithPeriod
import Azurite.AzFloat.AcosPi
import Azurite.AzFloat.Asec
import Azurite.AzFloat.AsecRat
import Azurite.AzFloat.AsecWithPeriod
import Azurite.AzFloat.AsecPi
import Azurite.AzFloat.Acsc
import Azurite.AzFloat.AcscRat
import Azurite.AzFloat.AcscWithPeriod
import Azurite.AzFloat.AcscPi
import Azurite.AzFloat.Acot
import Azurite.AzFloat.AcotRat
import Azurite.AzFloat.AcotWithPeriod
import Azurite.AzFloat.AcotPi
import Azurite.AzFloat.Sinh
import Azurite.AzFloat.SinhRat
import Azurite.AzFloat.Cosh
import Azurite.AzFloat.CoshRat
import Azurite.AzFloat.SinhCosh
import Azurite.AzFloat.SinhCoshRat
import Azurite.AzFloat.Tanh
import Azurite.AzFloat.TanhRat
import Azurite.AzFloat.Sech
import Azurite.AzFloat.SechRat
import Azurite.AzFloat.Csch
import Azurite.AzFloat.CschRat
import Azurite.AzFloat.Coth
import Azurite.AzFloat.CothRat
import Azurite.AzFloat.Asinh
import Azurite.AzFloat.AsinhRat
import Azurite.AzFloat.Acosh
import Azurite.AzFloat.AcoshRat
import Azurite.AzFloat.Atanh
import Azurite.AzFloat.AtanhRat
import Azurite.AzFloat.Asech
import Azurite.AzFloat.AsechRat
import Azurite.AzFloat.Acsch
import Azurite.AzFloat.AcschRat
import Azurite.AzFloat.Acoth
import Azurite.AzFloat.AcothRat

/-!
# Checks for Malachite's `Float` against `AzFloat`

One check per line shape that a `Float` demo prints in its `_debug` form, where every value is
written in Malachite's exact hexadecimal format with its precision (`0x1.8#2`), which Azurite
reads with `AzFloat.ofHexString`. Each check recomputes the operation with `AzFloat`, whose
exponent is unbounded, and passes the result through `clamp` (`Azurite.Oracle.MalachiteFloat`),
which applies Malachite's exponent range; the result is then compared structurally, so the
precision must agree as well as the value. Malachite's `-0.0` has no Azurite counterpart: the
sign of a zero is read from the line where a check needs it and ignored when comparing results.
Malachite's `Exact` rounding mode is checked as "the rounding in any mode is exact". The
correspondence is documented on Malachite's "Malachite for Azurite Users: Floats" page.
-/

namespace Azurite.Oracle

open Azurite

/-! ### Dialects: `Float` and `BigExponentFloat` -/

/-- How a demo writes its floats and how its results are judged. Malachite's `Float` prints
`0x1.8#2`, with the precision, has a negative zero, and has a bounded exponent, so each result is
clamped to `Float`'s exponent range and compared together with its precision. Malachite's
`BigExponentFloat` prints `0x1.8`, without a precision (its precision is the number of significant
bits), has no negative zero, and has an unbounded exponent, so results are not clamped and are
compared by value. Each check runs under the dialect of its mode; `Float`'s is the default. -/
class FloatDialect where
  /-- A float as the demo prints it, with whether it was a negative zero. -/
  parse : String → Option (AzFloat × Bool)
  /-- Whether a computed result agrees with a printed one. -/
  same : AzFloat → AzFloat → Bool
  /-- Applies the type's exponent range to a result rounded with the given mode and ordering. -/
  adjust : AzFloat → Ordering → RoundingMode → AzFloat × Ordering
  /-- The precision of a plain line, `x op y = z` or `name(x) = z`, with no precision written. -/
  plainPrecision : AzFloat → AzFloat → Nat
  /-- The type's name, as the demos print it in associated-function calls, `Float::name(…)`. -/
  typeName : String

/-- A `Float` as Malachite prints it; `-0x0.0` reads as `zero` with the negative-zero flag. -/
def parseFloatHex (s : String) : Option (AzFloat × Bool) :=
  let s := trim s
  if s == "-0x0.0" then some (.zero, true) else (AzFloat.ofHexString s).map (·, false)

instance (priority := low) floatDialect : FloatDialect where
  parse := parseFloatHex
  same := (· == ·)
  adjust := clamp
  plainPrecision := AzFloat.combinedPrecision
  typeName := "Float"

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
number of significant bits, by appending that precision for `AzFloat.ofHexString`. A
`BigExponentFloat` has no negative zero, so `-0x0.0` and a written precision are rejected. -/
def parseBigExponentFloatHex (s : String) : Option (AzFloat × Bool) :=
  let s := trim s
  if s.contains '#' || s == "-0x0.0" then none
  else if s == "NaN" || s == "Infinity" || s == "-Infinity" || s == "0x0.0" then
    (AzFloat.ofHexString s).map (·, false)
  else
    let body := if s.startsWith "-" then dropChars s 1 else s
    if !body.startsWith "0x" then none
    else
      let mantissa := ((dropChars body 2).splitOn "E").headD ""
      let p := significantHexBits (mantissa.toList.filter (· != '.'))
      if p == 0 then none else (AzFloat.ofHexString s!"{s}#{p}").map (·, false)

/-- Whether two floats have the same value, whatever their precisions: two finite values agree
when their signs and exponents agree and their left-aligned significands, each shifted by the
other's width, agree. -/
def sameFloatValue : AzFloat → AzFloat → Bool
  | .finite s e p m _, .finite s' e' p' m' _ =>
    s == s' && e == e' &&
      m.shiftLeft (AzFloat.alignedBits p') == m'.shiftLeft (AzFloat.alignedBits p)
  | x, y => x == y

/-- The precision of an exact sum, difference, or product of the finite `x` and `y`: enough bits to
span both operands' significant bits, or the sum of their precisions, whichever is larger. A
special operand needs no precision, `1`. -/
def exactPrecision (x y : AzFloat) : Nat :=
  match x, y with
  | .finite _ e p _ _, .finite _ e' p' _ _ =>
    let low := min (e - (AzNat.ofNat p).toAzInt) (e' - (AzNat.ofNat p').toAzInt)
    let span := (max e e' - low).natAbs.toNat
    max (span + 1) (p + p')
  | .finite _ _ p _ _, _ | _, .finite _ _ p _ _ => p
  | _, _ => 1

@[reducible] def bigExponentFloatDialect : FloatDialect where
  parse := parseBigExponentFloatHex
  same := sameFloatValue
  adjust := fun r o _ => (r, o)
  plainPrecision := exactPrecision
  typeName := "BigExponentFloat"

-- The checks below take the dialect as an instance argument on purpose: `Float`'s is the global
-- default, and `AzBigExponentFloat.lean` reuses them under a local instance of higher priority.
-- The linter would have the argument removed because a global instance exists.
set_option linter.concreteInstances false

variable [FloatDialect]

/-- An associated function's name as the dialect's demos print it, `Float::name`. -/
def typed (name : String) : String := s!"{FloatDialect.typeName}::{name}"

/-- A float as the current dialect prints it, with whether it was a negative zero. -/
def parseFloat (s : String) : Option (AzFloat × Bool) := FloatDialect.parse s

/-- The hexadecimal rendering, with the sign of a zero restored. -/
def floatString (x : AzFloat) (negativeZero : Bool) : String :=
  if negativeZero && x matches .zero then "-0x0.0" else AzFloat.toHexString x

/-- The verdict for a computed float against a printed one; zeros agree regardless of sign. -/
def expectFloat (what : String) (computed : AzFloat) (printed : AzFloat × Bool) :
    Verdict :=
  if FloatDialect.same computed printed.1 then .ok ()
  else disagree s!"{what}: Azurite computed {AzFloat.toHexString computed}, Malachite printed \
    {floatString printed.1 printed.2}"

/-- The verdict for a computed `(float, ordering)` pair against a printed one. -/
def expectFloatPair (what : String) (computed : AzFloat × Ordering)
    (printed : (AzFloat × Bool) × Ordering) : Verdict :=
  if FloatDialect.same computed.1 printed.1.1 && computed.2 == printed.2 then .ok ()
  else disagree s!"{what}: Azurite computed ({AzFloat.toHexString computed.1}, \
    {orderingName computed.2}), Malachite printed ({floatString printed.1.1 printed.1.2}, \
    {orderingName printed.2})"

/-- A printed `(float, ordering)` pair. -/
def parseFloatPair (s : String) : Except Failure ((AzFloat × Bool) × Ordering) := do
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
def combined (x y : AzFloat) : Nat := FloatDialect.plainPrecision x y

/-- Rounds with Azurite in the given `Rounding`, then applies Malachite's exponent range. Under
`Exact`, Malachite only prints a line when no rounding is needed, so the result of any mode must
be exact. -/
def roundedResult (what : String) (f : RoundingMode → AzFloat × Ordering)
    (rm : Rounding) : Except Failure (AzFloat × Ordering) :=
  match rm with
  | .mode m => let (r, o) := f m; pure (FloatDialect.adjust r o m)
  | .exact =>
    let (r, o) := f .Nearest
    if o != .eq then disagree s!"{what}: Malachite printed an Exact result that rounds"
    else pure (FloatDialect.adjust r o .Nearest)

/-- `roundedResult` for a function with two results, such as `sinCosPrecRound`; under `Exact`,
both must be exact. -/
def roundedResults (what : String)
    (f : RoundingMode → (AzFloat × Ordering) × (AzFloat × Ordering)) (rm : Rounding) :
    Except Failure ((AzFloat × Ordering) × (AzFloat × Ordering)) :=
  match rm with
  | .mode m =>
    let (a, b) := f m
    pure (FloatDialect.adjust a.1 a.2 m, FloatDialect.adjust b.1 b.2 m)
  | .exact =>
    let (a, b) := f .Nearest
    if a.2 != .eq || b.2 != .eq then
      disagree s!"{what}: Malachite printed an Exact result that rounds"
    else pure (FloatDialect.adjust a.1 a.2 .Nearest, FloatDialect.adjust b.1 b.2 .Nearest)

/-- The verdict for two computed `(float, ordering)` pairs against a printed `(r, s, o_r, o_s)`
quadruple, or against an `(r, s)` pair when Malachite prints no orderings. -/
def expectFloatPairs (what : String) (computed : (AzFloat × Ordering) × (AzFloat × Ordering))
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
    (f : AzFloat × Bool → AzFloat × Bool → Nat → RoundingMode → AzFloat × Ordering)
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
    let computed ← roundedResult name (f x y (combined x.1 y.1)) rm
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
    let computed ← roundedResult name (f x y (combined x.1 y.1)) (.mode .Nearest)
    expectFloat s!"x {op} y" computed.1 z

/-- An operation on the values alone, the signs of zero operands not mattering to a nonzero
result. -/
def onValues (f : AzFloat → AzFloat → Nat → RoundingMode → AzFloat × Ordering)
    (x y : AzFloat × Bool) : Nat → RoundingMode → AzFloat × Ordering := f x.1 y.1

def checkFloatAdd : String → Verdict := checkFloatBinary "+" "add" (onValues AzFloat.addPrecRound)

def checkFloatSub : String → Verdict := checkFloatBinary "-" "sub" (onValues AzFloat.subPrecRound)

def checkFloatMul : String → Verdict := checkFloatBinary "*" "mul" (onValues AzFloat.mulPrecRound)

/-- Division by a zero gives `±∞` with the sign of the dividend times the sign of the zero, so a
`-0.0` divisor, which Azurite reads as `zero`, negates Azurite's result. -/
def checkFloatDiv : String → Verdict := checkFloatBinary "/" "div" fun x y p m =>
  let (r, o) := AzFloat.divPrecRound x.1 y.1 p m
  (if y.2 then AzFloat.neg r else r, o)

/-- The precision Malachite's `sum`, `product`, and their `_round` forms use: the largest of the
inputs' precisions, a special value counting as 1, and 1 for an empty list. -/
def listPrecision (xs : List AzFloat) : Nat :=
  xs.foldl (fun p x => max p (x.precision?.getD 1)) 1

/-- A list of floats as the `_debug` demos print it, `[0x1.0#1, …]`, possibly behind a `&`. -/
def parseFloatList (s : String) : Option (List AzFloat) :=
  (parseList (stripRef s)).bind fun l => l.mapM fun x => (parseFloat x).map (·.1)

/-- A fold over a list of floats in one of its four shapes: `name([x, …]) = z`,
`Float::name_prec(&[x, …], p) = (z, o)`, `Float::name_round(&[x, …], rm) = (z, o)`, or
`Float::name_prec_round(&[x, …], p, rm) = (z, o)`. -/
def checkFloatListFold (name : String) (f : List AzFloat → Nat → RoundingMode → AzFloat × Ordering)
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

def checkFloatSum : String → Verdict := checkFloatListFold "sum" AzFloat.sumPrecRound

def checkFloatProduct : String → Verdict := checkFloatListFold "product" AzFloat.productPrecRound

/-- One mixed operation's line already taken apart: the float `x`, the rational `q`, the
precision (`x`'s, `AzFloat.ratOpPrecision`, when absent), the rounding mode (`Nearest` when
absent), and the printed `(z, o)`. -/
def checkFloatRationalShape (what name : String)
    (f : AzFloat × Bool → AzRat → Nat → RoundingMode → AzFloat × Ordering)
    (x q : String) (p rm : Option String) (res : String) : Verdict := do
  let x ← expect "x" (parseFloat x)
  let q ← expect "q" (parseAzRat q)
  let p ← match p with
    | some p => expect "precision" (parseNat p)
    | none => pure (AzFloat.ratOpPrecision x.1)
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
and `_round` shapes use the precision of `x` (`AzFloat.ratOpPrecision`). `f` computes `x op q`
and `g` computes `q op x`; each receives `x` with its negative-zero flag. -/
def checkFloatRationalBinary (op name : String)
    (f : AzFloat × Bool → AzRat → Nat → RoundingMode → AzFloat × Ordering)
    (g : AzRat → AzFloat × Bool → Nat → RoundingMode → AzFloat × Ordering)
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
      let computed ← roundedResult name (f x q (AzFloat.ratOpPrecision x.1)) (.mode .Nearest)
      expectFloat s!"x {op} q" computed.1 z
    | _, _, some q, some x =>
      let computed ← roundedResult name (g q x (AzFloat.ratOpPrecision x.1)) (.mode .Nearest)
      expectFloat s!"q {op} x" computed.1 z
    | _, _, _, _ => fail s!"could not parse a float and a rational around `{op}`"

def checkFloatAddRational : String → Verdict :=
  checkFloatRationalBinary "+" "add_rational" (fun x => AzFloat.addRatPrecRound x.1)
    (fun q x => AzFloat.addRatPrecRound x.1 q) none

def checkFloatSubRational : String → Verdict :=
  checkFloatRationalBinary "-" "sub_rational" (fun x => AzFloat.subRatPrecRound x.1)
    (fun q x => AzFloat.ratSubPrecRound q x.1) none

def checkFloatMulRational : String → Verdict :=
  checkFloatRationalBinary "*" "mul_rational" (fun x => AzFloat.mulRatPrecRound x.1)
    (fun q x => AzFloat.mulRatPrecRound x.1 q) none

/-- `x / q` and `q / x`. Malachite's `q / -0.0` is `∓∞`, with the sign of the zero, which
Azurite, reading the zero as unsigned, gives as `±∞`; so the result is negated when `x` is
`-0.0`, as for `checkFloatDiv`. -/
def checkFloatDivRational : String → Verdict :=
  checkFloatRationalBinary "/" "div_rational" (fun x => AzFloat.divRatPrecRound x.1)
    (fun q x p m =>
      let (r, o) := AzFloat.ratDivPrecRound q x.1 p m
      (if x.2 then AzFloat.neg r else r, o))
    (some "rational_div_float")

/-- A unary operation's line in one of its four shapes: the plain one (`(x) ^ 2 = z` or
`(x).sqrt() = z`), `(x).name_prec(p) = (z, o)`, `(x).name_round(rm) = (z, o)`, or
`(x).name_prec_round(p, rm) = (z, o)`. The plain shape rounds to nearest at `x`'s precision. -/
def checkFloatUnarySigned (name : String) (plain : String → Option (String × String))
    (f : AzFloat × Bool → Nat → RoundingMode → AzFloat × Ordering) (line : String) :
    Verdict := do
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
    let computed ← roundedResult name (f x (x.1.precision?.getD 1)) rm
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
    let computed ← roundedResult name (f x (x.1.precision?.getD 1)) (.mode .Nearest)
    expectFloat name computed.1 z

/-- `checkFloatUnarySigned` for an operation that does not depend on the sign of a zero input. -/
def checkFloatUnary (name : String) (plain : String → Option (String × String))
    (f : AzFloat → Nat → RoundingMode → AzFloat × Ordering) : String → Verdict :=
  checkFloatUnarySigned name plain fun x => f x.1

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
  checkFloatUnary "square" squareLine AzFloat.sqrPrecRound

def checkFloatSqrt : String → Verdict := checkFloatUnary "sqrt" sqrtLine AzFloat.sqrtPrecRound

/-- `(x).reciprocal_sqrt() = z`. -/
def reciprocalSqrtLine (line : String) : Option (String × String) := do
  let (x, args, z) ← methodCall line "reciprocal_sqrt"
  guard args.isEmpty
  pure (x, z)

/-- `1/√x`. A `-0.0` input, which Azurite reads as `zero`, gives `+∞` in both libraries, so no
sign adjustment is needed. -/
def checkFloatReciprocalSqrt : String → Verdict :=
  checkFloatUnary "reciprocal_sqrt" reciprocalSqrtLine AzFloat.rsqrtPrecRound

/-- `(x).reciprocal() = z`. -/
def reciprocalLine (line : String) : Option (String × String) := do
  let (x, args, z) ← methodCall line "reciprocal"
  guard args.isEmpty
  pure (x, z)

/-- `1/x`: `AzFloat.recipPrecRound`. Malachite's `1/(-0.0)` is `-∞`, which Azurite, reading the
zero as unsigned, gives as `+∞`, so the result is negated for a `-0.0` input, as in
`checkFloatDiv`. -/
def checkFloatReciprocal : String → Verdict :=
  checkFloatUnarySigned "reciprocal" reciprocalLine fun x p m =>
    let (r, o) := AzFloat.recipPrecRound x.1 p m
    (if x.2 then AzFloat.neg r else r, o)

/-- `-(x) = z`. -/
def checkFloatNeg (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `-(x) = z` line" (splitEquals line)
  if !lhs.startsWith "-" then fail "not a negation"
  let x ← expect "x" (parseFloat (stripRef (dropChars lhs 1)))
  let z ← expect "z" (parseFloat rhs)
  expectFloat "neg" (AzFloat.neg x.1) z

/-- `|x| = z`. -/
def checkFloatAbs (line : String) : Verdict := do
  let (lhs, rhs) ← expect "an `|x| = z` line" (splitEquals line)
  if !(lhs.startsWith "|" && lhs.endsWith "|") then fail "not an `|x|` left-hand side"
  let x ← expect "x" (parseFloat (dropRightChars (dropChars lhs 1) 1))
  let z ← expect "z" (parseFloat rhs)
  expectFloat "abs" (AzFloat.abs x.1) z

/-- `x << s = z` or `x >> s = z`: an exact shift of the exponent, then Malachite's range, whose
rule for shifts is the `Nearest` one. -/
def checkFloatShift (op : String) (left : Bool) (line : String) : Verdict := do
  let (x, s, z) ← expect s!"an `x {op} s = z` line" (binaryOp line op)
  let x ← expect "x" (parseFloat x)
  let s ← expect "shift" (parseInt s)
  let z ← expect "z" (parseFloat z)
  let k := AzInt.ofInt (if left then s else -s)
  expectFloat op (FloatDialect.adjust (AzFloat.shiftLeft x.1 k) .eq .Nearest).1 z

def checkFloatShl : String → Verdict := checkFloatShift "<<" true

def checkFloatShr : String → Verdict := checkFloatShift ">>" false

/-- `Float::power_of_2_prec_round(e, p, rm) = (z, o)`, `Float::power_of_2_prec(e, p) = (z, o)`,
or `Float::power_of_2(e) = z` (precision 1, `Nearest`): `2^e`, exact, then Malachite's range. -/
def checkFloatPowerOf2 (line : String) : Verdict := do
  match functionCall line (typed "power_of_2_prec_round"),
      functionCall line (typed "power_of_2_prec"), functionCall line (typed "power_of_2") with
  | some ([e, p, rm], res), _, _ =>
    let e ← expect "exponent" (parseInt e)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult "power_of_2_prec_round"
      (fun m => AzFloat.setPrecRound (AzFloat.powerOf2 (AzInt.ofInt e)) p m) rm
    expectFloatPair "power_of_2_prec_round" computed printed
  | _, some ([e, p], res), _ =>
    let e ← expect "exponent" (parseInt e)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed := FloatDialect.adjust (AzFloat.setPrec (AzFloat.powerOf2 (AzInt.ofInt e)) p) .eq
      .Nearest
    expectFloatPair "power_of_2_prec" computed printed
  | _, _, some ([e], res) =>
    let e ← expect "exponent" (parseInt e)
    let z ← expect "z" (parseFloat res)
    expectFloat "power_of_2"
      (FloatDialect.adjust (AzFloat.powerOf2 (AzInt.ofInt e)) .eq .Nearest).1 z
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
  let computed ← roundedResult "set_prec_round" (AzFloat.setPrecRound x.1 p) rm
  expectFloatPair "set_prec_round" computed (z, o)

/-! ### Classification, sign, and accessors -/

/-- A predicate printed as `x<pos>` or `x<neg>`, on the float and its zero sign. -/
def checkFloatPredicate (pos neg : String) (f : AzFloat → Bool → Bool) (line : String) :
    Verdict := do
  let (x, expected) ←
    if line.endsWith neg then pure (dropRightChars line neg.length, false)
    else if line.endsWith pos then pure (dropRightChars line pos.length, true)
    else fail s!"not an `x{pos}` or `x{neg}` line"
  let x ← expect "x" (parseFloat x)
  expectEq (trim pos) (f x.1 x.2) expected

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
    | .finite s _ p m _ => s && (AzFloat.coreSignificand p m).isPowerOfTwo
    | _ => false

/-- `x is negative`, `x is zero`, or `x is positive`: Malachite's `sign` is the sign bit, so a
zero is positive or negative by its sign and never "zero". -/
def checkFloatSign (line : String) : Verdict := do
  let (x, expected) ←
    if line.endsWith " is negative" then pure (dropRightChars line 12, Ordering.lt)
    else if line.endsWith " is zero" then pure (dropRightChars line 8, Ordering.eq)
    else if line.endsWith " is positive" then pure (dropRightChars line 12, Ordering.gt)
    else fail "not a sign line"
  let (x, negativeZero) ← expect "x" (parseFloat x)
  let computed ← match x with
    | .zero => pure (if negativeZero then Ordering.lt else .gt)
    | .nan => fail "NaN has no sign"
    | x => pure (if x.isPositive then Ordering.gt else .lt)
  expectEq "sign" (orderingName computed) (orderingName expected)

/-- `name(x) = r` with a float argument. -/
def unaryFloatLine (line name : String) : Except Failure (AzFloat × Bool × String) := do
  let (args, res) ← expect s!"a `{name}(x) = r` line" (functionCall line name)
  let x ← match args with
    | [x] => pure x
    | _ => fail s!"{name} takes one argument"
  let (x, negativeZero) ← expect "x" (parseFloat x)
  pure (x, negativeZero, res)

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
values and when that power of two is below Malachite's range. -/
def checkFloatUlp (line : String) : Verdict := do
  let (x, _, res) ← unaryFloatLine line "ulp"
  let computed : Option AzFloat := x.ulp?.bind fun u =>
    if u.exponent?.any (· < minExponent) then none else some u
  if trim res == "None" then
    if let some u := computed then
      disagree s!"ulp: Azurite computed {AzFloat.toHexString u}, Malachite printed None"
    else pure ()
  else
    let z ← expect "ulp" (parseFloat res)
    match computed with
    | some u => expectFloat "ulp" u z
    | none => disagree s!"ulp: Azurite has none, Malachite printed {floatString z.1 z.2}"

/-- Malachite's name for each irrational constant that Azurite computes, with Azurite's
`PrecRound` function. -/
def irrationalConstants : List (String × (Nat → RoundingMode → AzFloat × Ordering)) :=
  [("sqrt_2", AzFloat.sqrt2PrecRound), ("sqrt_3", AzFloat.sqrt3PrecRound),
    ("sqrt_5", AzFloat.sqrt5PrecRound), ("sqrt_2_over_2", AzFloat.sqrt2Over2PrecRound),
    ("sqrt_3_over_3", AzFloat.sqrt3Over3PrecRound),
    ("sqrt_5_over_5", AzFloat.sqrt5Over5PrecRound), ("phi", AzFloat.phiPrecRound),
    ("prime_constant", AzFloat.primeConstantPrecRound),
    ("prouhet_thue_morse_constant", AzFloat.prouhetThueMorsePrecRound),
    ("ln_2", AzFloat.ln2PrecRound), ("log_2_e", AzFloat.log2EPrecRound),
    ("ln_10", AzFloat.ln10PrecRound), ("log_10_e", AzFloat.log10EPrecRound),
    ("log_2_10", AzFloat.log2TenPrecRound), ("log_10_2", AzFloat.log10TwoPrecRound),
    ("pi", AzFloat.piPrecRound), ("tau", AzFloat.tauPrecRound), ("e", AzFloat.ePrecRound),
    ("gauss_constant", AzFloat.gaussConstantPrecRound),
    ("lemniscate_constant", AzFloat.lemniscateConstantPrecRound),
    ("pi_over_2", AzFloat.piDiv2PrecRound), ("pi_over_3", AzFloat.piDiv3PrecRound),
    ("pi_over_4", AzFloat.piDiv4PrecRound), ("pi_over_6", AzFloat.piDiv6PrecRound),
    ("pi_over_8", AzFloat.piDiv8PrecRound), ("one_over_pi", AzFloat.oneDivPiPrecRound),
    ("two_over_pi", AzFloat.twoDivPiPrecRound), ("sqrt_pi", AzFloat.sqrtPiPrecRound),
    ("one_over_sqrt_pi", AzFloat.oneDivSqrtPiPrecRound),
    ("two_over_sqrt_pi", AzFloat.twoDivSqrtPiPrecRound),
    ("one_over_sqrt_tau", AzFloat.oneDivSqrtTauPrecRound),
    ("gelfonds_constant", AzFloat.gelfondPrecRound),
    ("ramanujans_constant", AzFloat.ramanujanPrecRound),
    ("gelfond_schneider_constant", AzFloat.gelfondSchneiderPrecRound),
    ("eulers_constant", AzFloat.eulerGammaPrecRound), ("cbrt_2", AzFloat.cbrt2PrecRound),
    ("catalans_constant", AzFloat.catalanConstantPrecRound),
    ("dottie_number", AzFloat.dottiePrecRound)]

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
  let names := [("min_positive_value_prec", minPositive true),
    ("max_finite_value_with_prec", maxFinite true),
    ("one_prec", fun p => AzFloat.setPrec AzFloat.one p),
    ("two_prec", fun p => AzFloat.setPrec AzFloat.two p)]
  let (name, f) ← match names.find? fun (n, _) => lhs.startsWith s!"{n}(" with
    | some nf => pure nf
    | none => fail "not a constant line"
  let (args, _) ← expect s!"a `{name}(p) = Z` line" (functionCall line name)
  let p ← match args with
    | [p] => expect "precision" (parseNat p)
    | _ => fail s!"{name} takes one argument"
  if p == 0 then fail "the precision is zero"
  let z ← expect "Z" (parseFloat rhs)
  expectFloat name (f p) z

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
  expectEq "partial_cmp" (partialOrderingName (AzFloat.partialCompare x.1 y.1))
    (partialOrderingName o)

/-- Malachite's `ComparableFloat` order, a total order: by value; equal nonzero values by
precision, the lower precision first for positive values and last for negative ones; `-0.0`
below `NaN` below `0.0`. -/
def comparableCmp (x : AzFloat × Bool) (y : AzFloat × Bool) : Ordering :=
  -- the position of the zeros and `NaN` in Malachite's order: `-0.0`, then `NaN`, then `0.0`
  let rank : AzFloat × Bool → Option Nat
    | (.zero, true) => some 0
    | (.nan, _) => some 1
    | (.zero, false) => some 2
    | _ => none
  match rank x, rank y with
  | some a, some b => compare a b
  | some _, none => if y.1.isPositive then .lt else .gt
  | none, some _ => if x.1.isPositive then .gt else .lt
  | none, none =>
    match AzFloat.partialCompare x.1 y.1 with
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
  expectEq "eq" (AzFloat.eqIEEE x.1 y.1) e

/-- `ComparableFloat`'s `Eq`: structural, so the precisions and the zero signs must agree and
`NaN` equals itself. -/
def checkComparableFloatEq (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseFloat y)
  expectEq "ComparableFloat::eq" (x.1 == y.1 && x.2 == y.2) e

/-- A float compared with a natural or an integer, printed in hexadecimal. -/
def checkFloatPartialCmpInteger (line : String) : Verdict := do
  let (x, y, o) ← floatComparisonLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseHexInteger y)
  expectEq "partial_cmp" (partialOrderingName (AzFloat.partialCompare x.1 (AzFloat.ofAzInt y)))
    (partialOrderingName o)

def checkFloatPartialEqInteger (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseFloat x)
  let y ← expect "y" (parseHexInteger y)
  expectEq "partial_eq" (AzFloat.eqIEEE x.1 (AzFloat.ofAzInt y)) e

/-! ### Conversion -/

/-- Malachite's exact conversion of an integer: the precision is the number of significant bits
without the trailing zero bits (`1000` has precision 7, not 10), where `ofAzInt` keeps them. -/
def exactFromInteger (z : AzInt) : AzFloat :=
  match z.abs.trailingZeros with
  | none => .zero
  | some t => (AzFloat.setPrecRound (AzFloat.ofAzInt z) (z.abs.size - t) .Floor).1

/-- `Float::try_from(z) = Ok("Z")` or `Err(Overflow)`, `Float::from_T_prec(z, p) = (Z, o)`, or
`Float::from_T_prec_round(z, p, rm) = (Z, o)`, for a natural or an integer `z` (printed in
decimal) and `T` its type name: exact conversion, or rounding to `p` bits, then Malachite's
range. -/
def checkFloatFromInteger (typeName : String) (line : String) : Verdict := do
  match functionCall line (typed s!"from_{typeName}_prec_round"),
      functionCall line (typed s!"from_{typeName}_prec"), functionCall line (typed "try_from") with
  | some ([z, p, rm], res), _, _ =>
    let z ← expect "z" (parseAzInt z)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult s!"from_{typeName}_prec_round"
      (AzFloat.setPrecRound (AzFloat.ofAzInt z) p) rm
    expectFloatPair s!"from_{typeName}_prec_round" computed printed
  | _, some ([z, p], res), _ =>
    let z ← expect "z" (parseAzInt z)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult s!"from_{typeName}_prec"
      (AzFloat.setPrecRound (AzFloat.ofAzInt z) p) (.mode .Nearest)
    expectFloatPair s!"from_{typeName}_prec" computed printed
  | _, _, some ([z], res) =>
    let z ← expect "z" (parseAzInt z)
    let exact := exactFromInteger z
    let printed ← expect "result" (parseResult res)
    match printed with
    | none =>
      if exact.exponent?.any (maxExponent < ·) then pure ()
      else disagree s!"try_from: Azurite computed {AzFloat.toHexString exact}, Malachite \
        printed an error"
    | some s =>
      -- the float is printed as a quoted string
      let s := trim s
      if !(s.startsWith "\"" && s.endsWith "\"") then fail "the result is not a quoted string"
      let z ← expect "Z" (parseFloat (dropRightChars (dropChars s 1) 1))
      if exact.exponent?.any (maxExponent < ·) then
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
  expectFloat "from" (exactFromInteger u.toAzInt) z

/-- `Float::from_rational_prec(q, p) = (Z, o)` or `Float::from_rational_prec_round(q, p, rm) =
(Z, o)`: `ofAzRatRound`, then Malachite's range. -/
def checkFloatFromRational (line : String) : Verdict := do
  match functionCall line (typed "from_rational_prec_round"),
      functionCall line (typed "from_rational_prec") with
  | some ([q, p, rm], res), _ =>
    let q ← expect "q" (parseAzRat q)
    let p ← expect "precision" (parseNat p)
    let rm ← expect "rounding mode" (parseRounding rm)
    let printed ← parseFloatPair res
    let computed ← roundedResult "from_rational_prec_round" (AzFloat.ofAzRatRound q p) rm
    expectFloatPair "from_rational_prec_round" computed printed
  | _, some ([q, p], res) =>
    let q ← expect "q" (parseAzRat q)
    let p ← expect "precision" (parseNat p)
    let printed ← parseFloatPair res
    let computed ← roundedResult "from_rational_prec" (AzFloat.ofAzRatRound q p) (.mode .Nearest)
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
    (f : AzRat → α → Nat → RoundingMode → AzFloat × Ordering) (line : String) : Verdict := do
  let (method, q, a, p, rm, res) ← readFloatOfRationalLine name n parseLead line
  let computed ← roundedResult method (f q a p) rm
  expectFloatPair method computed (← parseFloatPair res)

/-- `checkFloatOfRationalArgsWith` for a function with two results, such as `sin_cos_rational`,
printed `(x, y, o_x, o_y)`. -/
def checkFloatOfRationalArgsWith₂ {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α)
    (f : AzRat → α → Nat → RoundingMode → (AzFloat × Ordering) × (AzFloat × Ordering))
    (line : String) : Verdict := do
  let (method, q, a, p, rm, res) ← readFloatOfRationalLine name n parseLead line
  expectFloatPairs method (← roundedResults method (f q a p) rm) res

/-- `checkFloatOfRationalArgsWith` with no arguments after `q`. -/
def checkFloatOfRational (name : String) (f : AzRat → Nat → RoundingMode → AzFloat × Ordering) :
    String → Verdict :=
  checkFloatOfRationalArgsWith name 0 (fun _ => some ()) (fun q _ => f q)

/-- `checkFloatOfRationalArgsWith₂` with no arguments after `q`. -/
def checkFloatOfRational₂ (name : String)
    (f : AzRat → Nat → RoundingMode → (AzFloat × Ordering) × (AzFloat × Ordering)) :
    String → Verdict :=
  checkFloatOfRationalArgsWith₂ name 0 (fun _ => some ()) (fun q _ => f q)

/-- `Float::sqrt_rational_prec_round(q, p, rm)`: `sqrtRatPrecRound`. -/
def checkFloatSqrtRational : String → Verdict :=
  checkFloatOfRational "sqrt_rational" AzFloat.sqrtRatPrecRound

/-- `Float::reciprocal_sqrt_rational_prec_round(q, p, rm)`: `rsqrtRatPrecRound`. -/
def checkFloatReciprocalSqrtRational : String → Verdict :=
  checkFloatOfRational "reciprocal_sqrt_rational" AzFloat.rsqrtRatPrecRound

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
    (parseZ : String → Option α) (defaultPrec : AzFloat → AzFloat → α → Nat)
    (f : AzFloat → AzFloat → α → Nat → RoundingMode → AzFloat × Ordering) (line : String) :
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
    | none => pure (defaultPrec x.1 y.1 z)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult name (f x.1 y.1 z p) rm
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

/-- Malachite's AGM special cases, which follow MPFR's: after `NaN` and the infinities, a zero
argument gives `0` even when the other argument is negative, where Azurite checks for negative
arguments first and gives `NaN`. -/
def malachiteAgm (x y : AzFloat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  if x.isNaN || y.isNaN || x.isInfinite || y.isInfinite then AzFloat.agmPrecRound x y p m
  else if x.isZero || y.isZero then (AzFloat.zero, .eq)
  else AzFloat.agmPrecRound x y p m

/-- `malachiteAgm` for two rationals. -/
def malachiteAgmRat (x y : AzRat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  if x = 0 ∨ y = 0 then (AzFloat.zero, .eq) else AzFloat.agmRatPrecRound x y p m

/-- `malachiteAgm` for a float and a rational. -/
def malachiteAgmFloatRat (x : AzFloat) (q : AzRat) (p : Nat) (m : RoundingMode) :
    AzFloat × Ordering :=
  if x.isNaN || x.isInfinite then AzFloat.agmFloatRatPrecRound x q p m
  else if x.isZero then (AzFloat.zero, .eq)
  else if q = 0 then (AzFloat.zero, .eq)
  else AzFloat.agmFloatRatPrecRound x q p m

/-- The AGM of a float `x` and a `y` of type `α`, in all of Malachite's shapes: `agm(x, y) = r`,
`(x).{name}[_prec][_round][_val_ref|_ref_val|_ref_ref](y[, p][, rm]) = (r, o)`, and the
assignments `x := x; x.{name}[…]_assign[_ref](y[, p][, rm]) = o; x = r` and
`x := x; x.agm_assign(y); x = r`. The precision defaults to `defaultPrec x y`, the mode to
`Nearest`. -/
def checkFloatAgmWith {α : Type} (name : String) (parseY : String → Option α)
    (defaultPrec : AzFloat → α → Nat) (f : AzFloat → α → Nat → RoundingMode → AzFloat × Ordering)
    (plain : String := "agm") (line : String) : Verdict := do
  if line.startsWith s!"{plain}(" then
    let some (args, res) := functionCall line plain | fail s!"not a `{plain}(x, y) = r` line"
    let (x, y) ← match args with
      | [x, y] => pure (x, y)
      | _ => fail s!"{plain} takes two arguments"
    let x ← expect "x" (parseFloat (stripRef x))
    let y ← expect "y" (parseY (stripRef y))
    let computed ← roundedResult plain (f x.1 y (defaultPrec x.1 y)) (.mode .Nearest)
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
    | none => pure (defaultPrec x.1 y)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult method (f x.1 y p) rm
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

/-- `Float`'s `agm` family, against `AzFloat.agmPrecRound` (through `malachiteAgm`). -/
def checkFloatAgm : String → Verdict :=
  checkFloatAgmWith "agm" (fun s => (parseFloat s).map (·.1)) AzFloat.combinedPrecision
    malachiteAgm

/-- `Float`'s `agm_float_rational` family and `agm` with a `Rational`, against
`AzFloat.agmFloatRatPrecRound` (through `malachiteAgmFloatRat`); the default precision is `x`'s. -/
def checkFloatAgmFloatRational : String → Verdict :=
  checkFloatAgmWith "agm_float_rational" parseAzRat (fun x _ => x.precision?.getD 1)
    malachiteAgmFloatRat

/-- `Float::agm_rational_prec[_round][_val_ref|_ref_val|_ref_ref](x, y, p[, rm]) = (r, o)`, against
`AzFloat.agmRatPrecRound` (through `malachiteAgmRat`). -/
def checkFloatAgmRational (line : String) : Verdict := do
  let (lhs, rhs) ← expect "an `agm_rational_prec(…) = (r, o)` line" (splitEquals line)
  if !lhs.startsWith "agm_rational_prec" then fail "not an agm_rational line"
  let method := (lhs.splitOn "(").headD ""
  let some (args, _) := splitParenthesized lhs | fail "not a function call"
  let hasRound := ((dropChars method 17).splitOn "_").contains "round"
  let (x, y, p, rm) ← match splitArgs args, hasRound with
    | [x, y, p, rm], true => pure (x, y, p, some rm)
    | [x, y, p], false => pure (x, y, p, none)
    | _, _ => fail s!"{method}: wrong number of arguments"
  let x ← expect "x" (parseAzRat (stripRef x))
  let y ← expect "y" (parseAzRat (stripRef y))
  let p ← expect "precision" (parseNat p)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult method (malachiteAgmRat x y p) rm
  expectFloatPair method computed (← parseFloatPair rhs)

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
    (defaultPrec : Option (AzFloat → α → Nat) := none) :
    Except Failure (String × (AzFloat × Bool) × α × Nat × Rounding × String × Bool) := do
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
      | some d => d x.1 a
      | none => x.1.precision?.getD 1
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  pure (method, x, a, p, rm, res, withOrdering)

/-- A unary operation in the shapes `readFloatUnaryLine` reads, against `f x a p rm`. -/
def checkFloatUnaryArgsWith {α : Type} (name : String) (n : Nat)
    (parseLead : List String → Option α)
    (f : AzFloat → α → Nat → RoundingMode → AzFloat × Ordering) (line : String)
    (aliases : List String := []) (defaultPrec : Option (AzFloat → α → Nat) := none) :
    Verdict := do
  let (method, x, a, p, rm, res, withOrdering) ←
    readFloatUnaryLine name n parseLead line aliases defaultPrec
  let computed ← roundedResult method (f x.1 a p) rm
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
    (f : AzFloat → α → Nat → RoundingMode → (AzFloat × Ordering) × (AzFloat × Ordering))
    (line : String) : Verdict := do
  if line.startsWith "x := " then fail s!"{name}: assignments are not read"
  let (method, x, a, p, rm, res, _) ← readFloatUnaryLine name n parseLead line
  expectFloatPairs method (← roundedResults method (f x.1 a p) rm) res

/-- `checkFloatUnaryArgsWith₂` with no leading arguments. -/
def checkFloatUnaryWith₂ (name : String)
    (f : AzFloat → Nat → RoundingMode → (AzFloat × Ordering) × (AzFloat × Ordering)) :
    String → Verdict :=
  checkFloatUnaryArgsWith₂ name 0 (fun _ => some ()) (fun x _ => f x)

/-- `checkFloatUnaryArgsWith` with no leading arguments. -/
def checkFloatUnaryWith (name : String) (f : AzFloat → Nat → RoundingMode → AzFloat × Ordering) :
    String → Verdict :=
  checkFloatUnaryArgsWith name 0 (fun _ => some ()) (fun x _ => f x)

/-- `checkFloatUnaryArgsWith` with one leading integer argument, the `pow` of the
`log_base_power_of_2` families. -/
def checkFloatUnaryPowWith (name : String)
    (f : AzFloat → AzInt → Nat → RoundingMode → AzFloat × Ordering) : String → Verdict :=
  checkFloatUnaryArgsWith name 1 (fun | [k] => parseAzInt k | _ => none) f

/-- `Float`'s `ln` family, against `AzFloat.lnPrecRound`. -/
def checkFloatLn : String → Verdict := checkFloatUnaryWith "ln" AzFloat.lnPrecRound

/-- `Float`'s `ln_1_plus_x` family, against `AzFloat.lnP1PrecRound`. Malachite's
`ln_1_plus_x(-0.0)` is `-0.0`, where Azurite, with no signed zero, gives `0`; the sign of a zero
result is not compared. -/
def checkFloatLn1PlusX : String → Verdict :=
  checkFloatUnaryWith "ln_1_plus_x" AzFloat.lnP1PrecRound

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
    let computed ← roundedResult method (AzFloat.lnRatPrecRound n p) rm
    expectFloatPair method computed (← parseFloatPair res)
  else checkFloatOfRational "ln_rational" AzFloat.lnRatPrecRound line

/-- `Float`'s `log_base_2` family, against `AzFloat.log2PrecRound`. -/
def checkFloatLogBase2 : String → Verdict := checkFloatUnaryWith "log_base_2" AzFloat.log2PrecRound

/-- `Float`'s `log_base_2_1_plus_x` family, against `AzFloat.log2P1PrecRound`; as with
`ln_1_plus_x`, the sign of a zero result is not compared. -/
def checkFloatLogBase21PlusX : String → Verdict :=
  checkFloatUnaryWith "log_base_2_1_plus_x" AzFloat.log2P1PrecRound

/-- `Float::log_base_2_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.log2RatPrecRound`. -/
def checkFloatLogBase2Rational : String → Verdict :=
  checkFloatOfRational "log_base_2_rational" AzFloat.log2RatPrecRound

/-- `Float`'s `log_base_10` family, against `AzFloat.log10PrecRound`. -/
def checkFloatLogBase10 : String → Verdict :=
  checkFloatUnaryWith "log_base_10" AzFloat.log10PrecRound

/-- `Float`'s `log_base_10_1_plus_x` family, against `AzFloat.log10P1PrecRound`; as with
`ln_1_plus_x`, the sign of a zero result is not compared. -/
def checkFloatLogBase101PlusX : String → Verdict :=
  checkFloatUnaryWith "log_base_10_1_plus_x" AzFloat.log10P1PrecRound

/-- `Float::log_base_10_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.log10RatPrecRound`. -/
def checkFloatLogBase10Rational : String → Verdict :=
  checkFloatOfRational "log_base_10_rational" AzFloat.log10RatPrecRound

/-- `Float`'s `log_base_power_of_2` family, against `AzFloat.logBasePow2PrecRound`. -/
def checkFloatLogBasePowerOf2 : String → Verdict :=
  checkFloatUnaryPowWith "log_base_power_of_2" AzFloat.logBasePow2PrecRound

/-- `Float`'s `log_base_power_of_2_1_plus_x` family, against `AzFloat.logBasePow2P1PrecRound`; as
with `ln_1_plus_x`, the sign of a zero result is not compared. -/
def checkFloatLogBasePowerOf21PlusX : String → Verdict :=
  checkFloatUnaryPowWith "log_base_power_of_2_1_plus_x" AzFloat.logBasePow2P1PrecRound

/-- `Float::log_base_power_of_2_rational_prec[_round][_ref](q, k, p[, rm]) = (r, o)`, against
`AzFloat.logBasePow2RatPrecRound`. -/
def checkFloatLogBasePowerOf2Rational : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_power_of_2_rational" 1
    (fun | [k] => parseAzInt k | _ => none) AzFloat.logBasePow2RatPrecRound

/-- A 64-bit natural base, the `base` of the `log_base` families. -/
def parseLogBase : List String → Option UInt64
  | [b] => (parseNat b).bind fun n => if n < 2 ^ 64 then some n.toUInt64 else none
  | _ => none

/-- `Float`'s `log_base` family, against `AzFloat.logBasePrecRound`. -/
def checkFloatLogBase : String → Verdict :=
  checkFloatUnaryArgsWith "log_base" 1 parseLogBase AzFloat.logBasePrecRound

/-- `Float`'s `log_base_1_plus_x` family, against `AzFloat.logBaseP1PrecRound`; as with
`ln_1_plus_x`, the sign of a zero result is not compared. -/
def checkFloatLogBase1PlusX : String → Verdict :=
  checkFloatUnaryArgsWith "log_base_1_plus_x" 1 parseLogBase AzFloat.logBaseP1PrecRound

/-- `Float::log_base_rational_prec[_round][_ref](q, b, p[, rm]) = (r, o)`, against
`AzFloat.logBaseRatPrecRound`. -/
def checkFloatLogBaseRational : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_rational" 1 parseLogBase AzFloat.logBaseRatPrecRound

/-- A single `Float` argument, possibly printed by reference. -/
def parseFloatArg : List String → Option AzFloat
  | [b] => (parseFloat (stripRef b)).map (·.1)
  | _ => none

/-- `Float`'s `log_base_float_base` family and the trait method `log_base` with a `Float` base,
against `AzFloat.logBaseFloatPrecRound`. Malachite gives `log_b 1` the sign of `1 / ln b`, where
Azurite, with no signed zero, gives `0`; the sign of a zero result is not compared. -/
def checkFloatLogBaseFloatBase (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_float_base" 1 parseFloatArg
    (fun x b => AzFloat.logBaseFloatPrecRound x b) line ["log_base"]

/-- `Float`'s `log_base_float_base_1_plus_x` family and the trait method `log_base_1_plus_x` with
a `Float` base, against `AzFloat.logBaseFloatP1PrecRound`; the sign of a zero result is not
compared. -/
def checkFloatLogBaseFloatBase1PlusX (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_float_base_1_plus_x" 1 parseFloatArg
    (fun x b => AzFloat.logBaseFloatP1PrecRound x b) line ["log_base_1_plus_x"]

/-- `Float::log_base_rational_float_base_prec[_round](q, b, p[, rm]) = (r, o)`, against
`AzFloat.logBaseRatFloatPrecRound`. -/
def checkFloatLogBaseRationalFloatBase : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_rational_float_base" 1 parseFloatArg
    AzFloat.logBaseRatFloatPrecRound

/-- A single `Rational` argument, possibly printed by reference. -/
def parseRatArg : List String → Option AzRat
  | [b] => parseAzRat (stripRef b)
  | _ => none

/-- `Float`'s `log_base_rational_base` family and the trait method `log_base` with a `Rational`
base, against `AzFloat.logBaseRatBasePrecRound`; the sign of a zero result is not compared. -/
def checkFloatLogBaseRationalBase (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_rational_base" 1 parseRatArg
    (fun x b => AzFloat.logBaseRatBasePrecRound x b) line ["log_base"]

/-- `Float`'s `log_base_rational_base_1_plus_x` family and the trait method `log_base_1_plus_x`
with a `Rational` base, against `AzFloat.logBaseRatBaseP1PrecRound`; the sign of a zero result is
not compared. -/
def checkFloatLogBaseRationalBase1PlusX (line : String) : Verdict :=
  checkFloatUnaryArgsWith "log_base_rational_base_1_plus_x" 1 parseRatArg
    (fun x b => AzFloat.logBaseRatBaseP1PrecRound x b) line ["log_base_1_plus_x"]

/-- `Float::log_base_rational_rational_base_prec[_round](q, b, p[, rm]) = (r, o)`, against
`AzFloat.logBaseRatRatPrecRound`. -/
def checkFloatLogBaseRationalRationalBase : String → Verdict :=
  checkFloatOfRationalArgsWith "log_base_rational_rational_base" 1 parseRatArg
    AzFloat.logBaseRatRatPrecRound

/-- `x` replaced by an input whose `e^x` (or `e^x - 1`) Malachite rounds identically, for the
`x` of magnitude so large that Azurite, whose exponent is unbounded, cannot compute `e^x` in
practice. For `x ≥ 2^30`, `e^x ≥ e^(2^30) > 2^(2^30)`, so both overflow Malachite's range, and
an overflow depends only on the sign and the rounding mode: `x` becomes `2^30`. For `x ≤ -2^31`,
`e^x ≤ e^(-2^31) < 2^(-2^31)`, far below half of Malachite's smallest positive value, so `e^x`
underflows the same way in every mode: `x` becomes `-2^31`. Every other `x` is unchanged. -/
def expInput (x : AzFloat) : AzFloat :=
  match x with
  | .finite true e _ _ _ =>
    if AzInt.ofInt 31 ≤ e then AzFloat.one <<< (30 : Nat) else x
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then -(AzFloat.one <<< (31 : Nat)) else x
  | _ => x

/-- `AzFloat.expPrecRound` at `expInput x`; see `expInput`. -/
def malachiteExp (x : AzFloat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  AzFloat.expPrecRound (expInput x) p m

/-- `AzFloat.expM1PrecRound` with the same overflow substitution as `expInput`, and, for
`x ≤ -2^31`, `x` replaced by `-(p + 2)`: then `e^x - 1 = -1 + ε` with `0 < ε < 2^(-p-1)`, which
rounds the same way in every mode for every such `ε`, since `-1` and `-(1 - 2^-p)` are the
neighboring `p`-bit values. -/
def malachiteExpM1 (x : AzFloat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  match x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then
      AzFloat.expM1PrecRound (exactFromInteger (-(AzNat.ofNat (p + 2)).toAzInt)) p m
    else AzFloat.expM1PrecRound x p m
  | _ => AzFloat.expM1PrecRound (expInput x) p m

/-- `Float`'s `exp` family, against `AzFloat.expPrecRound` (through `malachiteExp`), in
Malachite's exponent range. -/
def checkFloatExp : String → Verdict := checkFloatUnaryWith "exp" malachiteExp

/-- `Float`'s `exp_x_minus_1` family, against `AzFloat.expM1PrecRound` (through
`malachiteExpM1`); as with `ln_1_plus_x`, the sign of a zero result is not compared. -/
def checkFloatExpXMinus1 : String → Verdict :=
  checkFloatUnaryWith "exp_x_minus_1" malachiteExpM1

/-- `Float::exp_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.expRatPrecRound`. -/
def checkFloatExpRational : String → Verdict :=
  checkFloatOfRational "exp_rational" AzFloat.expRatPrecRound

/-- `Float::exp_x_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.expM1RatPrecRound`. -/
def checkFloatExpXMinus1Rational : String → Verdict :=
  checkFloatOfRational "exp_x_minus_1_rational" AzFloat.expM1RatPrecRound

/-- `Float`'s `lambert_w0` family, against `AzFloat.lambertW0PrecRound`; the sign of a zero result
is not compared. -/
def checkFloatLambertW0 : String → Verdict :=
  checkFloatUnaryWith "lambert_w0" AzFloat.lambertW0PrecRound

/-- `Float`'s `lambert_w_minus_1` family, against `AzFloat.lambertWm1PrecRound`. -/
def checkFloatLambertWMinus1 : String → Verdict :=
  checkFloatUnaryWith "lambert_w_minus_1" AzFloat.lambertWm1PrecRound

/-- `Float::lambert_w0_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.lambertW0RatPrecRound`. -/
def checkFloatLambertW0Rational : String → Verdict :=
  checkFloatOfRational "lambert_w0_rational" AzFloat.lambertW0RatPrecRound

/-- `Float::lambert_w_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.lambertWm1RatPrecRound`. -/
def checkFloatLambertWMinus1Rational : String → Verdict :=
  checkFloatOfRational "lambert_w_minus_1_rational" AzFloat.lambertWm1RatPrecRound

/-- `Float`'s `tree_t0` family, against `AzFloat.treeT0PrecRound`; the sign of a zero result is not
compared. -/
def checkFloatTreeT0 : String → Verdict :=
  checkFloatUnaryWith "tree_t0" AzFloat.treeT0PrecRound

/-- `Float`'s `tree_t_minus_1` family, against `AzFloat.treeTm1PrecRound`. -/
def checkFloatTreeTMinus1 : String → Verdict :=
  checkFloatUnaryWith "tree_t_minus_1" AzFloat.treeTm1PrecRound

/-- `Float::tree_t0_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.treeT0RatPrecRound`. -/
def checkFloatTreeT0Rational : String → Verdict :=
  checkFloatOfRational "tree_t0_rational" AzFloat.treeT0RatPrecRound

/-- `Float::tree_t_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.treeTm1RatPrecRound`. -/
def checkFloatTreeTMinus1Rational : String → Verdict :=
  checkFloatOfRational "tree_t_minus_1_rational" AzFloat.treeTm1RatPrecRound

/-- `Float`'s `gudermannian` family, against `AzFloat.gdPrecRound`; the sign of a zero result is
not compared. -/
def checkFloatGudermannian : String → Verdict :=
  checkFloatUnaryWith "gudermannian" AzFloat.gdPrecRound

/-- `Float::gudermannian_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.gdRatPrecRound`. -/
def checkFloatGudermannianRational : String → Verdict :=
  checkFloatOfRational "gudermannian_rational" AzFloat.gdRatPrecRound

/-- `Float`'s `inverse_gudermannian` family, against `AzFloat.gdInvPrecRound`; the sign of a zero
result is not compared. -/
def checkFloatInverseGudermannian : String → Verdict :=
  checkFloatUnaryWith "inverse_gudermannian" AzFloat.gdInvPrecRound

/-- `Float::inverse_gudermannian_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.gdInvRatPrecRound`. -/
def checkFloatInverseGudermannianRational : String → Verdict :=
  checkFloatOfRational "inverse_gudermannian_rational" AzFloat.gdInvRatPrecRound

/-- `x` replaced by an input whose `ω(x)` Malachite rounds identically, for the very negative `x`
at which Azurite, whose exponent is unbounded, cannot compute `ω(x)` in practice (it is about
`e^x`, and `e^x` for `x` near `-2^(2^30)` needs on the order of `2^30` bits of `ln 2`). For
`x ≤ -2^31`, `0 < ω(x) < e^x ≤ e^(-2^31) < 2^(-2^31)`, far below half of Malachite's smallest
positive value, so `ω(x)` underflows the same way in every mode: `x` becomes `-2^31`. Every other
`x` is unchanged; a large positive `x` needs no substitute, since `ω(x)` is just below `x`. -/
def wrightOmegaInput (x : AzFloat) : AzFloat :=
  match x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then -(AzFloat.one <<< (31 : Nat)) else x
  | _ => x

/-- `wrightOmegaInput` for a rational: `q ≤ -2^31` becomes `-(2^31 + 2^-7)`. -/
def wrightOmegaRatInput (q : AzRat) : AzRat :=
  if q.num ≠ 0 ∧ q.sign = false ∧ 31 ≤ q.floorLogBase2Abs then
    AzRat.ofAzInts (-(AzNat.ofNat (2 ^ (31 + 7) + 1)).toAzInt) (AzNat.ofNat (2 ^ 7)).toAzInt
  else q

/-- `AzFloat.wrightOmegaPrecRound` at `wrightOmegaInput x`; see `wrightOmegaInput`. -/
def malachiteWrightOmega (x : AzFloat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  AzFloat.wrightOmegaPrecRound (wrightOmegaInput x) p m

/-- `AzFloat.wrightOmegaRatPrecRound` at `wrightOmegaRatInput q`. -/
def malachiteWrightOmegaRat (q : AzRat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  AzFloat.wrightOmegaRatPrecRound (wrightOmegaRatInput q) p m

/-- `Float`'s `wright_omega` family, against `AzFloat.wrightOmegaPrecRound` (through
`malachiteWrightOmega`), in Malachite's exponent range. -/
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
def malachitePow2 (x : AzFloat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  AzFloat.pow2PrecRound (expInput x) p m

/-- `AzFloat.pow2M1PrecRound` with the substitutions of `malachiteExpM1`: for `x ≤ -2^31`,
`2^x - 1 = -1 + ε` with `0 < ε < 2^(-p-1)`, as at `x = -(p + 2)`. -/
def malachitePow2M1 (x : AzFloat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  match x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then
      AzFloat.pow2M1PrecRound (exactFromInteger (-(AzNat.ofNat (p + 2)).toAzInt)) p m
    else AzFloat.pow2M1PrecRound x p m
  | _ => AzFloat.pow2M1PrecRound (expInput x) p m

/-- `Float::power_of_2_of_float[_prec][_round][_ref](x, …)`, `Float::power_of_2(x) = r`, and the
assignments, against `AzFloat.pow2PrecRound` (through `malachitePow2`). -/
def checkFloatPowerOf2OfFloat (line : String) : Verdict :=
  checkFloatUnaryArgsWith "power_of_2_of_float" 0 (fun _ => some ()) (fun x _ => malachitePow2 x)
    (assocAsMethod line) ["power_of_2", "power_of_2_assign"]

/-- `Float`'s `power_of_2_x_minus_1` family, against `AzFloat.pow2M1PrecRound` (through
`malachitePow2M1`); as with `ln_1_plus_x`, the sign of a zero result is not compared. -/
def checkFloatPowerOf2XMinus1 : String → Verdict :=
  checkFloatUnaryWith "power_of_2_x_minus_1" malachitePow2M1

/-- `Float::power_of_2_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.pow2RatPrecRound`. -/
def checkFloatPowerOf2Rational : String → Verdict :=
  checkFloatOfRational "power_of_2_rational" AzFloat.pow2RatPrecRound

/-- `Float::power_of_2_x_minus_1_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.pow2M1RatPrecRound`. -/
def checkFloatPowerOf2XMinus1Rational : String → Verdict :=
  checkFloatOfRational "power_of_2_x_minus_1_rational" AzFloat.pow2M1RatPrecRound

/-- The exponent `±(2^k + 2^-7)`. For `u = r^s` with `r` the primitive root of a `u64` base,
`s ≤ 63 < 2^7`, so `u` to this power is irrational, and Azurite computes it by its Ziv loop
rather than by forming the exact power, an integer of billions of bits. -/
def powSubstitute (neg : Bool) (k : Nat) : AzFloat :=
  let v := AzFloat.ofAzRat (AzRat.ofAzInts (AzNat.ofNat (2 ^ (k + 7) + 1)).toAzInt
    (AzNat.ofNat (2 ^ 7)).toAzInt) 64
  if neg then -v else v

/-- `expInput` for `u^x` with `u ≥ 2`: `x ≥ 2^30` becomes `2^30 + 2^-7` (`u^x` overflows) and
`x ≤ -2^31` becomes `-(2^31 + 2^-7)` (`u^x` underflows far below half the smallest positive
value); see `powSubstitute`. -/
def powInput (x : AzFloat) : AzFloat :=
  match x with
  | .finite true e _ _ _ => if AzInt.ofInt 31 ≤ e then powSubstitute false 30 else x
  | .finite false e _ _ _ => if AzInt.ofInt 32 ≤ e then powSubstitute true 31 else x
  | _ => x

/-- `f` at `powInput x`, for `f x p m` a correctly rounded `u^x` with `u ≥ 2`: `u^(2^30) ≥ 2^(2^30)`
overflows and `u^(-2^31) ≤ 2^(-2^31)` underflows far below half the smallest positive value, so
the substitution is exact. -/
def powSubstituted (f : AzFloat → Nat → RoundingMode → AzFloat × Ordering) (x : AzFloat) (p : Nat)
    (m : RoundingMode) : AzFloat × Ordering :=
  f (powInput x) p m

/-- `f` with the substitutions of `malachiteExpM1`, for `f x p m` a correctly rounded `u^x - 1`
with `u ≥ 2`: for `x ≤ -2^31`, `u^x - 1 = -1 + ε` with `0 < ε < 2^(-p-1)`, as at `x = -(p + 2)`. -/
def powM1Substituted (f : AzFloat → Nat → RoundingMode → AzFloat × Ordering) (x : AzFloat)
    (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  match x with
  | .finite false e _ _ _ =>
    if AzInt.ofInt 32 ≤ e then f (exactFromInteger (-(AzNat.ofNat (p + 2)).toAzInt)) p m
    else f x p m
  | _ => f (powInput x) p m

/-- `AzFloat.powBasePrecRound u`, through `powSubstituted` for `u ≥ 2`. -/
def malachitePowBase (u : UInt64) : AzFloat → Nat → RoundingMode → AzFloat × Ordering :=
  if u.toNat < 2 then AzFloat.powBasePrecRound u
  else powSubstituted (AzFloat.powBasePrecRound u)

/-- `AzFloat.powBaseM1PrecRound u`, through `powM1Substituted` for `u ≥ 2`. -/
def malachitePowBaseM1 (u : UInt64) : AzFloat → Nat → RoundingMode → AzFloat × Ordering :=
  if u.toNat < 2 then AzFloat.powBaseM1PrecRound u
  else powM1Substituted (AzFloat.powBaseM1PrecRound u)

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
def powRatSubstituted (f : AzRat → Nat → RoundingMode → AzFloat × Ordering) (q : AzRat) (p : Nat)
    (m : RoundingMode) : AzFloat × Ordering :=
  f (ratExpInput q) p m

/-- `f` with the substitutions of `powM1Substituted`, for `f q p m` a correctly rounded `u^q - 1`
with `u ≥ 2`: `q ≥ 2^30` becomes `2^30 + 2^-7`, and `q ≤ -2^31` becomes `-(p + 2)`. -/
def powM1RatSubstituted (f : AzRat → Nat → RoundingMode → AzFloat × Ordering) (q : AzRat)
    (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  if q.num = 0 then f q p m
  else if !q.sign && 31 ≤ q.floorLogBase2Abs then
    f (AzRat.ofAzInts (-(AzNat.ofNat (p + 2)).toAzInt) (AzNat.ofNat 1).toAzInt) p m
  else f (ratExpInput q) p m

/-- `AzFloat.powBaseRatPrecRound u`, through `powRatSubstituted` for `u ≥ 2`. -/
def malachitePowBaseRat (u : UInt64) : AzRat → Nat → RoundingMode → AzFloat × Ordering :=
  if u.toNat < 2 then AzFloat.powBaseRatPrecRound u
  else powRatSubstituted (AzFloat.powBaseRatPrecRound u)

/-- `AzFloat.powBaseM1RatPrecRound u`, through `powM1RatSubstituted` for `u ≥ 2`. -/
def malachitePowBaseM1Rat (u : UInt64) : AzRat → Nat → RoundingMode → AzFloat × Ordering :=
  if u.toNat < 2 then AzFloat.powBaseM1RatPrecRound u
  else powM1RatSubstituted (AzFloat.powBaseM1RatPrecRound u)

/-- `Float::{name}_prec_round(u, y, p, rm) = (r, o)` and `Float::{name}_prec(u, y, p) = (r, o)`
for a `u64` base `u` and an exponent `y` read by `parseY`, against `f u y p rm`. -/
def checkFloatUnsignedPowWith {α : Type} (name : String) (parseY : String → Option α)
    (f : UInt64 → α → Nat → RoundingMode → AzFloat × Ordering) (line : String) : Verdict := do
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
  checkFloatUnsignedPowWith "unsigned_pow" (fun s => (parseFloat s).map (·.1)) malachitePowBase

/-- `Float::unsigned_pow_rational_prec[_round](u, q, p[, rm])`, against
`AzFloat.powBaseRatPrecRound` (through `malachitePowBaseRat`). -/
def checkFloatUnsignedPowRational : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow_rational" parseAzRat malachitePowBaseRat

/-- `Float::unsigned_pow_unsigned_prec[_round](u, n, p[, rm])`, the integer power `u^n`, against
`AzFloat.powBaseRatPrecRound` at the rational `n` (through `malachitePowBaseRat`). -/
def checkFloatUnsignedPowUnsigned : String → Verdict :=
  checkFloatUnsignedPowWith "unsigned_pow_unsigned" parseAzRat malachitePowBaseRat

/-- `Float::power_of_10_of_float[_prec][_round][_ref](x, …)`, `Float::power_of_10(x) = r`, and the
assignments, against `AzFloat.pow10PrecRound` (through `powSubstituted`). -/
def checkFloatPowerOf10OfFloat (line : String) : Verdict :=
  checkFloatUnaryArgsWith "power_of_10_of_float" 0 (fun _ => some ())
    (fun x _ => powSubstituted AzFloat.pow10PrecRound x) (assocAsMethod line) ["power_of_10", "power_of_10_assign"]

/-- `Float::power_of_10_rational_prec[_round][_ref](q, p[, rm])`, against
`AzFloat.pow10RatPrecRound` (through `powRatSubstituted`). -/
def checkFloatPowerOf10Rational : String → Verdict :=
  checkFloatOfRational "power_of_10_rational" (powRatSubstituted AzFloat.pow10RatPrecRound)

/-- `Float`'s `power_of_10_x_minus_1` family, against `AzFloat.pow10M1PrecRound` (through
`powM1Substituted`); the sign of a zero result is not compared. -/
def checkFloatPowerOf10XMinus1 : String → Verdict :=
  checkFloatUnaryWith "power_of_10_x_minus_1" (powM1Substituted AzFloat.pow10M1PrecRound)

/-- `Float::power_of_10_x_minus_1_rational_prec[_round][_ref](q, p[, rm])`, against
`AzFloat.pow10M1RatPrecRound` (through `powM1RatSubstituted`). -/
def checkFloatPowerOf10XMinus1Rational : String → Verdict :=
  checkFloatOfRational "power_of_10_x_minus_1_rational"
    (powM1RatSubstituted AzFloat.pow10M1RatPrecRound)

/-- The input `powInt` is called at for Malachite's `x^n`. When `n · log₂|x|`, bracketed by
64-bit directed roundings, is at least `2^30`, `x^n` overflows Malachite's range in every mode, as
`(±2^(2^30))^1` does; when it is at most `-2^31`, `x^n` underflows far below half the smallest
positive value, as `(±2^(-2^31))^1` does, the sign being that of `x^n`. Azurite would otherwise
form the exact power `m^|n|` of the significand, of up to `2^63` times its bits. -/
def powIntInput (x : AzFloat) (n : AzInt) : AzFloat × AzInt :=
  match x with
  | .finite s _ _ _ _ =>
    if n = 0 then (x, n)
    else
      let a := AzFloat.abs x
      let nf := exactFromInteger n
      let (l₁, l₂) := ((AzFloat.log2PrecRound a 64 .Floor).1, (AzFloat.log2PrecRound a 64 .Ceiling).1)
      let (l₁, l₂) := if n.sign then (l₁, l₂) else (l₂, l₁)
      let lo := (AzFloat.mulPrecRound nf l₁ 64 .Floor).1
      let hi := (AzFloat.mulPrecRound nf l₂ 64 .Ceiling).1
      let neg := !s && n.abs.isOdd
      let sub (e : AzInt) : AzFloat × AzInt :=
        (if neg then -(AzFloat.powerOf2 e) else AzFloat.powerOf2 e, 1)
      if AzFloat.ge lo (AzFloat.powerOf2 30) then sub (AzInt.ofInt (2 ^ 30))
      else if AzFloat.le hi (-(AzFloat.powerOf2 31)) then sub (AzInt.ofInt (-(2 ^ 31)))
      else (x, n)
  | _ => (x, n)

/-- `AzFloat.powIntPrecRound` at `powIntInput x n`; `negZero` marks Malachite's `-0.0`, whose
negative odd powers are `-∞` where Azurite, with no signed zero, gives `+∞`. Malachite follows
MPFR's `NaN^0 = 1`, where Azurite's `NaN` propagates, so `NaN^0` is computed as `1^0`. -/
def malachitePowInt (negZero : Bool) (x : AzFloat) (n : AzInt) (p : Nat) (m : RoundingMode) :
    AzFloat × Ordering :=
  let x := if (x matches .nan) && n = 0 then AzFloat.one else x
  let (x', n') := powIntInput x n
  let r := AzFloat.powIntPrecRound x' n' p m
  if negZero && !n.sign && n.abs.isOdd then (-r.1, r.2) else r

/-- `Float`'s `{name}` family (`pow_integer`, `pow_s`, or `pow_u`, all printed as `pow` without
tags), against `AzFloat.powIntPrecRound` (through `malachitePowInt`). -/
def checkFloatPowIntWith (name : String) (line : String) : Verdict :=
  let negZero := line.startsWith "(-0x0.0)." || line.startsWith "x := -0x0.0;"
  checkFloatUnaryArgsWith name 1 (fun | [k] => parseAzInt k | _ => none)
    (malachitePowInt negZero) line ["pow"]

/-- `Float`'s `pow_integer` family, against `AzFloat.powIntPrecRound`. -/
def checkFloatPowInteger : String → Verdict := checkFloatPowIntWith "pow_integer"

/-- `Float`'s `pow_s` family (an `i64` exponent), against `AzFloat.powIntPrecRound`. -/
def checkFloatPowS : String → Verdict := checkFloatPowIntWith "pow_s"

/-- `Float`'s `pow_u` family (a `u64` exponent), against `AzFloat.powIntPrecRound`. -/
def checkFloatPowU : String → Verdict := checkFloatPowIntWith "pow_u"

/-- `Float`'s `cbrt` family, against `AzFloat.cbrtPrecRound`. -/
def checkFloatCbrt : String → Verdict := checkFloatUnaryWith "cbrt" AzFloat.cbrtPrecRound

/-- `Float::cbrt_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cbrtRatPrecRound`. -/
def checkFloatCbrtRational : String → Verdict :=
  checkFloatOfRational "cbrt_rational" AzFloat.cbrtRatPrecRound

/-- The product of the intervals `[a₁, a₂]` and `[b₁, b₂]`, widened outward at 64 bits. -/
def intervalMul (a₁ a₂ b₁ b₂ : AzFloat) : AzFloat × AzFloat :=
  let ps := [(a₁, b₁), (a₁, b₂), (a₂, b₁), (a₂, b₂)]
  let lows := ps.map fun (a, b) => (AzFloat.mulPrecRound a b 64 .Floor).1
  let highs := ps.map fun (a, b) => (AzFloat.mulPrecRound a b 64 .Ceiling).1
  (lows.foldl AzFloat.minOf (lows.headD AzFloat.zero),
    highs.foldl AzFloat.maxOf (highs.headD AzFloat.zero))

/-- The substitute for a power `b^y` known, by the bracket `[lo, hi]` of `y log₂|b|`, to overflow
(`lo ≥ 2^30`) or to underflow far below half the smallest positive value (`hi ≤ -2^31`) in every
mode: `±2^(2^30)` or `±2^(-2^31)` (raised to the power `1`), with the sign `neg` of `b^y`, which
Malachite rounds identically. -/
def hugePowSubstitute (neg : Bool) (lo hi : AzFloat) : Option AzFloat :=
  let sub (e : AzInt) := if neg then -(AzFloat.powerOf2 e) else AzFloat.powerOf2 e
  if AzFloat.ge lo (AzFloat.powerOf2 30) then some (sub (AzInt.ofInt (2 ^ 30)))
  else if AzFloat.le hi (-(AzFloat.powerOf2 31)) then some (sub (AzInt.ofInt (-(2 ^ 31))))
  else none

/-- The 64-bit bracket of `log₂|x|` for a finite nonzero float `x`. -/
def log2AbsBracket (x : AzFloat) : AzFloat × AzFloat :=
  let a := AzFloat.abs x
  ((AzFloat.log2PrecRound a 64 .Floor).1, (AzFloat.log2PrecRound a 64 .Ceiling).1)

/-- The 64-bit bracket of `log₂|q|` for a nonzero rational `q`. -/
def log2AbsRatBracket (q : AzRat) : AzFloat × AzFloat :=
  let a := if q.sign then q else -q
  ((AzFloat.log2RatPrecRound a 64 .Floor).1, (AzFloat.log2RatPrecRound a 64 .Ceiling).1)

/-- The 64-bit bracket of a rational. -/
def ratBracket (q : AzRat) : AzFloat × AzFloat :=
  ((AzFloat.ofAzRatRound q 64 .Floor).1, (AzFloat.ofAzRatRound q 64 .Ceiling).1)

/-- Whether a float is an odd integer. -/
def isOddIntegerFloat (y : AzFloat) : Bool :=
  match y with
  | .finite _ e _ m _ =>
    -- `y = ±m' 2^t` with `m'` the odd part of the significand: odd exactly when `t = 0`
    e - (AzNat.ofNat m.size).toAzInt + (AzNat.ofNat (m.trailingZeros.getD 0)).toAzInt = 0
  | _ => false

/-- Whether a rational is an odd integer. -/
def isOddIntegerRat (q : AzRat) : Bool := decide (q.den = 1) && q.num.isOdd

/-- A finite nonzero `b` with bracket `[l₁, l₂]` of `log₂|b|`, raised to an exponent with bracket
`[y₁, y₂]`: the overflow or underflow substitute, if the power is certain to be one. -/
def hugePowOf (neg : Bool) (l : AzFloat × AzFloat) (y : AzFloat × AzFloat) : Option AzFloat :=
  let (lo, hi) := intervalMul l.1 l.2 y.1 y.2
  hugePowSubstitute neg lo hi

/-- `AzFloat.powPrecRound` for Malachite's `x^y`, with `hugePowOf` for a finite nonzero `x` and
`y`; `negZero` marks Malachite's `-0.0`, whose negative odd integer powers are `-∞` where Azurite,
with no signed zero, gives `+∞`. -/
def malachitePow (negZero : Bool) (x y : AzFloat) (p : Nat) (m : RoundingMode) :
    AzFloat × Ordering :=
  if x.isZero then
    let r := AzFloat.powPrecRound x y p m
    if negZero && AzFloat.lt y AzFloat.zero && isOddIntegerFloat y then (-r.1, r.2) else r
  else if x.isFinite && y.isFinite && !y.isZero && !(AzFloat.lt x AzFloat.zero && !AzFloat.isInteger y)
  then
    match hugePowOf (AzFloat.lt x AzFloat.zero && isOddIntegerFloat y) (log2AbsBracket x) (y, y) with
    | some s => AzFloat.powPrecRound s AzFloat.one p m
    | none => AzFloat.powPrecRound x y p m
  else AzFloat.powPrecRound x y p m

/-- `AzFloat.powRatPrecRound` for Malachite's `x^q`, with the substitutions of `malachitePow`. -/
def malachitePowRat (negZero : Bool) (x : AzFloat) (q : AzRat) (p : Nat) (m : RoundingMode) :
    AzFloat × Ordering :=
  if x.isZero then
    let r := AzFloat.powRatPrecRound x q p m
    if negZero && !q.sign && isOddIntegerRat q then (-r.1, r.2) else r
  else if x.isFinite && decide (q.num ≠ 0) && !(AzFloat.lt x AzFloat.zero && decide (q.den ≠ 1)) then
    match hugePowOf (AzFloat.lt x AzFloat.zero && isOddIntegerRat q) (log2AbsBracket x)
        (ratBracket q) with
    | some s => AzFloat.powPrecRound s AzFloat.one p m
    | none => AzFloat.powRatPrecRound x q p m
  else AzFloat.powRatPrecRound x q p m

/-- `AzFloat.ratPowPrecRound` for Malachite's `q^y`, with the substitutions of `malachitePow`. -/
def malachiteRatPow (q : AzRat) (y : AzFloat) (p : Nat) (m : RoundingMode) :
    AzFloat × Ordering :=
  if decide (q.num ≠ 0) && y.isFinite && !y.isZero && !(!q.sign && !AzFloat.isInteger y) then
    match hugePowOf (!q.sign && isOddIntegerFloat y) (log2AbsRatBracket q) (y, y) with
    | some s => AzFloat.powPrecRound s AzFloat.one p m
    | none => AzFloat.ratPowPrecRound q y p m
  else AzFloat.ratPowPrecRound q y p m

/-- `AzFloat.ratPowRatPrecRound` for Malachite's `q^r`, with the substitutions of `malachitePow`. -/
def malachiteRatPowRat (q r : AzRat) (p : Nat) (m : RoundingMode) : AzFloat × Ordering :=
  if decide (q.num ≠ 0) && decide (r.num ≠ 0) && !(!q.sign && decide (r.den ≠ 1)) then
    match hugePowOf (!q.sign && isOddIntegerRat r) (log2AbsRatBracket q) (ratBracket r) with
    | some s => AzFloat.powPrecRound s AzFloat.one p m
    | none => AzFloat.ratPowRatPrecRound q r p m
  else AzFloat.ratPowRatPrecRound q r p m

/-- Whether a demo line's receiver (or first argument) is `-0.0`. -/
def lineNegZero (line : String) : Bool :=
  ["(", "x := ", "pow("].any fun pre =>
    line.startsWith s!"{pre}-0x0.0" || line.startsWith s!"{pre}&-0x0.0"

/-- `Float`'s `pow` family (`pow(x, y) = r`, `(x).pow[_prec][_round][…](y, …)`, and the
assignments), against `AzFloat.powPrecRound` (through `malachitePow`); the precision defaults to
the larger of the two. -/
def checkFloatPow (line : String) : Verdict :=
  checkFloatAgmWith "pow" (fun s => (parseFloat s).map (·.1)) AzFloat.combinedPrecision
    (malachitePow (lineNegZero line)) (plain := "pow") line

/-- `Float`'s `pow_rational` family and `pow` with a `Rational`, against `AzFloat.powRatPrecRound`
(through `malachitePowRat`); the precision defaults to `x`'s. -/
def checkFloatPowRational (line : String) : Verdict :=
  checkFloatUnaryArgsWith "pow_rational" 1 (fun | [q] => parseAzRat (stripRef q) | _ => none)
    (malachitePowRat (lineNegZero line)) line ["pow"]

/-- `Float::rational_pow_prec[_round][_ref](q, y, p[, rm])`, against `AzFloat.ratPowPrecRound`
(through `malachiteRatPow`). -/
def checkFloatRationalPow : String → Verdict :=
  checkFloatOfRationalArgsWith "rational_pow" 1
    (fun | [y] => (parseFloat (stripRef y)).map (·.1) | _ => none) malachiteRatPow

/-- `Float::rational_pow_rational_prec[_round][_ref](q, r, p[, rm])`, against
`AzFloat.ratPowRatPrecRound` (through `malachiteRatPowRat`). -/
def checkFloatRationalPowRational : String → Verdict :=
  checkFloatOfRationalArgsWith "rational_pow_rational" 1
    (fun | [r] => parseAzRat (stripRef r) | _ => none) malachiteRatPowRat

/-- `Float`'s `cos` family, against `AzFloat.cosPrecRound`. -/
def checkFloatCos : String → Verdict := checkFloatUnaryWith "cos" AzFloat.cosPrecRound

/-- `Float::cos_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cosRatPrecRound`. -/
def checkFloatCosRational : String → Verdict :=
  checkFloatOfRational "cos_rational" AzFloat.cosRatPrecRound

/-- `Float`'s `cos_with_period` family (`(x).cos_with_period[…](u, …)`), against
`AzFloat.cosWithPeriodPrecRound`. -/
def checkFloatCosWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "cos_with_period" 1 parseLogBase
    (fun x u => AzFloat.cosWithPeriodPrecRound x u)

/-- `Float::cos_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.cosRatWithPeriodPrecRound`. -/
def checkFloatCosWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "cos_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.cosRatWithPeriodPrecRound q u)

/-- `Float`'s `cos_pi` family, against `AzFloat.cosPiPrecRound`. -/
def checkFloatCosPi : String → Verdict := checkFloatUnaryWith "cos_pi" AzFloat.cosPiPrecRound

/-- `Float::cos_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.cosPiRatPrecRound`. -/
def checkFloatCosPiRational : String → Verdict :=
  checkFloatOfRational "cos_pi_rational" AzFloat.cosPiRatPrecRound

/-- `Float`'s `sin` family, against `AzFloat.sinPrecRound`. -/
def checkFloatSin : String → Verdict := checkFloatUnaryWith "sin" AzFloat.sinPrecRound

/-- `Float::sin_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sinRatPrecRound`. -/
def checkFloatSinRational : String → Verdict :=
  checkFloatOfRational "sin_rational" AzFloat.sinRatPrecRound

/-- `Float`'s `sin_with_period` family (`(x).sin_with_period[…](u, …)`), against
`AzFloat.sinWithPeriodPrecRound`. -/
def checkFloatSinWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "sin_with_period" 1 parseLogBase
    (fun x u => AzFloat.sinWithPeriodPrecRound x u)

/-- `Float::sin_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.sinRatWithPeriodPrecRound`. -/
def checkFloatSinWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "sin_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.sinRatWithPeriodPrecRound q u)

/-- `Float`'s `sin_pi` family, against `AzFloat.sinPiPrecRound`. -/
def checkFloatSinPi : String → Verdict := checkFloatUnaryWith "sin_pi" AzFloat.sinPiPrecRound

/-- `Float::sin_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.sinPiRatPrecRound`. -/
def checkFloatSinPiRational : String → Verdict :=
  checkFloatOfRational "sin_pi_rational" AzFloat.sinPiRatPrecRound

/-- `Float`'s `sin_cos` family, against `AzFloat.sinCosPrecRound`. -/
def checkFloatSinCos : String → Verdict := checkFloatUnaryWith₂ "sin_cos" AzFloat.sinCosPrecRound

/-- `Float::sin_cos_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sinCosRatPrecRound`.
-/
def checkFloatSinCosRational : String → Verdict :=
  checkFloatOfRational₂ "sin_cos_rational" AzFloat.sinCosRatPrecRound

/-- `Float`'s `sin_cos_with_period` family (`(x).sin_cos_with_period[…](u, …)`), against
`AzFloat.sinCosWithPeriodPrecRound`. -/
def checkFloatSinCosWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith₂ "sin_cos_with_period" 1 parseLogBase
    (fun x u => AzFloat.sinCosWithPeriodPrecRound x u)

/-- `Float::sin_cos_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.sinCosRatWithPeriodPrecRound`. -/
def checkFloatSinCosWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith₂ "sin_cos_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.sinCosRatWithPeriodPrecRound q u)

/-- `Float`'s `sin_cos_pi` family, against `AzFloat.sinCosPiPrecRound`. -/
def checkFloatSinCosPi : String → Verdict :=
  checkFloatUnaryWith₂ "sin_cos_pi" AzFloat.sinCosPiPrecRound

/-- `Float::sin_cos_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.sinCosPiRatPrecRound`.
-/
def checkFloatSinCosPiRational : String → Verdict :=
  checkFloatOfRational₂ "sin_cos_pi_rational" AzFloat.sinCosPiRatPrecRound

/-- `Float`'s `tan` family, against `AzFloat.tanPrecRound`. -/
def checkFloatTan : String → Verdict := checkFloatUnaryWith "tan" AzFloat.tanPrecRound

/-- `Float::tan_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.tanRatPrecRound`. -/
def checkFloatTanRational : String → Verdict :=
  checkFloatOfRational "tan_rational" AzFloat.tanRatPrecRound

/-- `Float`'s `tan_with_period` family (`(x).tan_with_period[…](u, …)`), against
`AzFloat.tanWithPeriodPrecRound`. -/
def checkFloatTanWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "tan_with_period" 1 parseLogBase
    (fun x u => AzFloat.tanWithPeriodPrecRound x u)

/-- `Float::tan_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.tanRatWithPeriodPrecRound`. -/
def checkFloatTanWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "tan_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.tanRatWithPeriodPrecRound q u)

/-- `Float`'s `tan_pi` family, against `AzFloat.tanPiPrecRound`. -/
def checkFloatTanPi : String → Verdict := checkFloatUnaryWith "tan_pi" AzFloat.tanPiPrecRound

/-- `Float::tan_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.tanPiRatPrecRound`. -/
def checkFloatTanPiRational : String → Verdict :=
  checkFloatOfRational "tan_pi_rational" AzFloat.tanPiRatPrecRound

/-- `Float`'s `sec` family, against `AzFloat.secPrecRound`. -/
def checkFloatSec : String → Verdict := checkFloatUnaryWith "sec" AzFloat.secPrecRound

/-- `Float::sec_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.secRatPrecRound`. -/
def checkFloatSecRational : String → Verdict :=
  checkFloatOfRational "sec_rational" AzFloat.secRatPrecRound

/-- `Float`'s `sec_with_period` family (`(x).sec_with_period[…](u, …)`), against
`AzFloat.secWithPeriodPrecRound`. -/
def checkFloatSecWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "sec_with_period" 1 parseLogBase
    (fun x u => AzFloat.secWithPeriodPrecRound x u)

/-- `Float::sec_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.secRatWithPeriodPrecRound`. -/
def checkFloatSecWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "sec_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.secRatWithPeriodPrecRound q u)

/-- `Float`'s `sec_pi` family, against `AzFloat.secPiPrecRound`. -/
def checkFloatSecPi : String → Verdict := checkFloatUnaryWith "sec_pi" AzFloat.secPiPrecRound

/-- `Float::sec_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.secPiRatPrecRound`. -/
def checkFloatSecPiRational : String → Verdict :=
  checkFloatOfRational "sec_pi_rational" AzFloat.secPiRatPrecRound

/-- Whether a unary line's argument is Malachite's `-0.0`, printed by value, by reference, or in an
assignment. -/
def negativeZeroArgument (line : String) : Bool :=
  line.startsWith "(-0x0.0)." || line.startsWith "(&-0x0.0)." || line.startsWith "x := -0x0.0;"

/-- Malachite's cosecant and cotangent of `-0.0` are `-∞`, the reciprocal of the sine's `-0.0`,
where Azurite, with no signed zero, gives `+∞`; `negZero` marks such an argument, and negates
Azurite's infinity. -/
def negativeZeroPole (negZero : Bool) (r : AzFloat × Ordering) : AzFloat × Ordering :=
  if negZero && r.1 matches .infinity _ then (-r.1, r.2) else r

/-- `Float`'s `gamma` family, against `AzFloat.gammaPrecRound`.  Malachite, following MPFR, gives
`Γ(-0.0) = -∞`, where Azurite, with no signed zero, gives `+∞`; a `-0.0` argument negates
Azurite's infinity. -/
def checkFloatGamma (line : String) : Verdict :=
  checkFloatUnaryWith "gamma"
    (fun x p m =>
      if negativeZeroArgument line then (-(AzFloat.gammaPrecRound x p m).1, .eq)
      else AzFloat.gammaPrecRound x p m) line

/-- `Float::gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.gammaRatPrecRound`. -/
def checkFloatGammaRational : String → Verdict :=
  checkFloatOfRational "gamma_rational" AzFloat.gammaRatPrecRound

/-- `Float`'s `reciprocal_gamma` family, against `AzFloat.reciprocalGammaPrecRound`; the sign of a
zero result is not compared. -/
def checkFloatReciprocalGamma : String → Verdict :=
  checkFloatUnaryWith "reciprocal_gamma" AzFloat.reciprocalGammaPrecRound

/-- `Float::reciprocal_gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.reciprocalGammaRatPrecRound`. -/
def checkFloatReciprocalGammaRational : String → Verdict :=
  checkFloatOfRational "reciprocal_gamma_rational" AzFloat.reciprocalGammaRatPrecRound

/-- `Float`'s `ln_gamma` family, against `AzFloat.lnGammaPrecRound`. -/
def checkFloatLnGamma : String → Verdict :=
  checkFloatUnaryWith "ln_gamma" AzFloat.lnGammaPrecRound

/-- `Float::ln_gamma_rational_prec[_round][_ref](q, p[, rm]) = (r, o)`, against
`AzFloat.lnGammaRatPrecRound`. -/
def checkFloatLnGammaRational : String → Verdict :=
  checkFloatOfRational "ln_gamma_rational" AzFloat.lnGammaRatPrecRound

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
def expectSignedResult (method : String) (computed : AzFloat × Ordering) (sign : Bool)
    (res : String) : Verdict := do
  let (res, printedSign) ← splitSignedResult method res
  if printedSign != sign then
    disagree s!"{method}: Azurite computed the sign {sign}, Malachite printed {printedSign}"
  if isWrapped res '(' ')' then expectFloatPair method computed (← parseFloatPair res)
  else expectFloat method computed.1 (← expect "r" (parseFloat res))

/-- `Float`'s `ln_abs_gamma` family, `(x).ln_abs_gamma[…](…) = (r, sign, o)` (or `(r, sign)`),
against `AzFloat.lnAbsGammaPrecRound`, and its assignments
`x := x; x.ln_abs_gamma[…]_assign(…) = sign; x = r` (or with `= (sign, o)`).  The sign is `true`
where the gamma function has none, except that Malachite, following MPFR, takes `Γ(-0.0) = -∞`,
and so gives `false` at `-0.0`. -/
def checkFloatLnAbsGamma (line : String) : Verdict := do
  let (method, x, _, p, rm, res, _) ←
    readFloatUnaryLine "ln_abs_gamma" 0 (fun _ => some ()) line
  let computed ← roundedResult method (fun m => (AzFloat.lnAbsGammaPrecRound x.1 p m).1) rm
  let sign := !negativeZeroArgument line && (AzFloat.isInteger x.1 || AzFloat.gammaSign x.1)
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
  let computed ← roundedResult method (fun m => (AzFloat.lnAbsGammaRatPrecRound q p m).1) rm
  expectSignedResult method computed (AzFloat.gammaRatSign q) res

/-- `Float`'s `csc` family, against `AzFloat.cscPrecRound` (through `negativeZeroPole`). -/
def checkFloatCsc (line : String) : Verdict :=
  checkFloatUnaryWith "csc"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.cscPrecRound x p m)) line

/-- `Float::csc_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cscRatPrecRound`. -/
def checkFloatCscRational : String → Verdict :=
  checkFloatOfRational "csc_rational" AzFloat.cscRatPrecRound

/-- `Float`'s `csc_with_period` family (`(x).csc_with_period[…](u, …)`), against
`AzFloat.cscWithPeriodPrecRound` (through `negativeZeroPole`). -/
def checkFloatCscWithPeriod (line : String) : Verdict :=
  checkFloatUnaryArgsWith "csc_with_period" 1 parseLogBase
    (fun x u p m =>
      negativeZeroPole (negativeZeroArgument line) (AzFloat.cscWithPeriodPrecRound x u p m)) line

/-- `Float::csc_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.cscRatWithPeriodPrecRound`. -/
def checkFloatCscWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "csc_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.cscRatWithPeriodPrecRound q u)

/-- `Float`'s `csc_pi` family, against `AzFloat.cscPiPrecRound` (through `negativeZeroPole`). -/
def checkFloatCscPi (line : String) : Verdict :=
  checkFloatUnaryWith "csc_pi"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.cscPiPrecRound x p m)) line

/-- `Float::csc_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.cscPiRatPrecRound`. -/
def checkFloatCscPiRational : String → Verdict :=
  checkFloatOfRational "csc_pi_rational" AzFloat.cscPiRatPrecRound

/-- `Float`'s `cot` family, against `AzFloat.cotPrecRound` (through `negativeZeroPole`). -/
def checkFloatCot (line : String) : Verdict :=
  checkFloatUnaryWith "cot"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.cotPrecRound x p m)) line

/-- `Float::cot_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cotRatPrecRound`. -/
def checkFloatCotRational : String → Verdict :=
  checkFloatOfRational "cot_rational" AzFloat.cotRatPrecRound

/-- `Float`'s `cot_with_period` family (`(x).cot_with_period[…](u, …)`), against
`AzFloat.cotWithPeriodPrecRound` (through `negativeZeroPole`). -/
def checkFloatCotWithPeriod (line : String) : Verdict :=
  checkFloatUnaryArgsWith "cot_with_period" 1 parseLogBase
    (fun x u p m =>
      negativeZeroPole (negativeZeroArgument line) (AzFloat.cotWithPeriodPrecRound x u p m)) line

/-- `Float::cot_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.cotRatWithPeriodPrecRound`. -/
def checkFloatCotWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "cot_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.cotRatWithPeriodPrecRound q u)

/-- `Float`'s `cot_pi` family, against `AzFloat.cotPiPrecRound` (through `negativeZeroPole`). -/
def checkFloatCotPi (line : String) : Verdict :=
  checkFloatUnaryWith "cot_pi"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.cotPiPrecRound x p m)) line

/-- `Float::cot_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.cotPiRatPrecRound`. -/
def checkFloatCotPiRational : String → Verdict :=
  checkFloatOfRational "cot_pi_rational" AzFloat.cotPiRatPrecRound

/-- `Float`'s `atan` family, against `AzFloat.atanPrecRound`. -/
def checkFloatAtan : String → Verdict := checkFloatUnaryWith "atan" AzFloat.atanPrecRound

/-- `Float::atan_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.atanRatPrecRound`. -/
def checkFloatAtanRational : String → Verdict :=
  checkFloatOfRational "atan_rational" AzFloat.atanRatPrecRound

/-- `Float`'s `atan_with_period` family (`(x).atan_with_period[…](u, …)`), against
`AzFloat.atanWithPeriodPrecRound`. -/
def checkFloatAtanWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "atan_with_period" 1 parseLogBase
    (fun x u => AzFloat.atanWithPeriodPrecRound x u)

/-- `Float::atan_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.atanRatWithPeriodPrecRound`. -/
def checkFloatAtanWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.atanRatWithPeriodPrecRound q u)

/-- `Float`'s `atan_pi` family, against `AzFloat.atanPiPrecRound`. -/
def checkFloatAtanPi : String → Verdict := checkFloatUnaryWith "atan_pi" AzFloat.atanPiPrecRound

/-- `Float::atan_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.atanPiRatPrecRound`. -/
def checkFloatAtanPiRational : String → Verdict :=
  checkFloatOfRational "atan_pi_rational" AzFloat.atanPiRatPrecRound

/-- An `atan2` function `f y x p m` at Malachite's arguments, `y` with its negative-zero flag `yNeg`
and `x` as printed. Malachite follows IEEE 754 for signed zeros: `atan2(±0, x)` is `±0` for `x`
positive or `+0` and `±π` for `x` negative or `-0`, where Azurite, with no signed zero, reads every
zero as `+0`. So for a zero `y`, a `-0` `x` is replaced by `-1`, which has the same angle, and for
`y = -0` the result is negated (computed in the negated mode); any other argument has the same
value on both sides. -/
def malachiteAtan2 (f : AzFloat → AzFloat → Nat → RoundingMode → AzFloat × Ordering)
    (yNeg : Bool) (y : AzFloat) (x : AzFloat × Bool) (p : Nat) (m : RoundingMode) :
    AzFloat × Ordering :=
  if y matches .zero then
    let x' := if x.2 then -AzFloat.one else x.1
    if yNeg then
      let r := f .zero x' p (-m)
      (-r.1, r.2.swap)
    else f .zero x' p m
  else f y x.1 p m

/-- The precision of Malachite's `atan2` without a precision: the larger of the arguments'. -/
def atan2Precision (y : AzFloat) (x : AzFloat × Bool) : Nat := combined y x.1

/-- `Float`'s `atan2` family, `(y).atan2[…](x, …)`, against `AzFloat.atan2PrecRound` (through
`malachiteAtan2`). -/
def checkFloatAtan2 (line : String) : Verdict :=
  checkFloatUnaryArgsWith "atan2" 1 (fun | [x] => parseFloat (stripRef x) | _ => none)
    (malachiteAtan2 AzFloat.atan2PrecRound (negativeZeroArgument line)) line []
    (some atan2Precision)

/-- `Float::atan2_rational_prec[_round][_ref](y, x, p[, rm])`, against
`AzFloat.atan2RatPrecRound`. -/
def checkFloatAtan2Rational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan2_rational" 1 (fun | [x] => parseAzRat (stripRef x) | _ => none)
    AzFloat.atan2RatPrecRound

/-- `x` and the period `u` of an `atan2_with_period` line. -/
def parseAtan2Period (parseX : String → Option α) : List String → Option (α × UInt64)
  | [x, u] => do pure ((← parseX (stripRef x)), (← parseLogBase [u]))
  | _ => none

/-- `Float`'s `atan2_with_period` family, `(y).atan2_with_period[…](x, u, …)`, against
`AzFloat.atan2WithPeriodPrecRound` (through `malachiteAtan2`). -/
def checkFloatAtan2WithPeriod (line : String) : Verdict :=
  checkFloatUnaryArgsWith "atan2_with_period" 2 (parseAtan2Period parseFloat)
    (fun y xu => malachiteAtan2 (fun y x => AzFloat.atan2WithPeriodPrecRound y x xu.2)
      (negativeZeroArgument line) y xu.1) line [] (some fun y xu => atan2Precision y xu.1)

/-- `Float::atan2_with_period_rational_prec[_round][_ref](y, x, u, p[, rm])`, against
`AzFloat.atan2RatWithPeriodPrecRound`. -/
def checkFloatAtan2WithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan2_with_period_rational" 2 (parseAtan2Period parseAzRat)
    (fun y xu => AzFloat.atan2RatWithPeriodPrecRound y xu.1 xu.2)

/-- `Float`'s `atan2_pi` family, `(y).atan2_pi[…](x, …)`, against `AzFloat.atan2PiPrecRound`
(through `malachiteAtan2`). -/
def checkFloatAtan2Pi (line : String) : Verdict :=
  checkFloatUnaryArgsWith "atan2_pi" 1 (fun | [x] => parseFloat (stripRef x) | _ => none)
    (malachiteAtan2 AzFloat.atan2PiPrecRound (negativeZeroArgument line)) line []
    (some atan2Precision)

/-- `Float::atan2_pi_rational_prec[_round][_ref](y, x, p[, rm])`, against
`AzFloat.atan2PiRatPrecRound`. -/
def checkFloatAtan2PiRational : String → Verdict :=
  checkFloatOfRationalArgsWith "atan2_pi_rational" 1
    (fun | [x] => parseAzRat (stripRef x) | _ => none) AzFloat.atan2PiRatPrecRound

/-- `Float`'s `asin` family, against `AzFloat.asinPrecRound`. -/
def checkFloatAsin : String → Verdict := checkFloatUnaryWith "asin" AzFloat.asinPrecRound

/-- `Float::asin_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asinRatPrecRound`. -/
def checkFloatAsinRational : String → Verdict :=
  checkFloatOfRational "asin_rational" AzFloat.asinRatPrecRound

/-- `Float`'s `asin_with_period` family (`(x).asin_with_period[…](u, …)`), against
`AzFloat.asinWithPeriodPrecRound`. -/
def checkFloatAsinWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "asin_with_period" 1 parseLogBase
    (fun x u => AzFloat.asinWithPeriodPrecRound x u)

/-- `Float::asin_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.asinRatWithPeriodPrecRound`. -/
def checkFloatAsinWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "asin_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.asinRatWithPeriodPrecRound q u)

/-- `Float`'s `asin_pi` family, against `AzFloat.asinPiPrecRound`. -/
def checkFloatAsinPi : String → Verdict := checkFloatUnaryWith "asin_pi" AzFloat.asinPiPrecRound

/-- `Float::asin_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.asinPiRatPrecRound`. -/
def checkFloatAsinPiRational : String → Verdict :=
  checkFloatOfRational "asin_pi_rational" AzFloat.asinPiRatPrecRound

/-- `Float`'s `acos` family, against `AzFloat.acosPrecRound`. -/
def checkFloatAcos : String → Verdict := checkFloatUnaryWith "acos" AzFloat.acosPrecRound

/-- `Float::acos_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acosRatPrecRound`. -/
def checkFloatAcosRational : String → Verdict :=
  checkFloatOfRational "acos_rational" AzFloat.acosRatPrecRound

/-- `Float`'s `acos_with_period` family (`(x).acos_with_period[…](u, …)`), against
`AzFloat.acosWithPeriodPrecRound`. -/
def checkFloatAcosWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "acos_with_period" 1 parseLogBase
    (fun x u => AzFloat.acosWithPeriodPrecRound x u)

/-- `Float::acos_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.acosRatWithPeriodPrecRound`. -/
def checkFloatAcosWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "acos_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.acosRatWithPeriodPrecRound q u)

/-- `Float`'s `acos_pi` family, against `AzFloat.acosPiPrecRound`. -/
def checkFloatAcosPi : String → Verdict := checkFloatUnaryWith "acos_pi" AzFloat.acosPiPrecRound

/-- `Float::acos_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.acosPiRatPrecRound`. -/
def checkFloatAcosPiRational : String → Verdict :=
  checkFloatOfRational "acos_pi_rational" AzFloat.acosPiRatPrecRound

/-- `Float`'s `asec` family, against `AzFloat.asecPrecRound`. -/
def checkFloatAsec : String → Verdict := checkFloatUnaryWith "asec" AzFloat.asecPrecRound

/-- `Float::asec_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asecRatPrecRound`. -/
def checkFloatAsecRational : String → Verdict :=
  checkFloatOfRational "asec_rational" AzFloat.asecRatPrecRound

/-- `Float`'s `asec_with_period` family (`(x).asec_with_period[…](u, …)`), against
`AzFloat.asecWithPeriodPrecRound`. -/
def checkFloatAsecWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "asec_with_period" 1 parseLogBase
    (fun x u => AzFloat.asecWithPeriodPrecRound x u)

/-- `Float::asec_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.asecRatWithPeriodPrecRound`. -/
def checkFloatAsecWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "asec_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.asecRatWithPeriodPrecRound q u)

/-- `Float`'s `asec_pi` family, against `AzFloat.asecPiPrecRound`. -/
def checkFloatAsecPi : String → Verdict := checkFloatUnaryWith "asec_pi" AzFloat.asecPiPrecRound

/-- `Float::asec_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.asecPiRatPrecRound`. -/
def checkFloatAsecPiRational : String → Verdict :=
  checkFloatOfRational "asec_pi_rational" AzFloat.asecPiRatPrecRound

/-- `Float`'s `acsc` family, against `AzFloat.acscPrecRound`. -/
def checkFloatAcsc : String → Verdict := checkFloatUnaryWith "acsc" AzFloat.acscPrecRound

/-- `Float::acsc_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acscRatPrecRound`. -/
def checkFloatAcscRational : String → Verdict :=
  checkFloatOfRational "acsc_rational" AzFloat.acscRatPrecRound

/-- `Float`'s `acsc_with_period` family (`(x).acsc_with_period[…](u, …)`), against
`AzFloat.acscWithPeriodPrecRound`. -/
def checkFloatAcscWithPeriod : String → Verdict :=
  checkFloatUnaryArgsWith "acsc_with_period" 1 parseLogBase
    (fun x u => AzFloat.acscWithPeriodPrecRound x u)

/-- `Float::acsc_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.acscRatWithPeriodPrecRound`. -/
def checkFloatAcscWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "acsc_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.acscRatWithPeriodPrecRound q u)

/-- `Float`'s `acsc_pi` family, against `AzFloat.acscPiPrecRound`. -/
def checkFloatAcscPi : String → Verdict := checkFloatUnaryWith "acsc_pi" AzFloat.acscPiPrecRound

/-- `Float::acsc_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.acscPiRatPrecRound`. -/
def checkFloatAcscPiRational : String → Verdict :=
  checkFloatOfRational "acsc_pi_rational" AzFloat.acscPiRatPrecRound

/-- Malachite's arccotangent of `-0.0` is the negative side of the jump at zero, `-π/2` (or a
negative quarter turn, or `-1/2`), where Azurite, with one zero only, gives the positive side;
`negZero` marks such an argument, and negates Azurite's value, computed in the negated mode, as the
arccotangent's oddness does elsewhere. -/
def acotNegativeZero (negZero : Bool) (f : RoundingMode → AzFloat × Ordering)
    (mode : RoundingMode) : AzFloat × Ordering :=
  if negZero then let r := f (-mode); (-r.1, r.2.swap) else f mode

/-- `Float`'s `acot` family, against `AzFloat.acotPrecRound` (through `acotNegativeZero`). -/
def checkFloatAcot (line : String) : Verdict :=
  checkFloatUnaryWith "acot"
    (fun x p => acotNegativeZero (negativeZeroArgument line) (AzFloat.acotPrecRound x p)) line

/-- `Float::acot_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acotRatPrecRound`. -/
def checkFloatAcotRational : String → Verdict :=
  checkFloatOfRational "acot_rational" AzFloat.acotRatPrecRound

/-- `Float`'s `acot_with_period` family (`(x).acot_with_period[…](u, …)`), against
`AzFloat.acotWithPeriodPrecRound` (through `acotNegativeZero`). -/
def checkFloatAcotWithPeriod (line : String) : Verdict :=
  checkFloatUnaryArgsWith "acot_with_period" 1 parseLogBase
    (fun x u p =>
      acotNegativeZero (negativeZeroArgument line) (AzFloat.acotWithPeriodPrecRound x u p)) line

/-- `Float::acot_with_period_rational_prec[_round][_ref](q, u, p[, rm])`, against
`AzFloat.acotRatWithPeriodPrecRound`. -/
def checkFloatAcotWithPeriodRational : String → Verdict :=
  checkFloatOfRationalArgsWith "acot_with_period_rational" 1 parseLogBase
    (fun q u => AzFloat.acotRatWithPeriodPrecRound q u)

/-- `Float`'s `acot_pi` family, against `AzFloat.acotPiPrecRound` (through `acotNegativeZero`). -/
def checkFloatAcotPi (line : String) : Verdict :=
  checkFloatUnaryWith "acot_pi"
    (fun x p => acotNegativeZero (negativeZeroArgument line) (AzFloat.acotPiPrecRound x p)) line

/-- `Float::acot_pi_rational_prec[_round](q, p[, rm])`, against `AzFloat.acotPiRatPrecRound`. -/
def checkFloatAcotPiRational : String → Verdict :=
  checkFloatOfRational "acot_pi_rational" AzFloat.acotPiRatPrecRound

/-- `Float`'s `sinh` family, against `AzFloat.sinhPrecRound`. -/
def checkFloatSinh : String → Verdict := checkFloatUnaryWith "sinh" AzFloat.sinhPrecRound

/-- `Float::sinh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sinhRatPrecRound`. -/
def checkFloatSinhRational : String → Verdict :=
  checkFloatOfRational "sinh_rational" AzFloat.sinhRatPrecRound

/-- `Float`'s `cosh` family, against `AzFloat.coshPrecRound`. -/
def checkFloatCosh : String → Verdict := checkFloatUnaryWith "cosh" AzFloat.coshPrecRound

/-- `Float::cosh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.coshRatPrecRound`. -/
def checkFloatCoshRational : String → Verdict :=
  checkFloatOfRational "cosh_rational" AzFloat.coshRatPrecRound

/-- `Float`'s `sinh_cosh` family, against `AzFloat.sinhCoshPrecRound`. -/
def checkFloatSinhCosh : String → Verdict :=
  checkFloatUnaryWith₂ "sinh_cosh" AzFloat.sinhCoshPrecRound

/-- `Float::sinh_cosh_rational_prec[_round][_ref](q, p[, rm])`, against
`AzFloat.sinhCoshRatPrecRound`. -/
def checkFloatSinhCoshRational : String → Verdict :=
  checkFloatOfRational₂ "sinh_cosh_rational" AzFloat.sinhCoshRatPrecRound

/-- `Float`'s `tanh` family, against `AzFloat.tanhPrecRound`. -/
def checkFloatTanh : String → Verdict := checkFloatUnaryWith "tanh" AzFloat.tanhPrecRound

/-- `Float::tanh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.tanhRatPrecRound`. -/
def checkFloatTanhRational : String → Verdict :=
  checkFloatOfRational "tanh_rational" AzFloat.tanhRatPrecRound

/-- `Float`'s `sech` family, against `AzFloat.sechPrecRound`. -/
def checkFloatSech : String → Verdict := checkFloatUnaryWith "sech" AzFloat.sechPrecRound

/-- `Float::sech_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.sechRatPrecRound`. -/
def checkFloatSechRational : String → Verdict :=
  checkFloatOfRational "sech_rational" AzFloat.sechRatPrecRound

/-- `Float`'s `csch` family, against `AzFloat.cschPrecRound` (through `negativeZeroPole`). -/
def checkFloatCsch (line : String) : Verdict :=
  checkFloatUnaryWith "csch"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.cschPrecRound x p m)) line

/-- `Float::csch_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cschRatPrecRound`. -/
def checkFloatCschRational : String → Verdict :=
  checkFloatOfRational "csch_rational" AzFloat.cschRatPrecRound

/-- `Float`'s `coth` family, against `AzFloat.cothPrecRound` (through `negativeZeroPole`). -/
def checkFloatCoth (line : String) : Verdict :=
  checkFloatUnaryWith "coth"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.cothPrecRound x p m)) line

/-- `Float::coth_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.cothRatPrecRound`. -/
def checkFloatCothRational : String → Verdict :=
  checkFloatOfRational "coth_rational" AzFloat.cothRatPrecRound

/-- `Float`'s `asinh` family, against `AzFloat.asinhPrecRound`. -/
def checkFloatAsinh : String → Verdict := checkFloatUnaryWith "asinh" AzFloat.asinhPrecRound

/-- `Float::asinh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asinhRatPrecRound`. -/
def checkFloatAsinhRational : String → Verdict :=
  checkFloatOfRational "asinh_rational" AzFloat.asinhRatPrecRound

/-- `Float`'s `acosh` family, against `AzFloat.acoshPrecRound`. -/
def checkFloatAcosh : String → Verdict := checkFloatUnaryWith "acosh" AzFloat.acoshPrecRound

/-- `Float::acosh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acoshRatPrecRound`. -/
def checkFloatAcoshRational : String → Verdict :=
  checkFloatOfRational "acosh_rational" AzFloat.acoshRatPrecRound

/-- `Float`'s `atanh` family, against `AzFloat.atanhPrecRound`. -/
def checkFloatAtanh : String → Verdict := checkFloatUnaryWith "atanh" AzFloat.atanhPrecRound

/-- `Float::atanh_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.atanhRatPrecRound`. -/
def checkFloatAtanhRational : String → Verdict :=
  checkFloatOfRational "atanh_rational" AzFloat.atanhRatPrecRound

/-- `Float`'s `asech` family, against `AzFloat.asechPrecRound`. -/
def checkFloatAsech : String → Verdict := checkFloatUnaryWith "asech" AzFloat.asechPrecRound

/-- `Float::asech_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.asechRatPrecRound`. -/
def checkFloatAsechRational : String → Verdict :=
  checkFloatOfRational "asech_rational" AzFloat.asechRatPrecRound

/-- `Float`'s `acsch` family, against `AzFloat.acschPrecRound` (through `negativeZeroPole`). -/
def checkFloatAcsch (line : String) : Verdict :=
  checkFloatUnaryWith "acsch"
    (fun x p m => negativeZeroPole (negativeZeroArgument line) (AzFloat.acschPrecRound x p m)) line

/-- `Float::acsch_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acschRatPrecRound`. -/
def checkFloatAcschRational : String → Verdict :=
  checkFloatOfRational "acsch_rational" AzFloat.acschRatPrecRound

/-- `Float`'s `acoth` family, against `AzFloat.acothPrecRound`. -/
def checkFloatAcoth : String → Verdict := checkFloatUnaryWith "acoth" AzFloat.acothPrecRound

/-- `Float::acoth_rational_prec[_round][_ref](q, p[, rm])`, against `AzFloat.acothRatPrecRound`. -/
def checkFloatAcothRational : String → Verdict :=
  checkFloatOfRational "acoth_rational" AzFloat.acothRatPrecRound

/-- `Float`'s `sqrt` family in every shape (`_ref`, assign, …), against `AzFloat.sqrtPrecRound`. -/
def checkFloatSqrtAll : String → Verdict := checkFloatUnaryWith "sqrt" AzFloat.sqrtPrecRound

/-- `Float`'s `reciprocal_sqrt` family in every shape, against `AzFloat.rsqrtPrecRound`. -/
def checkFloatReciprocalSqrtAll : String → Verdict :=
  checkFloatUnaryWith "reciprocal_sqrt" AzFloat.rsqrtPrecRound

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
  let computed ← roundedResult method (AzFloat.sqrtRatPrecRound n p) rm
  expectFloatPair method computed (← parseFloatPair res)

/-- `checkFloatFusedWith` for three floats. -/
def checkFloatFused (name : String)
    (f : AzFloat → AzFloat → AzFloat → Nat → RoundingMode → AzFloat × Ordering) :
    String → Verdict :=
  checkFloatFusedWith name name (fun s => (parseFloat s).map (·.1)) AzFloat.fusedPrecision f

def checkFloatAddMul : String → Verdict := checkFloatFused "add_mul" AzFloat.addMulPrecRound

def checkFloatSubMul : String → Verdict := checkFloatFused "sub_mul" AzFloat.subMulPrecRound

/-- `x + y·z` and `x − y·z` with a rational `z`: Malachite's `add_mul_rational_*` methods and its
`add_mul` with a `Rational` argument, against `AzFloat.addMulRatPrecRound` and
`subMulRatPrecRound`; the default precision is the larger of `x`'s and `y`'s. -/
def checkFloatAddMulRational : String → Verdict :=
  checkFloatFusedWith "add_mul" "add_mul_rational" parseAzRat
    (fun x y _ => AzFloat.combinedPrecision x y) AzFloat.addMulRatPrecRound

def checkFloatSubMulRational : String → Verdict :=
  checkFloatFusedWith "sub_mul" "sub_mul_rational" parseAzRat
    (fun x y _ => AzFloat.combinedPrecision x y) AzFloat.subMulRatPrecRound

/-- `x·y ± z·w` in any of the demos' shapes: `(x).method(y, z, w, …) = r` or
`a := x; a.method(y, z, w, …); a = r`, the method `name` followed by any of `_prec`, `_round`,
`_assign`, and the `_val_ref`-style suffixes, with the precision and rounding mode read off the
method name as in `checkFloatFusedWith`; the default precision is the largest of the four. -/
def checkFloatFused4With {α : Type} (name altName : String) (parseW : String → Option α)
    (defaultPrec : AzFloat → AzFloat → AzFloat → α → Nat)
    (f : AzFloat → AzFloat → AzFloat → α → Nat → RoundingMode → AzFloat × Ordering)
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
    | none => pure (defaultPrec x.1 y.1 z.1 w)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let computed ← roundedResult name (f x.1 y.1 z.1 w p) rm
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
    (f : AzFloat → AzFloat → AzFloat → AzFloat → Nat → RoundingMode → AzFloat × Ordering) :
    String → Verdict :=
  checkFloatFused4With name name (fun s => (parseFloat s).map (·.1)) AzFloat.fusedPrecision₄ f

def checkFloatMulAddMul : String → Verdict :=
  checkFloatFused4 "mul_add_mul" AzFloat.mulAddMulPrecRound

def checkFloatMulSubMul : String → Verdict :=
  checkFloatFused4 "mul_sub_mul" AzFloat.mulSubMulPrecRound

/-- `x·y ± z·w` with a rational `w`: Malachite's `mul_add_mul_rational_*` methods and its
`mul_add_mul` with a `Rational` argument, against `AzFloat.mulAddMulRatPrecRound` and
`mulSubMulRatPrecRound`; the default precision is the largest of the three floats'. -/
def checkFloatMulAddMulRational : String → Verdict :=
  checkFloatFused4With "mul_add_mul" "mul_add_mul_rational" parseAzRat
    (fun x y z _ => AzFloat.fusedPrecision x y z) AzFloat.mulAddMulRatPrecRound

def checkFloatMulSubMulRational : String → Verdict :=
  checkFloatFused4With "mul_sub_mul" "mul_sub_mul_rational" parseAzRat
    (fun x y z _ => AzFloat.fusedPrecision x y z) AzFloat.mulSubMulRatPrecRound

/-! ### Remainder and rounding to an integer -/

/-- The truncated remainder `x % y` and its `_prec`, `_round`, and `_prec_round` forms:
`AzFloat.remPrecRound`. A zero result's sign is not compared, so the sign of a zero `x` does not
matter; Malachite's `x % (-0.0)` is `NaN`, as Azurite's `x % 0` is. -/
def checkFloatRem : String → Verdict :=
  checkFloatBinary "%" "rem" (onValues AzFloat.remPrecRound)

/-- `(x).round_to_integer[_prec|_round|_prec_round](…) = (r, o, b)`: `roundToIntegerPrecRound`,
which returns the rounded integer, its comparison with `x`, and whether `x` was an integer; the
precision defaults to `x`'s and the mode to `Nearest`. The value and its `Ordering` go through
Malachite's exponent range like every other result. -/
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
    | none => pure (x.1.precision?.getD 1)
  let rm ← match rm with
    | some rm => expect "rounding mode" (parseRounding rm)
    | none => pure (.mode .Nearest)
  let (r, o, b) ← match splitTopLevel (dropRightChars (dropChars (trim rhs) 1) 1) ',' with
    | [r, o, b] => pure (trim r, trim o, trim b)
    | _ => fail "not an `(r, o, b)` result"
  let printed ← expect "r" (parseFloat r)
  let o ← expect "ordering" (parseOrdering o)
  let b ← expect "bool" (parseBool b)
  let isInt := (AzFloat.roundToIntegerPrecRound x.1 p .Nearest).2.2
  let computed ← roundedResult method
    (fun m => let (v, c, _) := AzFloat.roundToIntegerPrecRound x.1 p m; (v, c)) rm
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
    (AzFloat.roundToIntegerThenPrecRound x.1 irm p) rm
  expectFloatPair "round_to_integer_then_prec_round" computed (← parseFloatPair res)

end Azurite.Oracle
