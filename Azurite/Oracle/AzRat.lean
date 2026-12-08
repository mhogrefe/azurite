/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Rationals
import Azurite.Oracle.AzInt
import Azurite.AzRat.Add
import Azurite.AzRat.Sub
import Azurite.AzRat.Mul
import Azurite.AzRat.Div
import Azurite.AzRat.Unary
import Azurite.AzRat.Pow
import Azurite.AzRat.Shift
import Azurite.AzRat.Round
import Azurite.AzRat.Compare
import Azurite.AzRat.Construct
import Azurite.AzRat.Conversion
import Azurite.AzRat.ToString
import Azurite.AzRat.Parse
import Azurite.AzRat.FromSci
import Azurite.AzRat.ToSci
import Azurite.AzRat.LengthAfterPoint
import Azurite.AzRat.LogBase
import Azurite.AzRat.LogBase2
import Azurite.AzRat.SumProduct
import Azurite.AzRat.CompareProduct
import Azurite.AzRat.CompareProducts
import Azurite.AzRat.Pow2
import Azurite.AzRat.Bernoulli

/-!
# Checks for Malachite's `Rational` against `AzRat`

One check per line shape that a `Rational` demo prints, as the `AzNat` and `AzInt` files have for
the `Natural` and `Integer` demos. Both libraries print a rational as `-1/3`, in lowest terms, so
the values are read with `parseAzRat` and compared structurally. The correspondence, and the
conventions encoded here (Malachite's `Exact` rounding mode in scientific notation as Azurite's
`toSciExact` predicate, its `from_str` grammar, its `ToSciOptions` fields), are documented on
Malachite's "Malachite for Azurite Users: Rationals" page.
-/

namespace Azurite.Oracle

open Azurite

/-- A rational as Malachite prints it: an optional `-`, digits, and optionally `/` and digits,
already in lowest terms. Anything else is rejected, so that `AzRat.parse`'s leniency (unreduced
fractions, base prefixes, a zero denominator) never makes a malformed line readable. -/
def parseAzRat (s : String) : Option AzRat := do
  let s := trim s
  let (n, d) ← match s.splitOn "/" with
    | [n] => some (n, "1")
    | [n, d] => some (n, d)
    | _ => none
  let n ← parseAzInt n
  let d ← parseAzNat d
  guard (d != (0 : AzNat))
  let q := AzRat.ofSignAzNats n.sign n.abs d
  guard (q.num == n.abs && q.den == d)
  pure q

/-! ### Field operations -/

/-- `x op y = z` for an infix operator on two rationals. -/
def checkRatBinaryOp (op : String) (f : AzRat → AzRat → AzRat) (line : String) : Verdict := do
  let (x, y, z) ← expect s!"an `x {op} y = z` line" (binaryOp line op)
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzRat y)
  let z ← expect "z" (parseAzRat z)
  expectEq s!"x {op} y" (f x y) z

def checkRatAdd : String → Verdict := checkRatBinaryOp "+" AzRat.add

def checkRatSub : String → Verdict := checkRatBinaryOp "-" AzRat.sub

def checkRatMul : String → Verdict := checkRatBinaryOp "*" AzRat.mul

/-- Malachite panics on a zero divisor, so every printed line has a nonzero one. -/
def checkRatDiv : String → Verdict := checkRatBinaryOp "/" AzRat.div

/-- `name(x) = z` with a rational argument, or `|x| = z` (also `|&x| = z`) for `abs`. -/
def unaryRatLine (line name : String) : Except Failure (String × String) := do
  if name == "abs" then
    let (lhs, rhs) ← expect "an `|x| = z` line" (splitEquals line)
    if !(lhs.startsWith "|" && lhs.endsWith "|") then fail "not an `|x|` left-hand side"
    pure (stripRef (dropRightChars (dropChars lhs 1) 1), rhs)
  else
    let (args, res) ← expect s!"a `{name}(x) = z` line" (functionCall line name)
    match args with
    | [x] => pure (x, res)
    | _ => fail s!"{name} takes one argument"

/-- `name(x) = z` for a unary operation with a rational result. -/
def checkRatUnary (name : String) (f : AzRat → AzRat) (line : String) : Verdict := do
  let (x, res) ← unaryRatLine line name
  let x ← expect "x" (parseAzRat x)
  let z ← expect "z" (parseAzRat res)
  expectEq name (f x) z

/-- `-(x) = z`. -/
def checkRatNeg (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `-(x) = z` line" (splitEquals line)
  if !lhs.startsWith "-" then fail "not a negation"
  let x ← expect "x" (parseAzRat (stripRef (dropChars lhs 1)))
  let z ← expect "z" (parseAzRat rhs)
  expectEq "neg" (AzRat.neg x) z

def checkRatAbs : String → Verdict := checkRatUnary "abs" AzRat.abs

/-- Malachite panics on the reciprocal of zero, so every printed line has a nonzero input. -/
def checkRatReciprocal : String → Verdict := checkRatUnary "reciprocal" AzRat.inv

/-- `(x).pow(e) = z` with a `u64` or `i64` exponent: `zpow`, which covers both. -/
def checkRatPow (line : String) : Verdict := do
  let (x, args, res) ← expect "an `x.pow(e) = z` line" (methodCall line "pow")
  let e ← match args with
    | [e] => pure e
    | _ => fail "pow takes one argument"
  let x ← expect "x" (parseAzRat x)
  let e ← expect "exponent" (parseInt e)
  let z ← expect "z" (parseAzRat res)
  expectEq "pow" (AzRat.zpow x e) z

/-- `x << s = z` or `x >> s = z`; a negative count (from the signed demos) reverses the
direction. -/
def checkRatShift (op : String) (left : Bool) (line : String) : Verdict := do
  let (x, s, z) ← expect s!"an `x {op} s = z` line" (binaryOp line op)
  let x ← expect "x" (parseAzRat x)
  let s ← expect "shift" (parseInt s)
  let z ← expect "z" (parseAzRat z)
  let shifted :=
    if (s < 0) != left then AzRat.shiftLeft x s.natAbs else AzRat.shiftRight x s.natAbs
  expectEq op shifted z

def checkRatShl : String → Verdict := checkRatShift "<<" true

def checkRatShr : String → Verdict := checkRatShift ">>" false

/-! ### Rounding and logarithms -/

/-- `floor(x) = n` or `ceiling(x) = n`: `round` in the corresponding mode, ordering dropped. -/
def checkRatFloorCeiling (name : String) (mode : RoundingMode) (line : String) : Verdict := do
  let (x, res) ← unaryRatLine line name
  let x ← expect "x" (parseAzRat x)
  let n ← expect "n" (parseAzInt res)
  expectEq name (AzRat.round x mode).1 n

def checkRatFloor : String → Verdict := checkRatFloorCeiling "floor" .Floor

def checkRatCeiling : String → Verdict := checkRatFloorCeiling "ceiling" .Ceiling

/-- `Integer::rounding_from(x, rm) = (n, o)`. Under `Exact`, Malachite only prints a line when
`x` is an integer. -/
def checkRatRoundingFrom (line : String) : Verdict := do
  let (args, res) ← expect "an `Integer::rounding_from(x, rm) = (n, o)` line"
    (functionCall line "Integer::rounding_from")
  let (x, rm) ← match args with
    | [x, rm] => pure (x, rm)
    | _ => fail "rounding_from takes two arguments"
  let x ← expect "x" (parseAzRat x)
  let rm ← expect "rounding mode" (parseRounding rm)
  let (n, o) ← expect "(integer, ordering)" (parseTuple2 res)
  let n ← expect "integer" (parseAzInt n)
  let o ← expect "ordering" (parseOrdering o)
  let (an, ao) ← match rm with
    | .mode m => pure (AzRat.round x m)
    | .exact =>
      if x.den == (1 : AzNat) then pure ((AzRat.round x .Floor).1, .eq)
      else disagree "Malachite printed an Exact rounding of a non-integer"
  expectEq "rounding_from" (pairString an ao) (pairString n o)

/-- `name(x) = e` for a logarithm with an integer result; the `_abs` demos and the positive-only
ones print the same shape, and Azurite's functions take the absolute value. -/
def checkRatLog2 (names : List String) (f : AzRat → Int) (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `name(x) = e` line" (splitEquals line)
  let name ← match names.find? fun n => lhs.startsWith s!"{n}(" with
    | some n => pure n
    | none => fail s!"not a {names} line"
  let (args, res) ← expect s!"a `{name}(x) = e` line" (functionCall line name)
  let x ← match args with
    | [x] => pure x
    | _ => fail s!"{name} takes one argument"
  let x ← expect "x" (parseAzRat x)
  let e ← expect "e" (parseInt rhs)
  let _ := res
  expectEq name (f x) e

def checkRatFloorLogBase2 : String → Verdict :=
  checkRatLog2 ["floor_log_base_2_abs", "floor_log_base_2"] AzRat.floorLogBase2Abs

def checkRatCeilingLogBase2 : String → Verdict :=
  checkRatLog2 ["ceiling_log_base_2_abs", "ceiling_log_base_2"] AzRat.ceilingLogBase2Abs

/-- `checked_log_base_2(x) = Some(k)` or `None`, for Malachite's `Rational::checked_log_base_2`:
`AzRat.checkedLogBase2`, `some k` exactly when `x = 2^k`. Malachite panics unless `x` is
positive, where Azurite returns `none`, so the demo prints only positive `x`. -/
def checkRatCheckedLogBase2 (line : String) : Verdict := do
  let (args, res) ← expect "a `checked_log_base_2(x) = r` line"
    (functionCall line "checked_log_base_2")
  let x ← match args with
    | [x] => expect "x" (parseAzRat x)
    | _ => fail "checked_log_base_2 takes one argument"
  if !x.sign || x.num == (0 : AzNat) then
    disagree "Malachite printed the logarithm of a nonpositive x"
  let printed ← expect "result" (parseOption res)
  let printed ← match printed with
    | some e => expect "k" ((parseAzInt e).map some)
    | none => pure none
  expectEq "checked_log_base_2" (optionString x.checkedLogBase2) (optionString printed)

/-- `x`, the base `b` (a `u64`), and the result of a `name(x, b) = r` line. -/
def logBaseLine (line name : String) : Except Failure (AzRat × UInt64 × String) := do
  let (args, res) ← expect s!"a `{name}(x, b) = r` line" (functionCall line name)
  let (x, b) ← match args with
    | [x, b] => pure (x, b)
    | _ => fail s!"{name} takes two arguments"
  let x ← expect "x" (parseAzRat x)
  let b ← parseUInt64 b
  if b < 2 then fail "the base is below 2"
  pure (x, b, res)

/-- `x` and the base `b` of a `name(x, b) = r` line for Malachite's positive-only `u64`-base
logarithms; Azurite's take `|x|`, and the demos print only positive `x`. -/
def positiveLogBaseLine (line name : String) : Except Failure (AzRat × UInt64 × String) := do
  let (x, b, res) ← logBaseLine line name
  if !x.sign || x.num == (0 : AzNat) then disagree s!"Malachite printed {name} of a nonpositive x"
  pure (x, b, res)

/-- `floor_log_base(x, b) = e` for a `u64` base: `AzRat.floorLogBaseAbs`. -/
def checkRatFloorLogBase (line : String) : Verdict := do
  let (x, b, res) ← positiveLogBaseLine line "floor_log_base"
  let e ← expect "e" (parseInt res)
  expectEq "floor_log_base" (AzRat.floorLogBaseAbs b x) e

/-- `ceiling_log_base(x, b) = e` for a `u64` base: `AzRat.ceilingLogBaseAbs`. -/
def checkRatCeilingLogBase (line : String) : Verdict := do
  let (x, b, res) ← positiveLogBaseLine line "ceiling_log_base"
  let e ← expect "e" (parseInt res)
  expectEq "ceiling_log_base" (AzRat.ceilingLogBaseAbs b x) e

/-- `checked_log_base(x, b) = Some(e)` or `None` for a `u64` base: `AzRat.checkedLogBaseAbs`. -/
def checkRatCheckedLogBase (line : String) : Verdict := do
  let (x, b, res) ← positiveLogBaseLine line "checked_log_base"
  let res ← expect "result" (parseOption res)
  let res ← match res with
    | some e => expect "e" ((parseInt e).map some)
    | none => pure none
  expectEq "checked_log_base" (optionString (AzRat.checkedLogBaseAbs b x)) (optionString res)

/-- `x` and the rational base `b` of a `name(x, b) = r` line for Malachite's positive-only
rational-base logarithms, which panic unless `x > 0`, `b > 0`, and `b ≠ 1`. -/
def ratBaseLogLine (line name : String) : Except Failure (AzRat × AzRat × String) := do
  let (args, res) ← expect s!"a `{name}(x, b) = r` line" (functionCall line name)
  let (x, b) ← match args with
    | [x, b] => pure (x, b)
    | _ => fail s!"{name} takes two arguments"
  let x ← expect "x" (parseAzRat x)
  let b ← expect "b" (parseAzRat b)
  if !x.sign || x.num == (0 : AzNat) then disagree s!"Malachite printed {name} of a nonpositive x"
  if !AzRat.isLogBase b then disagree s!"Malachite printed {name} with an invalid base"
  pure (x, b, res)

/-- The value of a rational-base logarithm that Azurite defines for every valid input. -/
def definedLog (r : Option Int) : Except Failure Int := match r with
  | some e => pure e
  | none => disagree "Azurite found the logarithm undefined"

/-- `floor_log_base(x, b) = e` for a rational base: `AzRat.floorLogBaseRatAbs`. -/
def checkRatFloorLogBaseRat (line : String) : Verdict := do
  let (x, b, res) ← ratBaseLogLine line "floor_log_base"
  expectEq "floor_log_base" (← definedLog (AzRat.floorLogBaseRatAbs b x))
    (← expect "e" (parseInt res))

/-- `ceiling_log_base(x, b) = e` for a rational base: `AzRat.ceilingLogBaseRatAbs`. -/
def checkRatCeilingLogBaseRat (line : String) : Verdict := do
  let (x, b, res) ← ratBaseLogLine line "ceiling_log_base"
  expectEq "ceiling_log_base" (← definedLog (AzRat.ceilingLogBaseRatAbs b x))
    (← expect "e" (parseInt res))

/-- `checked_log_base(x, b) = Some(e)` or `None` for a rational base:
`AzRat.checkedLogBaseRatAbs`. -/
def checkRatCheckedLogBaseRat (line : String) : Verdict := do
  let (x, b, res) ← ratBaseLogLine line "checked_log_base"
  let res ← expect "result" (parseOption res)
  let res ← match res with
    | some e => expect "e" ((parseInt e).map some)
    | none => pure none
  expectEq "checked_log_base" (optionString (AzRat.checkedLogBaseRatAbs b x)) (optionString res)

/-- `x` and the exponent `p` of a `name(x, p) = r` line for Malachite's logarithms in base `2^p`,
which take a signed `p` and panic unless `x > 0` and `p ≠ 0`. -/
def powerOf2LogLine (line name : String) : Except Failure (AzRat × Int × String) := do
  let (args, res) ← expect s!"a `{name}(x, p) = r` line" (functionCall line name)
  let (x, p) ← match args with
    | [x, p] => pure (x, p)
    | _ => fail s!"{name} takes two arguments"
  let x ← expect "x" (parseAzRat x)
  let p ← expect "p" (parseInt p)
  if !x.sign || x.num == (0 : AzNat) then disagree s!"Malachite printed {name} of a nonpositive x"
  if p == 0 then disagree s!"Malachite printed {name} in base 1"
  pure (x, p, res)

/-- `floor_log_base_power_of_2(x, p) = e`: `AzRat.floorLogBasePowerOf2Abs` for `p > 0`; for `p < 0`
the base `2^p` is below 1 and `⌊log_{2^p} x⌋ = -⌈log_{2^-p} x⌉`. -/
def checkRatFloorLogBasePowerOf2 (line : String) : Verdict := do
  let (x, p, res) ← powerOf2LogLine line "floor_log_base_power_of_2"
  let e ← definedLog (if p > 0 then x.floorLogBasePowerOf2Abs p.toNat
    else (x.ceilingLogBasePowerOf2Abs (-p).toNat).map (- ·))
  expectEq "floor_log_base_power_of_2" e (← expect "e" (parseInt res))

/-- `ceiling_log_base_power_of_2(x, p) = e`: `AzRat.ceilingLogBasePowerOf2Abs` for `p > 0`, and
`-⌊log_{2^-p} x⌋` for `p < 0`. -/
def checkRatCeilingLogBasePowerOf2 (line : String) : Verdict := do
  let (x, p, res) ← powerOf2LogLine line "ceiling_log_base_power_of_2"
  let e ← definedLog (if p > 0 then x.ceilingLogBasePowerOf2Abs p.toNat
    else (x.floorLogBasePowerOf2Abs (-p).toNat).map (- ·))
  expectEq "ceiling_log_base_power_of_2" e (← expect "e" (parseInt res))

/-- `checked_log_base_power_of_2(x, p) = Some(e)` or `None`: `AzRat.checkedLogBasePowerOf2Abs`
for `p > 0`, negated for `p < 0`. -/
def checkRatCheckedLogBasePowerOf2 (line : String) : Verdict := do
  let (x, p, res) ← powerOf2LogLine line "checked_log_base_power_of_2"
  let res ← expect "result" (parseOption res)
  let res ← match res with
    | some e => expect "e" ((parseInt e).map some)
    | none => pure none
  let computed := if p > 0 then x.checkedLogBasePowerOf2Abs p.toNat
    else (x.checkedLogBasePowerOf2Abs (-p).toNat).map (- ·)
  expectEq "checked_log_base_power_of_2" (optionString computed) (optionString res)

/-! ### Comparison -/

def checkRatCmp (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzRat y)
  expectEq "cmp" (orderingName (AzRat.cmp x y)) (orderingName o)

/-- `Rational::cmp_product(&x, &y, &z) = o` or `Rational::cmp_product_neg(&x, &y, &z) = o`, for
Malachite's `OrdProduct` and `OrdProductNeg`, which compare `x · y` with `z` or with `-z`. -/
def checkRatCmpProduct (line : String) : Verdict := do
  let (neg, args, res) ← match functionCall line "Rational::cmp_product" with
    | some (args, res) => pure (false, args, res)
    | none => match functionCall line "Rational::cmp_product_neg" with
      | some (args, res) => pure (true, args, res)
      | none => fail "not a `Rational::cmp_product(&x, &y, &z) = o` line"
  let (x, y, z) ← match args with
    | [x, y, z] => pure (x, y, z)
    | _ => fail "cmp_product takes three arguments"
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzRat y)
  let z ← expect "z" (parseAzRat z)
  let o ← expect "ordering" (parseOrdering res)
  let z := if neg then -z else z
  expectEq "cmp_product" (orderingName (AzRat.compareProduct x y z)) (orderingName o)

/-- `Rational::cmp_products(&w, &x, &y, &z) = o` or
`Rational::cmp_products_neg(&w, &x, &y, &z) = o`, for Malachite's `OrdProducts` and
`OrdProductsNeg`, which compare `w · x` with `y · z` or with `-(y · z)`. -/
def checkRatCmpProducts (line : String) : Verdict := do
  let (neg, args, res) ← match functionCall line "Rational::cmp_products" with
    | some (args, res) => pure (false, args, res)
    | none => match functionCall line "Rational::cmp_products_neg" with
      | some (args, res) => pure (true, args, res)
      | none => fail "not a `Rational::cmp_products(&w, &x, &y, &z) = o` line"
  let (w, x, y, z) ← match args with
    | [w, x, y, z] => pure (w, x, y, z)
    | _ => fail "cmp_products takes four arguments"
  let w ← expect "w" (parseAzRat w)
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzRat y)
  let z ← expect "z" (parseAzRat z)
  let o ← expect "ordering" (parseOrdering res)
  let y := if neg then -y else y
  expectEq "cmp_products" (orderingName (AzRat.compareProducts w x y z)) (orderingName o)

/-- A rational compared with a natural or an integer, which both read as integers. -/
def checkRatCmpInteger (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzInt y)
  expectEq "partial_cmp" (orderingName (AzRat.cmp x y.toAzRat)) (orderingName o)

/-- A rational compared with an unsigned machine integer. -/
def checkRatCmpUnsigned (line : String) : Verdict := do
  let (x, u, o) ← comparisonLine line
  let x ← expect "x" (parseAzRat x)
  let u ← parseUInt64 u
  expectEq "partial_cmp" (orderingName (AzRat.cmp x u.toAzRat)) (orderingName o)

/-- A rational compared with a signed machine integer. -/
def checkRatCmpSigned (line : String) : Verdict := do
  let (x, i, o) ← comparisonLine line
  let x ← expect "x" (parseAzRat x)
  let i ← parseInt64 i
  expectEq "partial_cmp" (orderingName (AzRat.cmp x i.toAzRat)) (orderingName o)

def checkRatEq (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzRat y)
  expectEq "eq" (x == y) e

/-- A rational against a natural or an integer. -/
def checkRatEqInteger (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseAzRat x)
  let y ← expect "y" (parseAzInt y)
  expectEq "partial_eq" (x == y.toAzRat) e

/-- `x is negative`, `x is zero`, or `x is positive`. -/
def checkRatSign (line : String) : Verdict := do
  let (x, expected) ←
    if line.endsWith " is negative" then pure (dropRightChars line 12, Ordering.lt)
    else if line.endsWith " is zero" then pure (dropRightChars line 8, Ordering.eq)
    else if line.endsWith " is positive" then pure (dropRightChars line 12, Ordering.gt)
    else fail "not a sign line"
  let x ← expect "x" (parseAzRat x)
  expectEq "sign" (orderingName (AzRat.signOrd x)) (orderingName expected)

/-! ### Construction and conversion -/

/-- `Rational::from_naturals(n, d) = q`; Malachite panics on a zero denominator. -/
def checkRatFromNaturals (line : String) : Verdict := do
  let (args, res) ← expect "a `Rational::from_naturals(n, d) = q` line"
    (functionCall line "Rational::from_naturals"
      <|> functionCall line "Rational::from_naturals_ref")
  let (n, d) ← match args with
    | [n, d] => pure (n, d)
    | _ => fail "from_naturals takes two arguments"
  let n ← expect "n" (parseAzNat n)
  let d ← expect "d" (parseAzNat d)
  let q ← expect "q" (parseAzRat res)
  expectEq "from_naturals" (AzRat.ofAzNats n d) q

/-- `Rational::from_integers(n, d) = q`. -/
def checkRatFromIntegers (line : String) : Verdict := do
  let (args, res) ← expect "a `Rational::from_integers(n, d) = q` line"
    (functionCall line "Rational::from_integers"
      <|> functionCall line "Rational::from_integers_ref")
  let (n, d) ← match args with
    | [n, d] => pure (n, d)
    | _ => fail "from_integers takes two arguments"
  let n ← expect "n" (parseAzInt n)
  let d ← expect "d" (parseAzInt d)
  let q ← expect "q" (parseAzRat res)
  expectEq "from_integers" (AzRat.ofAzInts n d) q

/-- `Rational::from_sign_and_naturals(s, n, d) = q`. -/
def checkRatFromSignAndNaturals (line : String) : Verdict := do
  let (args, res) ← expect "a `Rational::from_sign_and_naturals(s, n, d) = q` line"
    (functionCall line "Rational::from_sign_and_naturals"
      <|> functionCall line "Rational::from_sign_and_naturals_ref")
  let (s, n, d) ← match args with
    | [s, n, d] => pure (s, n, d)
    | _ => fail "from_sign_and_naturals takes three arguments"
  let s ← expect "sign" (parseBool s)
  let n ← expect "n" (parseAzNat n)
  let d ← expect "d" (parseAzNat d)
  let q ← expect "q" (parseAzRat res)
  expectEq "from_sign_and_naturals" (AzRat.ofSignAzNats s n d) q

/-- `Rational::from(z) = q` for a natural, an integer, or a machine integer, all of which print
as integers; also `Rational::from(&z)`. -/
def checkRatFromInteger (line : String) : Verdict := do
  let (args, res) ← expect "a `Rational::from(z) = q` line" (functionCall line "Rational::from")
  let z ← match args with
    | [z] => pure z
    | _ => fail "Rational::from takes one argument"
  let z ← expect "z" (parseAzInt z)
  let q ← expect "q" (parseAzRat res)
  expectEq "from" z.toAzRat q

/-! ### Strings -/

/-- A bare `q`, as the `to_string` demo prints it: the canonical rendering, which `parseAzRat`
accepts and `toString` reproduces. -/
def checkRatToString (line : String) : Verdict := do
  let q ← expect "a rational" (parseAzRat line)
  expectEq "to_string" (toString q) (trim line)

/-- Malachite's `Rational::from_str`: an optional single `+` or `-`, digits, and optionally `/`,
an optional single `+`, and a nonzero denominator; the fraction need not be reduced. -/
def malachiteParseRational (s : String) : Option AzRat := do
  let (n, d) ← match s.splitOn "/" with
    | [n] => some (n, "1")
    | [n, d] => some (n, d)
    | _ => none
  let n ← malachiteParseInteger 10 n
  let d ← malachiteParseBase 10 d
  guard (d != (0 : AzNat))
  pure (AzRat.ofSignAzNats n.sign n.abs d)

/-- The result of a parsing demo: `Some(q)`/`None`, `Ok(q)`/`Err(())`, or a bare `q` from the
`_targeted` demos. -/
def parsedRational (rhs : String) : Except Failure (Option AzRat) := do
  let res ← match parseOption rhs, parseResult rhs with
    | some r, _ => pure r
    | _, some r => pure r
    | none, none => pure (some rhs)
  match res with
  | some q => expect "q" ((parseAzRat q).map some)
  | none => pure none

/-- `Rational::from_str(s) = Ok(q)` or `Err(())`. The string is printed bare. -/
def checkRatFromStr (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `Rational::from_str(s) = r` line" (splitEquals line)
  let prefix_ := "Rational::from_str("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a from_str call"
  let s := dropRightChars (dropChars lhs prefix_.length) 1
  let res ← parsedRational rhs
  expectEq "from_str" (resultString (malachiteParseRational s)) (resultString res)

/-- `Rational::from_sci_string(s) = r` or `Rational::from_sci_string(s, b) = r`, the string
printed bare (so the base, when present, is everything after the last comma). -/
def checkRatFromSciString (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `Rational::from_sci_string(s[, b]) = r` line" (splitEquals line)
  let prefix_ := "Rational::from_sci_string("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a from_sci_string call"
  let inner := dropRightChars (dropChars lhs prefix_.length) 1
  let (s, b) ← match (inner.splitOn ", ").reverse with
    | [s] => pure (s, (10 : UInt64))
    | b :: rest@(_ :: _) =>
      match parseNat b with
      | some b => if b < 2 || b > 36 then fail "the base is outside [2, 36]"
                  else pure (", ".intercalate rest.reverse, UInt64.ofNat b)
      | none => pure (inner, 10)
    | [] => fail "from_sci_string takes one or two arguments"
  let res ← parsedRational rhs
  expectEq "from_sci_string" (optionString (AzRat.fromSci s b)) (optionString res)

/-- Malachite's `ToSciOptions`, as `Debug` prints it:
`ToSciOptions { base: 10, rounding_mode: Nearest, size_options: Precision(16),
neg_exp_threshold: -6, lowercase: true, e_lowercase: true, force_exponent_plus_sign: false,
include_trailing_zeros: false }`. The rounding mode is returned separately, since `Exact` has
no `RoundingMode` counterpart in Azurite. -/
def parseToSciOptions (s : String) : Except Failure (SciOptions × Rounding) := do
  let s := trim s
  let prefix_ := "ToSciOptions { "
  if !(s.startsWith prefix_ && s.endsWith " }") then fail "not a ToSciOptions value"
  let fields := (splitTopLevel (dropRightChars (dropChars s prefix_.length) 2) ',').map fun f =>
    match (trim f).splitOn ": " with
    | [k, v] => (k, trim v)
    | _ => (trim f, "")
  let field (k : String) : Except Failure String :=
    match fields.lookup k with
    | some v => pure v
    | none => fail s!"ToSciOptions has no field {k}"
  let base ← field "base" >>= fun v => expect "base" (parseNat v)
  let rm ← field "rounding_mode" >>= fun v => expect "rounding mode" (parseRounding v)
  let size ← field "size_options" >>= fun v =>
    if v == "Complete" then pure SciSizeOptions.complete
    else if v.startsWith "Precision(" && v.endsWith ")" then
      (expect "precision" (parseNat (dropRightChars (dropChars v 10) 1))).map .precision
    else if v.startsWith "Scale(" && v.endsWith ")" then
      (expect "scale" (parseNat (dropRightChars (dropChars v 6) 1))).map .scale
    else fail s!"unknown size option {v}"
  let threshold ← field "neg_exp_threshold" >>= fun v => expect "threshold" (parseInt v)
  let flag (k : String) : Except Failure Bool := field k >>= fun v => expect k (parseBool v)
  let lowercase ← flag "lowercase"
  let eLowercase ← flag "e_lowercase"
  let plus ← flag "force_exponent_plus_sign"
  let zeros ← flag "include_trailing_zeros"
  let mode := match rm with
    | .mode m => m
    | .exact => .Nearest
  pure ({ base := UInt64.ofNat base, mode, size,
          format := { negExpThreshold := threshold, lowercase, eLowercase,
                      forceExponentPlusSign := plus, includeTrailingZeros := zeros } }, rm)

/-- `q.to_sci() = s`: the default options. -/
def checkRatToSci (line : String) : Verdict := do
  let (q, args, res) ← expect "a `q.to_sci() = s` line" (methodCall line "to_sci")
  if !args.isEmpty then fail "to_sci takes no arguments"
  let q ← expect "q" (parseAzRat q)
  expectEq "to_sci" (AzRat.toSciString q) res

/-- `to_sci_with_options(q, ToSciOptions { … }) = s`. Under `Exact`, Malachite only prints a line
when no rounding is needed, which is `toSciExact`; the digits are then those of any mode. -/
def checkRatToSciWithOptions (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `to_sci_with_options(q, options) = s` line" (splitEquals line)
  let prefix_ := "to_sci_with_options("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a to_sci_with_options call"
  let inner := dropRightChars (dropChars lhs prefix_.length) 1
  let (q, options) ← match inner.splitOn ", ToSciOptions { " with
    | [q, rest] => pure (q, "ToSciOptions { " ++ rest)
    | _ => fail "to_sci_with_options takes a rational and options"
  let q ← expect "q" (parseAzRat q)
  let (o, rm) ← parseToSciOptions options
  if rm matches .exact then
    if !AzRat.toSciExact q o then disagree "Malachite printed an Exact conversion that rounds"
  match AzRat.toSci q o with
  | some s => expectEq "to_sci_with_options" s rhs
  | none => disagree "Azurite cannot meet the request these options make"

/-- `q can be converted to sci using ToSciOptions { … }`, or `cannot be`: whether `toSci` has a
result, and under `Exact` whether that result is exact. -/
def checkRatFmtSciValid (line : String) : Verdict := do
  let (q, options, expected) ←
    match line.splitOn " cannot be converted to sci using ",
        line.splitOn " can be converted to sci using " with
    | [q, o], _ => pure (q, o, false)
    | _, [q, o] => pure (q, o, true)
    | _, _ => fail "not a fmt_sci_valid line"
  let q ← expect "q" (parseAzRat q)
  let (o, rm) ← parseToSciOptions options
  let valid := match rm with
    | .exact => AzRat.toSciExact q o
    | .mode _ => (AzRat.toSciNumber q o).isSome
  expectEq "fmt_sci_valid" valid expected

/-- `length_after_point_in_small_base(q, b) = Some(n)` or `None`. -/
def checkRatLengthAfterPoint (line : String) : Verdict := do
  let (args, res) ← expect "a `length_after_point_in_small_base(q, b) = r` line"
    (functionCall line "length_after_point_in_small_base")
  let (q, b) ← match args with
    | [q, b] => pure (q, b)
    | _ => fail "length_after_point_in_small_base takes two arguments"
  let q ← expect "q" (parseAzRat q)
  let b ← parseUInt64 b
  let res ← expect "result" (parseOption res)
  let res ← match res with
    | some n => expect "n" ((parseNat n).map some)
    | none => pure none
  expectEq "length_after_point_in_small_base" (optionString (AzRat.lengthAfterPoint b q))
    (optionString res)

/-! ### Sums and products -/

/-- `name([x, …]) = r` for a fold `f` over a list of rationals: Malachite's `Rational::sum` and
`Rational::product`, printed with the list they consumed. -/
def checkRatListFold (name : String) (f : List AzRat → AzRat) (line : String) : Verdict := do
  let (args, res) ← expect s!"a `{name}([x, …]) = r` line" (functionCall line name)
  let xs ← match args with
    | [xs] => pure xs
    | _ => fail s!"{name} takes one list"
  let xs ← expect "list" (parseList xs >>= fun l => l.mapM parseAzRat)
  let r ← expect "result" (parseAzRat res)
  expectEq name (f xs) r

def checkRatSum : String → Verdict := checkRatListFold "sum" AzRat.sum

def checkRatProduct : String → Verdict := checkRatListFold "product" AzRat.product

/-- `x is a power of 2` or `x is not a power of 2`, for Malachite's `Rational::is_power_of_2`:
`AzRat.isPowerOfTwo`, whether `x = 2^k` for an integer `k`. -/
def checkRatIsPowerOf2 (line : String) : Verdict := do
  let pos := " is a power of 2"
  let neg := " is not a power of 2"
  let (x, expected) ←
    if line.endsWith neg then pure (dropRightChars line neg.length, false)
    else if line.endsWith pos then pure (dropRightChars line pos.length, true)
    else fail s!"not an `x{pos}` or `x{neg}` line"
  let x ← expect "x" (parseAzRat x)
  expectEq "is a power of 2" x.isPowerOfTwo expected


/-! ### Bernoulli numbers -/

/-- The single argument `n` of a `name(n) = …` line, and its result text. -/
def indexedCall (name : String) (line : String) : Except Failure (Nat × String) := do
  let (args, res) ← expect s!"a `{name}(n) = …` line" (functionCall line name)
  let n ← match args with
    | [n] => pure n
    | _ => fail s!"{name} takes one argument"
  let n ← expect "n" (parseNat n)
  pure (n, res)

/-- A list of rationals as Malachite prints a `Vec<Rational>`: `[a, b, …]`. -/
def parseAzRats (s : String) : Option (List AzRat) :=
  parseList s >>= fun xs => xs.mapM parseAzRat

/-- `bernoulli_number(n) = b`, for Malachite's `Rational::bernoulli_number(n)`. -/
def checkRatBernoulliNumber (line : String) : Verdict := do
  let (n, res) ← indexedCall "bernoulli_number" line
  let b ← expect "result" (parseAzRat res)
  expectEq "bernoulli_number" (AzRat.bernoulli n) b

/-- `even_bernoulli_numbers_prefix(m) = [B_2, …, B_{2m}]`, for Malachite's
`even_bernoulli_numbers_prefix(m)`. -/
def checkRatEvenBernoulliNumbersPrefix (line : String) : Verdict := do
  let (m, res) ← indexedCall "even_bernoulli_numbers_prefix" line
  let xs ← expect "list" (parseAzRats res)
  expectEq "even_bernoulli_numbers_prefix" (AzRat.bernoulliEvens m).toList xs

/-- `bernoulli_numbers_prefix(n) = [B_0, …, B_{n-1}]`, for Malachite's
`bernoulli_numbers_prefix(n)`: `B_0 = 1`, `B_1 = −1/2`, the other odd ones 0, and the even ones
from `bernoulliEvens`. -/
def checkRatBernoulliNumbersPrefix (line : String) : Verdict := do
  let (n, res) ← indexedCall "bernoulli_numbers_prefix" line
  let xs ← expect "list" (parseAzRats res)
  let evens := AzRat.bernoulliEvens (n / 2)
  let computed := (List.range n).map fun k =>
    if k = 0 then 1
    else if k = 1 then AzRat.bernoulli 1
    else if k % 2 = 1 then 0
    else evens.getD (k / 2 - 1) 0
  expectEq "bernoulli_numbers_prefix" computed xs

/-! ### Exhaustive generation -/

/-- `exhaustive_rationals()[i] = q`, and the positive, negative, non-negative, and nonzero forms:
the `i`-th value of Azurite's generators `rationalsGen`, `positiveRationalsGen`,
`negativeRationalsGen`, `nonnegativeRationalsGen`, and `nonzeroRationalsGen`, each of which carries
a proof that every value of its set occurs exactly once, in the Calkin–Wilf order of Malachite's
generators. -/
def checkRatExhaustiveIndexed (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `generator()[i] = q` line" (splitEquals line)
  let (name, idx) ← match lhs.splitOn "()[" with
    | [name, idx] =>
      if idx.endsWith "]" then pure (name, dropRightChars idx 1)
      else fail "not an indexed generator line"
    | _ => fail "not an indexed generator line"
  let i ← expect "index" (parseNat idx)
  let q ← expect "q" (parseAzRat rhs)
  let computed : Option AzRat ← match name with
    | "exhaustive_rationals" => pure (rationalsGen.gen i)
    | "exhaustive_positive_rationals" => pure ((positiveRationalsGen.gen i).map (·.val))
    | "exhaustive_negative_rationals" => pure ((negativeRationalsGen.gen i).map (·.val))
    | "exhaustive_non_negative_rationals" => pure ((nonnegativeRationalsGen.gen i).map (·.val))
    | "exhaustive_nonzero_rationals" => pure ((nonzeroRationalsGen.gen i).map (·.val))
    | _ => fail s!"unknown generator {name}"
  expectEq name (optionString (computed.map toString)) (optionString (some (toString q)))

end Azurite.Oracle
