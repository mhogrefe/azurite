/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzInt
import Azurite.Oracle.AzVector
import Azurite.Oracle.AzNatFloat
import Azurite.AzGaussianInt.Basic
import Azurite.AzGaussianInt.Arith
import Azurite.AzGaussianInt.Conversion
import Azurite.AzGaussianInt.ToString
import Azurite.AzGaussianInt.Parse
import Azurite.AzGaussianInt.Unary
import Azurite.AzGaussianInt.Pow
import Azurite.AzInt.Parity
import Azurite.AzNat.LogBase2
import Azurite.AzInt.ShiftLeft
import Azurite.AzNat.Gcd
import Azurite.AzNat.SqrtRem
import Azurite.AzInt.DivMod
import Azurite.ExhaustiveGenerator.Integers
import Azurite.ExhaustiveGenerator.FairPairs

/-!
# Checks for Malachite's `GaussianInteger` against `AzGaussianInt`

One check per line shape that a `GaussianInteger` conversion or comparison demo prints. Every Gaussian integer
Malachite prints is read with `parseAzGaussianInt`, which accepts only the canonical rendering:
the string must parse under Malachite's grammar and Azurite's `toString` must reproduce it, so a
non-canonical `Display` anywhere is caught by whichever check reads it. The correspondence between
the two libraries is documented on Malachite's "Malachite for Azurite Users: Gaussian Integers"
page.
-/

namespace Azurite.Oracle

open Azurite

/-! ### Parsing -/

/-- The imaginary coefficient of a string with no joining sign (`"i"`, `"-i"`, `"3i"`): an empty
or `+` coefficient is 1 and a lone `-` is -1. -/
def malachiteGaussianLoneCoefficient (s : String) : Option AzInt :=
  if s == "" || s == "+" then some 1
  else if s == "-" then some (-1)
  else malachiteParseInteger 10 s

/-- The imaginary coefficient after a joining sign, the sign included: a bare sign is ±1, and a
`+` before digits is dropped. -/
def malachiteGaussianJoinedCoefficient (s : String) : Option AzInt :=
  if s == "+" then some 1
  else if s == "-" then some (-1)
  else if s.startsWith "+" then malachiteParseInteger 10 (dropChars s 1)
  else malachiteParseInteger 10 s

/-- Malachite's `GaussianInteger::from_str`. Without a trailing `i` the whole string is the real
part. Otherwise, with the `i` removed, the joining sign is the last `+` or `-`, unless that is the
first character, where it is the imaginary coefficient's own sign; the parts on either side are
then read with `Integer`'s grammar, so any other sign character makes the parse fail. -/
def malachiteParseGaussianInteger (s : String) : Option AzGaussianInt :=
  let cs := s.toList
  if cs.getLast? != some 'i' then
    (malachiteParseInteger 10 s).map AzInt.toAzGaussianInt
  else
    let r := cs.dropLast
    let isSign := fun c => c == '+' || c == '-'
    let k? := ((List.range r.length).reverse.find? fun j => isSign (r.getD j ' ')).filter (· != 0)
    match k? with
    | none => do
      let im ← malachiteGaussianLoneCoefficient (String.ofList r)
      pure ⟨0, im⟩
    | some k => do
      let re ← malachiteParseInteger 10 (String.ofList (r.take k))
      let im ← malachiteGaussianJoinedCoefficient (String.ofList (r.drop k))
      pure ⟨re, im⟩

/-- A Gaussian integer as Malachite displays it: parsed under Malachite's grammar, and accepted
only if Azurite's `toString` reproduces the string exactly. -/
def parseAzGaussianInt (s : String) : Option AzGaussianInt := do
  let t := trim s
  let z ← malachiteParseGaussianInteger t
  guard (toString z == t)
  pure z

/-! ### Conversion -/

/-- `GaussianInteger::from(x) = z` for an `Integer` `x`: `AzInt.toAzGaussianInt`. -/
def checkGaussIntFromInteger (line : String) : Verdict := do
  let (args, res) ← expect "a `GaussianInteger::from(x) = z` line"
    (functionCall line "GaussianInteger::from")
  let x ← match args with
    | [x] => pure x
    | _ => fail "GaussianInteger::from takes one argument"
  let x ← expect "x" (parseAzInt x)
  let z ← expect "z" (parseAzGaussianInt res)
  expectEq "from" (AzInt.toAzGaussianInt x) z

/-- `GaussianInteger::from(x) = z` for a `Natural` `x`: `AzNat.toAzGaussianInt`. -/
def checkGaussIntFromNatural (line : String) : Verdict := do
  let (args, res) ← expect "a `GaussianInteger::from(x) = z` line"
    (functionCall line "GaussianInteger::from")
  let x ← match args with
    | [x] => pure x
    | _ => fail "GaussianInteger::from takes one argument"
  let x ← expect "x" (parseAzNat x)
  let z ← expect "z" (parseAzGaussianInt res)
  expectEq "from" (AzNat.toAzGaussianInt x) z

/-- `GaussianInteger::imaginary_from(x) = z` for an `Integer` or `Natural` `x`: `x` times `i`,
by `AzGaussianInt.mul`. -/
def checkGaussIntImaginaryFrom (line : String) : Verdict := do
  let (args, res) ← expect "a `GaussianInteger::imaginary_from(x) = z` line"
    (functionCall line "GaussianInteger::imaginary_from")
  let x ← match args with
    | [x] => pure x
    | _ => fail "GaussianInteger::imaginary_from takes one argument"
  let x ← expect "x" (parseAzInt x)
  let z ← expect "z" (parseAzGaussianInt res)
  expectEq "imaginary_from" (AzGaussianInt.i * AzInt.toAzGaussianInt x) z

/-- `T::try_from(z) = Ok(x)` or `Err(error)`, possibly borrowed, where the error is the unit
struct `errorName`. -/
def tryFromGaussianLine (line target errorName : String) :
    Except Failure (AzGaussianInt × Option String) := do
  let (args, res) ← expect s!"a `{target}::try_from(z) = r` line"
    (functionCall line s!"{target}::try_from")
  let z ← match args with
    | [z] => pure z
    | _ => fail "try_from takes one argument"
  let z ← expect "z" (parseAzGaussianInt z)
  let res ← if res == s!"Err({errorName})" then pure none
    else if res.startsWith "Ok(" && res.endsWith ")" then
      pure (some (trim (dropRightChars (dropChars res 3) 1)))
    else fail s!"not an `Ok(x)` or `Err({errorName})` result"
  pure (z, res)

/-- `Integer::try_from(z) = Ok(x)` or `Err(IntegerFromGaussianIntegerError)`:
`AzGaussianInt.toAzInt?`. -/
def checkIntegerTryFromGaussInt (line : String) : Verdict := do
  let (z, res) ← tryFromGaussianLine line "Integer" "IntegerFromGaussianIntegerError"
  let res ← match res with
    | some x => some <$> expect "x" (parseAzInt x)
    | none => pure none
  expectEq "try_from" (optionString z.toAzInt?) (optionString res)

/-- `Natural::try_from(z) = Ok(x)` or `Err(NaturalFromGaussianIntegerError)`:
`AzGaussianInt.toAzNat?`. -/
def checkNaturalTryFromGaussInt (line : String) : Verdict := do
  let (z, res) ← tryFromGaussianLine line "Natural" "NaturalFromGaussianIntegerError"
  let res ← match res with
    | some x => some <$> expect "x" (parseAzNat x)
    | none => pure none
  expectEq "try_from" (optionString z.toAzNat?) (optionString res)

/-- `z is a <property>` or `z is not a <property>`, for the sentence shapes the predicate demos
print, checked against `f`. -/
def checkGaussIntPredicate (yes no : String) (f : AzGaussianInt → Bool) (line : String) :
    Verdict := do
  let line := trim line
  let (z, printed) ← if line.endsWith s!" {no}" then
      pure (dropRightChars line (no.length + 1), false)
    else if line.endsWith s!" {yes}" then
      pure (dropRightChars line (yes.length + 1), true)
    else fail s!"not a `z {yes}` or `z {no}` line"
  let z ← expect "z" (parseAzGaussianInt z)
  expectEq yes (f z) printed

/-! ### Strings -/

/-- A bare `z`, as the `to_string` demos print it: Malachite's grammar reads it, and
`AzGaussianInt.toString` must reproduce it. -/
def checkGaussIntToString (line : String) : Verdict := do
  let z ← expect "a Gaussian integer under Malachite's grammar"
    (malachiteParseGaussianInteger (trim line))
  expectEq "to_string" (toString z) (trim line)

/-- `GaussianInteger::from_str("s") = Ok(z)` or `Err(())`, the string in Rust's `Debug` form.
The result must be what `malachiteParseGaussianInteger` gives; where Azurite's own
`AzGaussianInt.parse`, whose grammar differs at the edges, also accepts the string, the two
values must agree as well. -/
def checkGaussIntFromStr (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `GaussianInteger::from_str(s) = r` line" (splitEquals line)
  let prefix_ := "GaussianInteger::from_str("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a from_str call"
  let s ← expect "a Rust string literal"
    (parseRustString (dropRightChars (dropChars lhs prefix_.length) 1))
  let res ← match parseResult rhs with
    | some (some z) => some <$> expect "z" (parseAzGaussianInt z)
    | some none => pure none
    | none => fail "not an `Ok(z)` or `Err(())` result"
  let expected := malachiteParseGaussianInteger s
  expectEq "from_str" (resultString expected) (resultString res)
  match expected, AzGaussianInt.parse s with
  | some z, some w =>
    if z != w then disagree s!"from_str: Azurite's parse gives {w}, Malachite's grammar {z}"
    else pure ()
  | _, _ => pure ()

/-! ### Comparison -/

/-- `x < y`, `x = y`, or `x > y` from the `ComparableGaussianInteger` demo: the lexicographic
order, real parts first and then imaginary parts, by `AzInt.compare`. -/
def checkGaussIntCmp (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let x ← expect "x" (parseAzGaussianInt x)
  let y ← expect "y" (parseAzGaussianInt y)
  let c := match AzInt.compare x.re y.re with
    | .eq => AzInt.compare x.im y.im
    | c => c
  expectEq "cmp" (orderingName c) (orderingName o)

/-- For the polar order, whether a nonzero Gaussian integer has its argument in `(0, π]` (a positive
imaginary part, or a zero imaginary part and a negative real part) rather than in `(-π, 0]`. -/
def polarUpper (z : AzGaussianInt) : Bool :=
  match AzInt.compare z.im 0 with
  | .gt => true
  | .lt => false
  | .eq => AzInt.compare z.re 0 == .lt

/-- The polar order of Malachite's `PolarComparableGaussianInteger`: norms first, then arguments in
`(-π, π]`. Arguments are compared by half-plane, `(-π, 0]` before `(0, π]`, and within a half-plane,
where any two arguments differ by less than `π`, by the sign of the cross product
`x.re * y.im - x.im * y.re`, which is positive exactly when `y` is counterclockwise from `x`. -/
def polarCompare (x y : AzGaussianInt) : Ordering :=
  match AzNat.compare x.absSquared y.absSquared with
  | .eq =>
    if AzNat.compare x.absSquared 0 == .eq then .eq
    else
      let ux := polarUpper x
      let uy := polarUpper y
      if ux == uy then AzInt.compare 0 (x.re * y.im - x.im * y.re)
      else if uy then .lt
      else .gt
  | c => c

/-- `PolarComparableGaussianIntegerRef(&x).cmp(&PolarComparableGaussianIntegerRef(&y))`, printed as
`x < y`, `x = y`, or `x > y`. -/
def checkGaussIntPolarCmp (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let x ← expect "x" (parseAzGaussianInt x)
  let y ← expect "y" (parseAzGaussianInt y)
  expectEq "polar_cmp" (orderingName (polarCompare x y)) (orderingName o)

/-- The squared absolute value of an integer, `|x|²`, for comparing it with `absSquared`. -/
def azIntAbsSquared (x : AzInt) : AzNat := AzNat.mul x.abs x.abs

/-- `|x| < |y|` and so on for two Gaussian integers: their `absSquared` compared. -/
def checkGaussIntCmpAbs (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let x ← expect "x" (parseAzGaussianInt (← unbar true x))
  let y ← expect "y" (parseAzGaussianInt (← unbar true y))
  expectEq "cmp_abs" (orderingName (AzNat.compare x.absSquared y.absSquared)) (orderingName o)

/-- `|x| = |y|` or `|x| ≠ |y|` for two Gaussian integers: their `absSquared` compared. -/
def checkGaussIntEqAbs (line : String) : Verdict := do
  let (x, y, e) ← equalityLine line
  let x ← expect "x" (parseAzGaussianInt (← unbar true x))
  let y ← expect "y" (parseAzGaussianInt (← unbar true y))
  expectEq "eq_abs" (x.absSquared == y.absSquared) e

/-- An `Integer`, a `Natural`, or a primitive integer, as Malachite prints it. -/
def parseIntegerOperand (natural : Bool) (s : String) : Option AzInt :=
  if natural then (parseAzNat s).map AzNat.toAzInt else parseAzInt s

/-- The Gaussian integer and the other operand of a two-operand line, in that order. -/
def gaussFirst (first : Bool) (x y : String) : String × String := if first then (x, y) else (y, x)

/-- `z = x` or `z ≠ x` (or the reverse, `first := false`) for an integer operand `x`: `z` equals
`AzInt.toAzGaussianInt x`. -/
def checkGaussIntEqInteger (natural first : Bool) (line : String) : Verdict := do
  let (a, b, e) ← equalityLine line
  let (z, x) := gaussFirst first a b
  let z ← expect "z" (parseAzGaussianInt z)
  let x ← expect "x" (parseIntegerOperand natural x)
  expectEq "partial_eq" (z == AzInt.toAzGaussianInt x) e

/-- `|z| = |x|` or `|z| ≠ |x|` (or the reverse) for an integer operand: `absSquared z` against
`|x|²`. -/
def checkGaussIntEqAbsInteger (natural first : Bool) (line : String) : Verdict := do
  let (a, b, e) ← equalityLine line
  let (z, x) := gaussFirst first (← unbar true a) (← unbar true b)
  let z ← expect "z" (parseAzGaussianInt z)
  let x ← expect "x" (parseIntegerOperand natural x)
  expectEq "eq_abs" (z.absSquared == azIntAbsSquared x) e

/-- `|z| < |x|` and so on (or the reverse) for an integer operand: `absSquared z` compared with
`|x|²`. -/
def checkGaussIntCmpAbsInteger (natural first : Bool) (line : String) : Verdict := do
  let (a, b, o) ← comparisonLine line
  let (z, x) := gaussFirst first (← unbar true a) (← unbar true b)
  let z ← expect "z" (parseAzGaussianInt z)
  let x ← expect "x" (parseIntegerOperand natural x)
  let c := AzNat.compare z.absSquared (azIntAbsSquared x)
  let c := if first then c else c.swap
  expectEq "partial_cmp_abs" (orderingName c) (orderingName o)

/-- A primitive float as Malachite prints it, by value: `NaN`, an infinity, or the exact rational
value of the float the printed decimal denotes. -/
inductive PrimFloatValue where
  | nan
  | infinite
  | finite (q : AzRat)

def parsePrimFloatValue (fmt : BinaryFormat) (s : String) : Option PrimFloatValue := do
  let v ← parsePrimitiveFloat fmt s
  if v.isNaN then pure .nan
  else match AzBigExpFloat.toAzRat? v with
    | some q => pure (.finite q)
    | none => pure .infinite

/-- `z = f` or `z ≠ f` (or the reverse): `z` is real and its real part is `f`'s value. -/
def checkGaussIntEqFloat (fmt : BinaryFormat) (first : Bool) (line : String) : Verdict := do
  let (a, b, e) ← equalityLine line
  let (z, f) := gaussFirst first a b
  let z ← expect "z" (parseAzGaussianInt z)
  let f ← expect s!"an {fmt.name}" (parsePrimFloatValue fmt f)
  let eq := match f with
    | .finite q => z.im == 0 && AzRat.cmp (AzInt.toAzRat z.re) q == .eq
    | _ => false
  expectEq "partial_eq" eq e

/-- `|z| = |f|` or `|z| ≠ |f|` (or the reverse): `absSquared z` against `f²`, exactly. -/
def checkGaussIntEqAbsFloat (fmt : BinaryFormat) (first : Bool) (line : String) : Verdict := do
  let (a, b, e) ← equalityLine line
  let (z, f) := gaussFirst first (← unbar true a) (← unbar true b)
  let z ← expect "z" (parseAzGaussianInt z)
  let f ← expect s!"an {fmt.name}" (parsePrimFloatValue fmt f)
  let eq := match f with
    | .finite q => AzRat.cmp (AzNat.toAzRat z.absSquared) (q * q) == .eq
    | _ => false
  expectEq "eq_abs" eq e

/-- `|z| < |f|` and so on (or the reverse), or `|z| and |f| are incomparable` for a `NaN`:
`absSquared z` against `f²`, exactly, and every Gaussian integer below an infinity. -/
def checkGaussIntCmpAbsFloat (fmt : BinaryFormat) (first : Bool) (line : String) : Verdict := do
  let line := trim line
  let suffix := " are incomparable"
  let (a, b, o) ← if line.endsWith suffix then
      match (dropRightChars line suffix.length).splitOn " and " with
      | [a, b] => pure (a, b, (none : Option Ordering))
      | _ => fail "not an `|x| and |y| are incomparable` line"
    else do
      let (a, b, o) ← comparisonLine line
      pure (a, b, some o)
  let (z, f) := gaussFirst first (← unbar true a) (← unbar true b)
  let z ← expect "z" (parseAzGaussianInt z)
  let f ← expect s!"an {fmt.name}" (parsePrimFloatValue fmt f)
  let c : Option Ordering := match f with
    | .nan => none
    | .infinite => some .lt
    | .finite q => some (AzRat.cmp (AzNat.toAzRat z.absSquared) (q * q))
  let c := if first then c else c.map Ordering.swap
  let name := fun (c : Option Ordering) => c.elim "incomparable" orderingName
  expectEq "partial_cmp_abs" (name c) (name o)

/-! ### Logic -/

/-- `significant_bits(z) = n` or `max_significant_bits(z) = n`: the sum, or the larger, of the
significant-bit counts of the absolute values of the real and imaginary parts, by `AzInt.size`. -/
def checkGaussIntSignificantBits (max : Bool) (line : String) : Verdict := do
  let name := if max then "max_significant_bits" else "significant_bits"
  let (args, res) ← expect s!"a `{name}(z) = n` line" (functionCall line name)
  let z ← match args with
    | [z] => pure z
    | _ => fail s!"{name} takes one argument"
  let z ← expect "z" (parseAzGaussianInt z)
  let n ← expect "n" (parseNat res)
  let (a, b) := (AzInt.size z.re, AzInt.size z.im)
  expectEq name (if max then Nat.max a b else a + b) n

/-! ### Arithmetic -/

/-- An arithmetic demo line, taken apart: the operation, its operands, and the printed result.
Every line shape the `GaussianInteger` arithmetic demos print is reduced to this:
`(x) + (y) = z` and the other infix operators (with or without `&` borrows), `(x).name(args) = r`,
`x := a; x op= b; x = r`, `x := a; x.name_assign(args); x = r`,
`x := a; x.div_assign_rem(b) = r; x = q`, `-(x) = r`, `conjugate(x) = r`, `|x|^2 = r`,
`(x) ^ 2 = r`, `sum([…]) = r`, `product([…]) = r`, `GaussianInteger::power_of_2(k) = r`, and the
predicate lines `x is a unit` and `x is a power of 2` (and their negations). -/
structure GaussLine where
  op : String
  args : List String
  res : String

/-- The infix operators and the names the checks use for them. -/
def gaussInfixOps : List (String × String) :=
  [(" << ", "shl"), (" >> ", "shr"), (" + ", "add"), (" - ", "sub"), (" * ", "mul"),
    (" / ", "div"), (" % ", "rem")]

/-- `name(a, b, …)` as the name and the operands, borrow markers removed. -/
def splitCall (s : String) : Option (String × List String) := do
  match s.splitOn "(" with
  | name :: _ =>
    guard (s.endsWith ")")
    let inner := dropRightChars (dropChars s (name.length + 1)) 1
    pure (name, if (trim inner).isEmpty then [] else (inner.splitOn ", ").map stripRef)
  | [] => none

def parseGaussLine (line : String) : Option GaussLine := do
  let line := trim line
  let pred := fun (yes no op : String) =>
    if line.endsWith no then some ⟨op, [dropRightChars line no.length], "false"⟩
    else if line.endsWith yes then some ⟨op, [dropRightChars line yes.length], "true"⟩
    else none
  if let some l := pred " is a unit" " is not a unit" "is_unit" then return l
  if let some l := pred " is a power of 2" " is not a power of 2" "is_power_of_2" then return l
  if line.startsWith "x := " then
    match line.splitOn "; " with
    | [a, stmt, r] =>
      let a := dropChars a 5
      guard (r.startsWith "x = ")
      let r := dropChars r 4
      if stmt.startsWith "x.div_assign_rem(" then
        let (call, rem) ← splitEquals stmt
        let (_, args) ← splitCall (dropChars call 2)
        return ⟨"div_rem", a :: args, s!"({r}, {rem})"⟩
      if stmt.startsWith "x." then
        let (name, args) ← splitCall (dropChars stmt 2)
        guard (name.endsWith "_assign")
        return ⟨dropRightChars name 7, a :: args, r⟩
      let ops := [("x <<= ", "shl"), ("x >>= ", "shr"), ("x += ", "add"), ("x -= ", "sub"),
        ("x *= ", "mul"), ("x /= ", "div"), ("x %= ", "rem")]
      match ops.find? (fun (p, _) => stmt.startsWith p) with
      | some (p, op) => return ⟨op, [a, stripRef (dropChars stmt p.length)], r⟩
      | none => none
    | _ => none
  let (lhs, res) ← splitEquals line
  for ty in ["GaussianInteger::", "GaussianRational::"] do
    if lhs.startsWith (ty ++ "power_of_2(") then
      let (_, args) ← splitCall (dropChars lhs ty.length)
      return ⟨"power_of_2", args, res⟩
  if lhs.startsWith "sum(" || lhs.startsWith "product(" || lhs.startsWith "conjugate(" then
    let name := (lhs.splitOn "(").head!
    return ⟨name, [stripRef (dropRightChars (dropChars lhs (name.length + 1)) 1)], res⟩
  if lhs.startsWith "-(" then return ⟨"neg", [stripRef (dropChars lhs 1)], res⟩
  if lhs.startsWith "|" && lhs.endsWith "|^2" then
    return ⟨"abs_squared", [stripRef (dropRightChars (dropChars lhs 1) 3)], res⟩
  if lhs.endsWith " ^ 2" then return ⟨"square", [stripRef (dropRightChars lhs 4)], res⟩
  for (sym, op) in gaussInfixOps do
    if let [a, b] := lhs.splitOn sym then return ⟨op, [stripRef a, stripRef b], res⟩
  match lhs.splitOn ")." with
  | [recv, call] =>
    let (name, args) ← splitCall call
    return ⟨name, stripRef (recv ++ ")") :: args, res⟩
  | _ => none

/-- The four units `1, i, -1, -i`, as `i^k`. -/
def iPow (k : Nat) : AzGaussianInt := AzGaussianInt.pow AzGaussianInt.i (k % 4)

def azIntPos (a : AzInt) : Bool := AzInt.compare a 0 == .gt

/-- Canonical unit form: zero, or real part positive and imaginary part in `(-re, re]`. -/
def isCanonicalUnitForm (z : AzGaussianInt) : Bool :=
  z == 0 || (azIntPos z.re && AzInt.compare (-z.re) z.im == .lt &&
    AzInt.compare z.im z.re != .gt)

/-- The `k ∈ {0, 1, 2, 3}` with `z i^k` in canonical unit form, and 0 for zero. -/
def canonicalUnitIPow (z : AzGaussianInt) : Nat :=
  ((List.range 4).find? fun k => isCanonicalUnitForm (z * iPow k)).getD 0

def canonicalize (z : AzGaussianInt) : AzGaussianInt := z * iPow (canonicalUnitIPow z)

/-- The content `gcd(|a|, |b|)`. -/
def gaussContent (z : AzGaussianInt) : AzNat := AzNat.gcd z.re.abs z.im.abs

/-- The primitive part, `z` divided by its content, and zero for zero. -/
def gaussPrimitivePart (z : AzGaussianInt) : AzGaussianInt :=
  if z == 0 then 0
  else
    let g := (gaussContent z).toAzInt
    ⟨AzInt.fdiv z.re g, AzInt.fdiv z.im g⟩

/-- The quotient nearest to `x / y`, each part rounded to the nearest integer with ties rounded
up: `⌊x ȳ / N(y) + (1 + i) / 2⌋`, computed as `⌊(2 Re(x ȳ) + N) / 2N⌋` and likewise for the
imaginary part, with `AzInt.fdiv`. `y` must be nonzero. -/
def nearestQuotient (x y : AzGaussianInt) : AzGaussianInt :=
  let p := x * AzGaussianInt.conj y
  let n := y.absSquared.toAzInt
  ⟨AzInt.fdiv (p.re + p.re + n) (n + n), AzInt.fdiv (p.im + p.im + n) (n + n)⟩

/-- The Euclidean algorithm with `nearestQuotient`, whose remainder has at most half the norm of
the divisor, so that it terminates; the result is then put in canonical unit form. -/
partial def gaussGcd (a b : AzGaussianInt) : AzGaussianInt :=
  if b == 0 then canonicalize a else gaussGcd b (a - nearestQuotient a b * b)

/-- The principal square root, or `none`: if `z = (x + yi)^2` then `N(z)` is a square `s^2`,
`x^2 = (s + a) / 2` and `y^2 = (s - a) / 2`, and `2xy = b` fixes the sign of `y` for `x ≥ 0`. The
candidate is accepted only if it squares to `z`. -/
def gaussSqrt (z : AzGaussianInt) : Option AzGaussianInt := do
  if z == 0 then return 0
  let (s, r) := AzNat.sqrtRem z.absSquared
  guard (r == 0)
  let s := s.toAzInt
  let half := fun (t : AzInt) => do
    let (q, m) := AzInt.fdivMod t 2
    guard (m == 0)
    let (w, rem) := AzNat.sqrtRem q.abs
    guard (rem == 0 && AzInt.compare q 0 != .lt)
    pure w.toAzInt
  let x ← half (s + z.re)
  let y ← half (s - z.re)
  let y := if AzInt.compare z.im 0 == .lt then -y else y
  let w : AzGaussianInt := ⟨x, y⟩
  guard (w * w == z)
  pure w

/-- The lexicographic order on `(re, im)`, in which `checked_sqrts` lists the roots. -/
def gaussLexLe (a b : AzGaussianInt) : Bool :=
  match AzInt.compare a.re b.re with
  | .lt => true
  | .gt => false
  | .eq => AzInt.compare a.im b.im != .gt

def gaussListString (l : List AzGaussianInt) : String :=
  "[" ++ ", ".intercalate (l.map toString) ++ "]"

/-- The expected result of an arithmetic line, rendered as Malachite prints it, from the operands
as Azurite reads them. -/
def gaussArithExpected (l : GaussLine) : Except Failure String := do
  let z := fun (s : String) => expect "a Gaussian integer" (parseAzGaussianInt s)
  let n := fun (s : String) => expect "a natural" (parseNat s)
  match l.op, l.args with
  | "add", [a, b] => return toString ((← z a) + (← z b))
  | "sub", [a, b] => return toString ((← z a) - (← z b))
  | "mul", [a, b] => return toString ((← z a) * (← z b))
  | "neg", [a] => return toString (-(← z a))
  | "conjugate", [a] => return toString (AzGaussianInt.conj (← z a))
  | "square", [a] => return toString (AzGaussianInt.square (← z a))
  | "pow", [a, k] => return toString (AzGaussianInt.pow (← z a) (← n k))
  | "abs_squared", [a] => return toString (← z a).absSquared
  | "mul_i", [a] => return toString (AzGaussianInt.i * (← z a))
  | "div_i", [a] => return toString (iPow 3 * (← z a))
  | "mul_i_pow", [a, k] => return toString (iPow (← n k) * (← z a))
  | "shl", [a, k] =>
    let a ← z a
    let k ← n k
    return toString (AzGaussianInt.mk (a.re <<< k) (a.im <<< k))
  | "power_of_2", [k] => return toString (AzGaussianInt.mk ((1 : AzInt) <<< (← n k)) 0)
  | "sum", [xs] =>
    let xs ← expect "a list" (parseList xs)
    return toString ((← xs.mapM z).foldl (· + ·) 0)
  | "product", [xs] =>
    let xs ← expect "a list" (parseList xs)
    return toString ((← xs.mapM z).foldl (· * ·) 1)
  | "is_unit", [a] =>
    let a ← z a
    return toString ((List.range 4).any fun k => a == iPow k)
  | "is_power_of_2", [a] =>
    let a ← z a
    return toString (a.im == 0 && azIntPos a.re && AzNat.isPowerOfTwo a.re.abs)
  | "to_height", [a] | "into_height", [a] | "height_ref", [a] =>
    let a ← z a
    return toString (Nat.max a.re.abs.toNat a.im.abs.toNat)
  | "height_significant_bits", [a] =>
    let a ← z a
    return toString (Nat.max (AzInt.size a.re) (AzInt.size a.im))
  | "canonical_unit_i_pow", [a] => return toString (canonicalUnitIPow (← z a))
  | "canonicalize_unit", [a] | "canonicalize_gaussian_unit", [a] =>
    return toString (canonicalize (← z a))
  | "content", [a] => return toString (gaussContent (← z a))
  | "primitive_part", [a] => return toString (gaussPrimitivePart (← z a))
  | "canonical_primitive_part", [a] =>
    return toString (canonicalize (gaussPrimitivePart (← z a)))
  | "content_and_primitive_part", [a] =>
    let a ← z a
    return s!"({gaussContent a}, {gaussPrimitivePart a})"
  | "content_and_canonical_primitive_part", [a] =>
    let a ← z a
    return s!"({gaussContent a}, {canonicalize (gaussPrimitivePart a)})"
  | "div", [a, b] => return toString (nearestQuotient (← z a) (← z b))
  | "rem", [a, b] =>
    let (a, b) := (← z a, ← z b)
    return toString (a - nearestQuotient a b * b)
  | "div_rem", [a, b] =>
    let (a, b) := (← z a, ← z b)
    let q := nearestQuotient a b
    return s!"({q}, {a - q * b})"
  | "checked_div", [a, b] =>
    let (a, b) := (← z a, ← z b)
    return optionString (if b == 0 then none else some (nearestQuotient a b))
  | "gcd", [a, b] => return toString (gaussGcd (← z a) (← z b))
  | "checked_sqrt", [a] => return optionString (gaussSqrt (← z a))
  | "checked_sqrts", [a] =>
    let a ← z a
    return gaussListString <| match gaussSqrt a with
      | none => []
      | some w => if w == 0 then [w] else if gaussLexLe (-w) w then [-w, w] else [w, -w]
  | op, _ => fail s!"no check for `{op}` lines"

/-- An arithmetic line of the `GaussianInteger` demos. `div_exact` is checked by multiplying back:
the quotient times the divisor must be the dividend. -/
def checkGaussIntArithmetic (line : String) : Verdict := do
  let l ← expect "a GaussianInteger arithmetic line" (parseGaussLine line)
  if l.op == "div_exact" then
    match l.args with
    | [a, b] =>
      let a ← expect "x" (parseAzGaussianInt a)
      let b ← expect "y" (parseAzGaussianInt b)
      let q ← expect "q" (parseAzGaussianInt l.res)
      if b == 0 || q * b != a then disagree s!"div_exact: {q} times {b} is not {a}"
      else .ok ()
    | _ => fail "div_exact takes two operands"
  else
    expectEq l.op (← gaussArithExpected l) (trim l.res)

/-! ### Factorization -/

/-- Whether `(q, k)` is the result of removing the largest power of `1 + i` from `x`: `(0, 0)` for
zero, and otherwise `q · (1 + i)^k = x`, by `AzGaussianInt.pow` and `mul`, with `q` not divisible
by `1 + i`, which holds exactly when `re q + im q` is odd. These two conditions determine `q` and
`k`. -/
def removeOnePlusIHolds (x q : AzGaussianInt) (k : Nat) : Bool :=
  if x == 0 then q == 0 && k == 0
  else q * AzGaussianInt.pow ⟨1, 1⟩ k == x && AzInt.isOdd (q.re + q.im)

/-- `(x).remove_one_plus_i() = (q, k)`, or `x := x; x.remove_one_plus_i_assign() = k; x = q`. -/
def checkGaussIntRemoveOnePlusI (line : String) : Verdict := do
  let (x, q, k) ← if line.startsWith "x := " then
      match (dropChars line 5).splitOn "; x.remove_one_plus_i_assign() = " with
      | [x, rest] =>
        match rest.splitOn "; x = " with
        | [k, q] => pure (x, q, k)
        | _ => fail "not a remove_one_plus_i_assign line"
      | _ => fail "not a remove_one_plus_i_assign line"
    else
      match line.splitOn ").remove_one_plus_i() = (" with
      | [x, rest] =>
        if !(x.startsWith "(" && rest.endsWith ")") then fail "not a remove_one_plus_i line"
        match (dropRightChars rest 1).splitOn ", " with
        | [q, k] => pure (dropChars x 1, q, k)
        | _ => fail "not a remove_one_plus_i line"
      | _ => fail "not a remove_one_plus_i line"
  let x ← expect "x" (parseAzGaussianInt x)
  let q ← expect "q" (parseAzGaussianInt q)
  let k ← expect "k" (parseNat k)
  if removeOnePlusIHolds x q k then .ok ()
  else disagree s!"remove_one_plus_i: ({q}, {k}) is not {x} with the largest power of 1+i removed"

/-! ### Exhaustive generation -/

/-- `exhaustive_gaussian_integers()[i] = z`, and the real and imaginary forms: the `i`-th value of
Azurite's generators. The real and imaginary generators are `integersGen` (`0, 1, −1, 2, −2, …`)
mapped by `AzInt.toAzGaussianInt` and by that times `i`; the full generator is the fair pair
generator on `AzInt × AzInt`, read as (imaginary part, real part), as Malachite builds it from
`exhaustive_pairs_from_single`. -/
def checkGaussIntExhaustiveIndexed (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `generator()[i] = z` line" (splitEquals line)
  let (name, idx) ← match lhs.splitOn "()[" with
    | [name, idx] =>
      if idx.endsWith "]" then pure (name, dropRightChars idx 1)
      else fail "not an indexed generator line"
    | _ => fail "not an indexed generator line"
  let i ← expect "index" (parseNat idx)
  let z ← expect "z" (parseAzGaussianInt rhs)
  let computed : Option AzGaussianInt ← match name with
    | "exhaustive_real_gaussian_integers" =>
      pure ((integersGen.gen i).map AzInt.toAzGaussianInt)
    | "exhaustive_imaginary_gaussian_integers" =>
      pure ((integersGen.gen i).map fun x => AzGaussianInt.i * AzInt.toAzGaussianInt x)
    | "exhaustive_gaussian_integers" =>
      pure (((inferInstance : ExhaustiveGenerator (AzInt × AzInt)).gen i).map
        fun (im, re) => ⟨re, im⟩)
    | _ => fail s!"unknown generator {name}"
  expectEq name (optionString computed) (optionString (some z))

/-- The comparison checks of Gaussian integers against `Integer`s, `Natural`s, primitive integers
(read by the `Integer` modes), and primitive floats; each with `_rev` for the other operand
first. -/
def gaussIntComparisonChecks : List (String × (String → Verdict)) :=
  [("integer", false), ("natural", true)].flatMap (fun (t, natural) =>
    [(s!"az_gauss_int_eq_{t}", checkGaussIntEqInteger natural true),
      (s!"az_gauss_int_eq_{t}_rev", checkGaussIntEqInteger natural false),
      (s!"az_gauss_int_eq_abs_{t}", checkGaussIntEqAbsInteger natural true),
      (s!"az_gauss_int_eq_abs_{t}_rev", checkGaussIntEqAbsInteger natural false),
      (s!"az_gauss_int_cmp_abs_{t}", checkGaussIntCmpAbsInteger natural true),
      (s!"az_gauss_int_cmp_abs_{t}_rev", checkGaussIntCmpAbsInteger natural false)]) ++
  [binary32, binary64].flatMap fun fmt =>
    [(s!"az_gauss_int_eq_float_{fmt.name}", checkGaussIntEqFloat fmt true),
      (s!"az_gauss_int_eq_float_{fmt.name}_rev", checkGaussIntEqFloat fmt false),
      (s!"az_gauss_int_eq_abs_float_{fmt.name}", checkGaussIntEqAbsFloat fmt true),
      (s!"az_gauss_int_eq_abs_float_{fmt.name}_rev", checkGaussIntEqAbsFloat fmt false),
      (s!"az_gauss_int_cmp_abs_float_{fmt.name}", checkGaussIntCmpAbsFloat fmt true),
      (s!"az_gauss_int_cmp_abs_float_{fmt.name}_rev", checkGaussIntCmpAbsFloat fmt false)]

end Azurite.Oracle
