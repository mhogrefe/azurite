/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Oracle.AzGaussianInt
import Azurite.Oracle.AzRat
import Azurite.AzGaussianRat.Basic
import Azurite.AzGaussianRat.Construct
import Azurite.AzGaussianRat.Parts
import Azurite.AzGaussianRat.Parse
import Azurite.AzGaussianRat.ToString
import Azurite.AzGaussianRat.Pow
import Azurite.ExhaustiveGenerator.FairPairs
import Azurite.ExhaustiveGenerator.Rationals
import Azurite.AzRat.Compare
import Azurite.AzGaussianRat.Unary
import Azurite.AzGaussianRat.Arith
import Azurite.AzGaussianRat.Conversion

/-!
# Checks for Malachite's `GaussianRational` against `AzGaussianRat`

One check per line shape that a `GaussianRational` demo prints. Every Gaussian rational Malachite
prints is read with `parseAzGaussianRat`, which accepts only the canonical rendering: Azurite's
parser must read it and Azurite's `toString` must reproduce it exactly, so a non-canonical
`Display` anywhere is caught by whichever check reads it. The correspondence between the two
libraries is documented on Malachite's "Malachite for Azurite Users: Gaussian Rationals" page.
-/

namespace Azurite.Oracle

open Azurite

/-- A Gaussian rational as Malachite displays it: read by `AzGaussianRat.parse`, and accepted only
if Azurite's `toString` reproduces the string exactly. -/
def parseAzGaussianRat (s : String) : Option AzGaussianRat := do
  let t := trim s
  let z ← AzGaussianRat.parse t
  guard (toString z == t)
  pure z

/-- The numerator and denominator, and the real and imaginary parts, of a `GaussianRational`, in
both directions, and the three `mutate_*` functions:

* `(x).numerator_ref() = n`, `(x).denominator_ref() = d`, and
  `(x).into_numerator_and_denominator() = (n, d)`: the `num` and `den` fields;
* `GaussianRational::from_numerator_and_denominator(n, d) = x`: `AzGaussianRat.ofNumDen`;
* `(x).real() = r`, `(x).imaginary() = r`, and `(x).into_real_and_imaginary() = (r, s)`:
  `AzGaussianRat.re` and `im`;
* `GaussianRational::from_real_and_imaginary(r, s) = x`: `AzGaussianRat.ofParts`;
* `x := x; x.mutate_numerator(|n| *n = n'); x = y`, and the `mutate_denominator` and
  `mutate_numerator_and_denominator` forms: `ofNumDen` of the new numerator and the old
  denominator, the old numerator and the new denominator, or both new ones.

Each result is rendered as Azurite would print it and compared with Malachite's text. -/
def checkGaussRatParts (line : String) : Verdict := do
  let q := fun (s : String) => expect "a Gaussian rational" (parseAzGaussianRat s)
  let gi := fun (s : String) => expect "a Gaussian integer" (parseAzGaussianInt s)
  let nat := fun (s : String) => expect "a natural" (parseAzNat s)
  let rat := fun (s : String) => expect "a rational" (parseAzRat s)
  if line.startsWith "x := " then
    match line.splitOn "; " with
    | x :: rest@(_ :: _ :: _) =>
      let r := rest.getLast!
      let stmt := "; ".intercalate rest.dropLast
      let x ← q (dropChars x 5)
      if !r.startsWith "x = " then fail "not a mutate line"
      let r := dropChars r 4
      let n := "x.mutate_numerator(|n| *n = "
      let d := "x.mutate_denominator(|d| *d = "
      let nd := "x.mutate_numerator_and_denominator(|n, d| { *n = "
      if stmt.startsWith n && stmt.endsWith ")" then
        let n' ← gi (dropRightChars (dropChars stmt n.length) 1)
        expectEq "mutate_numerator" (toString (AzGaussianRat.ofNumDen n' x.den)) r
      else if stmt.startsWith d && stmt.endsWith ")" then
        let d' ← nat (dropRightChars (dropChars stmt d.length) 1)
        if d' == 0 then fail "a zero denominator"
        expectEq "mutate_denominator" (toString (AzGaussianRat.ofNumDen x.num d')) r
      else if stmt.startsWith nd && stmt.endsWith " })" then
        match (dropRightChars (dropChars stmt nd.length) 3).splitOn "; *d = " with
        | [n', d'] =>
          let (n', d') := (← gi n', ← nat d')
          if d' == 0 then fail "a zero denominator"
          expectEq "mutate_numerator_and_denominator" (toString (AzGaussianRat.ofNumDen n' d')) r
        | _ => fail "not a mutate_numerator_and_denominator line"
      else fail "not a mutate line"
    | _ => fail "not a mutate line"
  else
    let (lhs, res) ← expect "an `f(…) = r` line" (splitEquals line)
    if let some (args, _) := functionCall line "GaussianRational::from_numerator_and_denominator" then
      match args with
      | [n, d] =>
        let (n, d) := (← gi n, ← nat d)
        if d == 0 then fail "a zero denominator"
        return ← expectEq "from_numerator_and_denominator" (toString (AzGaussianRat.ofNumDen n d)) res
      | _ => fail "from_numerator_and_denominator takes two arguments"
    if let some (args, _) := functionCall line "GaussianRational::from_real_and_imaginary" then
      match args with
      | [a, b] =>
        return ← expectEq "from_real_and_imaginary"
          (toString (AzGaussianRat.ofParts (← rat a) (← rat b))) res
      | _ => fail "from_real_and_imaginary takes two arguments"
    match lhs.splitOn ")." with
    | [recv, call] =>
      let x ← q (stripRef (recv ++ ")"))
      match call with
      | "numerator_ref()" => expectEq "numerator_ref" (toString x.num) res
      | "denominator_ref()" => expectEq "denominator_ref" (toString x.den) res
      | "into_numerator_and_denominator()" =>
        expectEq "into_numerator_and_denominator" s!"({x.num}, {x.den})" res
      | "real()" => expectEq "real" (toString x.re) res
      | "imaginary()" => expectEq "imaginary" (toString x.im) res
      | "into_real_and_imaginary()" => expectEq "into_real_and_imaginary" s!"({x.re}, {x.im})" res
      | _ => fail s!"no check for `{call}`"
    | _ => fail "not a recognized GaussianRational line"

/-! ### Conversions -/

/-- `GaussianRational::from(x) = z` for a `GaussianInteger`, an `Integer`, or a `Rational` `x`
(`source` names which), by `AzGaussianInt.toAzGaussianRat`, `AzInt.toAzGaussianRat`, or
`AzRat.toAzGaussianRat`; and `GaussianRational::imaginary_from(x) = z` for an `Integer` or a
`Rational`, as `i` times the conversion, by `AzGaussianRat.mul`. -/
def checkGaussRatFrom (source : String) (line : String) : Verdict := do
  let imaginary := line.startsWith "GaussianRational::imaginary_from("
  let name := if imaginary then "GaussianRational::imaginary_from" else "GaussianRational::from"
  let (args, res) ← expect s!"a `{name}(x) = z` line" (functionCall line name)
  let x ← match args with
    | [x] => pure x
    | _ => fail s!"{name} takes one argument"
  let z ← match source with
    | "gaussian_integer" => AzGaussianInt.toAzGaussianRat <$> expect "x" (parseAzGaussianInt x)
    | "integer" => AzInt.toAzGaussianRat <$> expect "x" (parseAzInt x)
    | "rational" => AzRat.toAzGaussianRat <$> expect "x" (parseAzRat x)
    | _ => fail s!"unknown source type {source}"
  let z := if imaginary then AzGaussianRat.i * z else z
  let _ ← expect "z" (parseAzGaussianRat res)
  expectEq (if imaginary then "imaginary_from" else "from") (toString z) res

/-- The conversions out of a `GaussianRational` and the predicates:
`T::try_from(z) = Ok(x)` or `Err(TFromGaussianRationalError)` (borrowed or not),
`z is [not ]convertible to a T`, and `z is [not ]a Gaussian integer`, `a real number`, or
`an integer`, for `T` one of `GaussianInteger`, `Integer`, `Natural`, and `Rational`: by
`AzGaussianRat.toAzGaussianInt?`, `toAzInt?`, `toAzNat?`, `toAzRat?`, and `isGaussianInteger`,
`isInteger`, `isNatural`, and `isRational`. -/
def checkGaussRatConversion (line : String) : Verdict := do
  let line := trim line
  let tryFrom := fun (target : String) (f : AzGaussianRat → Option String) => do
    let (args, res) ← expect s!"a `{target}::try_from(z) = r` line"
      (functionCall line s!"{target}::try_from")
    let z ← match args with
      | [z] => expect "z" (parseAzGaussianRat z)
      | _ => fail "try_from takes one argument"
    let expected := match f z with
      | some x => s!"Ok({x})"
      | none => s!"Err({target}FromGaussianRationalError)"
    expectEq s!"{target}::try_from" expected res
  if line.startsWith "GaussianInteger::try_from(" then
    return ← tryFrom "GaussianInteger" fun z => toString <$> z.toAzGaussianInt?
  if line.startsWith "Integer::try_from(" then
    return ← tryFrom "Integer" fun z => toString <$> z.toAzInt?
  if line.startsWith "Natural::try_from(" then
    return ← tryFrom "Natural" fun z => toString <$> z.toAzNat?
  if line.startsWith "Rational::try_from(" then
    return ← tryFrom "Rational" fun z => toString <$> z.toAzRat?
  let preds : List (String × (AzGaussianRat → Bool)) :=
    [("convertible to a GaussianInteger", AzGaussianRat.isGaussianInteger),
      ("convertible to an Integer", AzGaussianRat.isInteger),
      ("convertible to a Natural", AzGaussianRat.isNatural),
      ("convertible to a Rational", AzGaussianRat.isRational),
      ("a Gaussian integer", AzGaussianRat.isGaussianInteger),
      ("a real number", AzGaussianRat.isRational),
      ("an integer", AzGaussianRat.isInteger)]
  for (phrase, f) in preds do
    for (connective, value) in [(" is not ", false), (" is ", true)] do
      let suffix := connective ++ phrase
      if line.endsWith suffix then
        let z ← expect "z" (parseAzGaussianRat (dropRightChars line suffix.length))
        return ← expectEq phrase (f z) value
  fail "not a recognized GaussianRational conversion line"

/-! ### Strings -/

/-- The imaginary term of a string under Malachite's grammar: the numerator before the first `i`
(a lone sign, or nothing, standing for 1) and, after the `i`, nothing or a `/` and a denominator,
read together with `Rational`'s grammar. -/
def malachiteGaussianRatImaginaryTerm (t : List Char) : Option AzRat := do
  let j ← t.findIdx? (· == 'i')
  let num := t.take j
  let rest := t.drop (j + 1)
  guard (!num.contains '/')
  guard (rest.isEmpty || rest.head? == some '/')
  let num := String.ofList num
  let num := if num == "" || num == "+" || num == "-" then num ++ "1" else num
  malachiteParseRational (num ++ String.ofList rest)

/-- Malachite's `GaussianRational::from_str`. Without an `i` the whole string is the real part.
Otherwise the joining sign is the last `+` or `-` before the first `i`, unless that is the first
character, where it is the imaginary term's own sign; the real part is read with `Rational`'s
grammar and the imaginary term with `malachiteGaussianRatImaginaryTerm`. -/
def malachiteParseGaussianRational (s : String) : Option AzGaussianRat := do
  let cs := s.toList
  match cs.findIdx? (· == 'i') with
  | none => (fun q => AzGaussianRat.ofParts q 0) <$> malachiteParseRational s
  | some i =>
    let isSign := fun c => c == '+' || c == '-'
    let pre := cs.take i
    let k? := ((List.range pre.length).reverse.find? fun j => isSign (pre.getD j ' ')).filter
      (· != 0)
    match k? with
    | none => AzGaussianRat.ofParts 0 <$> malachiteGaussianRatImaginaryTerm cs
    | some k => do
      let re ← malachiteParseRational (String.ofList (cs.take k))
      let im ← malachiteGaussianRatImaginaryTerm (cs.drop k)
      pure (AzGaussianRat.ofParts re im)

/-- A bare `z`, as the `to_string` demos print it: Malachite's grammar reads it, and
`AzGaussianRat.toString` must reproduce it. -/
def checkGaussRatToString (line : String) : Verdict := do
  let z ← expect "a Gaussian rational under Malachite's grammar"
    (malachiteParseGaussianRational (trim line))
  expectEq "to_string" (toString z) (trim line)

/-- `GaussianRational::from_str("s") = Ok(z)` or `Err(())`, the string in Rust's `Debug` form.
The result must be what `malachiteParseGaussianRational` gives; where Azurite's own
`AzGaussianRat.parse`, whose grammar differs at the edges, also accepts the string, the two values
must agree as well. -/
def checkGaussRatFromStr (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `GaussianRational::from_str(s) = r` line" (splitEquals line)
  let prefix_ := "GaussianRational::from_str("
  if !(lhs.startsWith prefix_ && lhs.endsWith ")") then fail "not a from_str call"
  let s ← expect "a Rust string literal"
    (parseRustString (dropRightChars (dropChars lhs prefix_.length) 1))
  let res ← match parseResult rhs with
    | some (some z) => some <$> expect "z" (parseAzGaussianRat z)
    | some none => pure none
    | none => fail "not an `Ok(z)` or `Err(())` result"
  let expected := malachiteParseGaussianRational s
  expectEq "from_str" (resultString expected) (resultString res)
  match expected, AzGaussianRat.parse s with
  | some z, some w =>
    if z != w then disagree s!"from_str: Azurite's parse gives {w}, Malachite's grammar {z}"
    else pure ()
  | _, _ => pure ()

/-! ### Comparison -/

/-- `x < y`, `x = y`, or `x > y` from the `ComparableGaussianRational` demo: the lexicographic
order, real parts first and then imaginary parts, by `AzRat.cmp`. -/
def checkGaussRatCmp (line : String) : Verdict := do
  let (x, y, o) ← comparisonLine line
  let x ← expect "x" (parseAzGaussianRat x)
  let y ← expect "y" (parseAzGaussianRat y)
  let c := match AzRat.cmp x.re y.re with
    | .eq => AzRat.cmp x.im y.im
    | c => c
  expectEq "cmp" (orderingName c) (orderingName o)

/-- `|x| < |y|` and so on, or `|x| = |y|` and `|x| ≠ |y|`, for two Gaussian rationals: their
`absSquared` compared. -/
def checkGaussRatAbs (line : String) : Verdict := do
  if line.contains '≠' || (line.splitOn " = ").length == 2 &&
      !(line.splitOn " < ").length == 2 && !(line.splitOn " > ").length == 2 then
    let (x, y, e) ← equalityLine line
    let x ← expect "x" (parseAzGaussianRat (← unbar true x))
    let y ← expect "y" (parseAzGaussianRat (← unbar true y))
    expectEq "eq_abs" (AzRat.cmp x.absSquared y.absSquared == .eq) e
  else
    let (x, y, o) ← comparisonLine line
    let x ← expect "x" (parseAzGaussianRat (← unbar true x))
    let y ← expect "y" (parseAzGaussianRat (← unbar true y))
    expectEq "cmp_abs" (orderingName (AzRat.cmp x.absSquared y.absSquared)) (orderingName o)

/-- An operand of another type, as a Gaussian rational: a `GaussianInteger`, an `Integer` (which
also reads the `Natural`s and primitive integers), or a `Rational`. -/
def gaussRatOperand (kind : String) (s : String) : Except Failure AzGaussianRat :=
  match kind with
  | "gaussian_integer" => AzGaussianInt.toAzGaussianRat <$> expect "x" (parseAzGaussianInt s)
  | "integer" => AzInt.toAzGaussianRat <$> expect "x" (parseAzInt s)
  | "natural" => (fun n => AzInt.toAzGaussianRat n.toAzInt) <$> expect "x" (parseAzNat s)
  | "rational" => AzRat.toAzGaussianRat <$> expect "x" (parseAzRat s)
  | _ => fail s!"unknown operand type {kind}"

/-- `z = x` or `z ≠ x`, `|z| = |x|` or `|z| ≠ |x|`, or `|z| < |x|` and so on (`op` is `eq`,
`eq_abs`, or `cmp_abs`), with the Gaussian rational first (`first := true`) or second, against an
operand of another type: equality of the values, and the comparison of `absSquared`. -/
def checkGaussRatVsOther (kind op : String) (first : Bool) (line : String) : Verdict := do
  let abs := op != "eq"
  if op == "cmp_abs" then
    let (a, b, o) ← comparisonLine line
    let (z, x) := gaussFirst first (← unbar true a) (← unbar true b)
    let z ← expect "z" (parseAzGaussianRat z)
    let x ← gaussRatOperand kind x
    let c := AzRat.cmp z.absSquared x.absSquared
    let c := if first then c else c.swap
    expectEq "partial_cmp_abs" (orderingName c) (orderingName o)
  else
    let (a, b, e) ← equalityLine line
    let (a, b) ← if abs then do pure (← unbar true a, ← unbar true b) else pure (a, b)
    let (z, x) := gaussFirst first a b
    let z ← expect "z" (parseAzGaussianRat z)
    let x ← gaussRatOperand kind x
    let eq := if abs then AzRat.cmp z.absSquared x.absSquared == .eq else z == x
    expectEq op eq e

/-- The same three comparisons against a primitive float, read as the exact rational value of the
float its printed decimal denotes: a `NaN` is unequal to everything and incomparable, and every
Gaussian rational's absolute value is below an infinity's. -/
def checkGaussRatVsFloat (fmt : BinaryFormat) (op : String) (first : Bool) (line : String) :
    Verdict := do
  if op == "cmp_abs" then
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
    let z ← expect "z" (parseAzGaussianRat z)
    let f ← expect s!"an {fmt.name}" (parsePrimFloatValue fmt f)
    let c : Option Ordering := match f with
      | .nan => none
      | .infinite => some .lt
      | .finite q => some (AzRat.cmp z.absSquared (q * q))
    let c := if first then c else c.map Ordering.swap
    let name := fun (c : Option Ordering) => c.elim "incomparable" orderingName
    expectEq "partial_cmp_abs" (name c) (name o)
  else
    let abs := op == "eq_abs"
    let (a, b, e) ← equalityLine line
    let (a, b) ← if abs then do pure (← unbar true a, ← unbar true b) else pure (a, b)
    let (z, f) := gaussFirst first a b
    let z ← expect "z" (parseAzGaussianRat z)
    let f ← expect s!"an {fmt.name}" (parsePrimFloatValue fmt f)
    let eq := match f with
      | .finite q =>
        if abs then AzRat.cmp z.absSquared (q * q) == .eq else z == AzRat.toAzGaussianRat q
      | _ => false
    expectEq op eq e

/-- The comparison checks of Gaussian rationals against the other types, each with `_rev` for the
other operand first. -/
def gaussRatComparisonChecks : List (String × (String → Verdict)) :=
  (["gaussian_integer", "integer", "natural", "rational"].flatMap fun kind =>
    ["eq", "eq_abs", "cmp_abs"].flatMap fun op =>
      [(s!"az_gauss_rat_{op}_{kind}", checkGaussRatVsOther kind op true),
        (s!"az_gauss_rat_{op}_{kind}_rev", checkGaussRatVsOther kind op false)]) ++
  ([binary32, binary64].flatMap fun fmt =>
    ["eq", "eq_abs", "cmp_abs"].flatMap fun op =>
      [(s!"az_gauss_rat_{op}_float_{fmt.name}", checkGaussRatVsFloat fmt op true),
        (s!"az_gauss_rat_{op}_float_{fmt.name}_rev", checkGaussRatVsFloat fmt op false)])

/-! ### Exhaustive generation -/

/-- `exhaustive_gaussian_rationals()[i] = z`, and the real and imaginary forms: the `i`-th value
of Azurite's generators. The real and imaginary generators are `rationalsGen` (the Calkin–Wilf
order of Malachite's `exhaustive_rationals`) mapped by `AzRat.toAzGaussianRat` and by that times
`i`; the full generator is the fair pair generator on `AzRat × AzRat`, read as (imaginary part,
real part), as Malachite builds it from `exhaustive_pairs_from_single`. -/
def checkGaussRatExhaustiveIndexed (line : String) : Verdict := do
  let (lhs, rhs) ← expect "a `generator()[i] = z` line" (splitEquals line)
  let (name, idx) ← match lhs.splitOn "()[" with
    | [name, idx] =>
      if idx.endsWith "]" then pure (name, dropRightChars idx 1)
      else fail "not an indexed generator line"
    | _ => fail "not an indexed generator line"
  let i ← expect "index" (parseNat idx)
  let _ ← expect "z" (parseAzGaussianRat rhs)
  let computed : Option AzGaussianRat ← match name with
    | "exhaustive_real_gaussian_rationals" =>
      pure ((rationalsGen.gen i).map AzRat.toAzGaussianRat)
    | "exhaustive_imaginary_gaussian_rationals" =>
      pure ((rationalsGen.gen i).map fun q => AzGaussianRat.i * AzRat.toAzGaussianRat q)
    | "exhaustive_gaussian_rationals" =>
      pure (((inferInstance : ExhaustiveGenerator (AzRat × AzRat)).gen i).map
        fun (im, re) => AzGaussianRat.ofParts re im)
    | _ => fail s!"unknown generator {name}"
  expectEq name (optionString (computed.map toString)) (optionString (some (trim rhs)))

/-! ### Logic -/

/-- `significant_bits(z) = n`: the sum, over the real and imaginary parts as reduced rationals,
of the significant-bit counts of each part's numerator and denominator, by `AzNat.size` of the
fields of `AzGaussianRat.re` and `im`. Zero counts as 0/1 twice, so its count is 2. -/
def checkGaussRatSignificantBits (line : String) : Verdict := do
  let (args, res) ← expect "a `significant_bits(z) = n` line" (functionCall line "significant_bits")
  let z ← match args with
    | [z] => expect "z" (parseAzGaussianRat z)
    | _ => fail "significant_bits takes one argument"
  let n ← expect "n" (parseNat res)
  let bits := fun (q : AzRat) => AzNat.size q.num + AzNat.size q.den
  expectEq "significant_bits" (bits z.re + bits z.im) n

/-! ### Arithmetic -/

/-- `z i^k`, with `k` read modulo 4. -/
def gaussRatIPow (z : AzGaussianRat) (k : Nat) : AzGaussianRat :=
  (List.replicate (k % 4) ()).foldl (fun w _ => AzGaussianRat.i * w) z

/-- `2^k` for any integer `k`. -/
def gaussRatPowerOf2 (k : Int) : AzGaussianRat :=
  AzGaussianRat.zpow (AzInt.toAzGaussianRat 2) k

/-- The content of `z = (a + bi)/d`, `gcd(a, b)/d`, and the primitive part `(a + bi)/gcd(a, b)`,
a Gaussian integer with coprime parts; both zero for zero. -/
def gaussRatContent (z : AzGaussianRat) : AzRat :=
  AzRat.ofAzInts (gaussContent z.num).toAzInt z.den.toAzInt

def gaussRatPrimitivePart (z : AzGaussianRat) : AzGaussianInt := gaussPrimitivePart z.num

/-- The height of a reduced rational: the larger of its numerator's magnitude and its
denominator. -/
def azRatHeight (q : AzRat) : AzNat := if AzNat.compare q.num q.den == .lt then q.den else q.num

/-- The principal square root of `z = n/d`, or `none`: `z` is a square in `ℚ(i)` exactly when
`n d` is a square in `ℤ[i]`, and then `√z = √(n d)/d`; dividing by a positive `d` keeps the
argument, so the principal root of `n d` gives the principal root of `z`. -/
def gaussRatSqrt (z : AzGaussianRat) : Option AzGaussianRat := do
  let w ← gaussSqrt (z.num * AzGaussianInt.mk z.den.toAzInt 0)
  pure (AzGaussianRat.ofNumDen w z.den)

/-- The lexicographic order on `(re, im)`, in which `checked_sqrts` lists the roots. -/
def gaussRatLexLe (a b : AzGaussianRat) : Bool :=
  match AzRat.cmp a.re b.re with
  | .lt => true
  | .gt => false
  | .eq => AzRat.cmp a.im b.im != .gt

/-- The expected result of a `GaussianRational` arithmetic line, rendered as Malachite prints it,
from the operands as Azurite reads them. The lines are taken apart by `parseGaussLine`, shared with
the `GaussianInteger` checks. -/
def gaussRatArithExpected (l : GaussLine) : Except Failure String := do
  let z := fun (s : String) => expect "a Gaussian rational" (parseAzGaussianRat s)
  let n := fun (s : String) => expect "a natural" (parseNat s)
  let k := fun (s : String) => expect "an integer" (parseInt s)
  match l.op, l.args with
  | "add", [a, b] => return toString ((← z a) + (← z b))
  | "sub", [a, b] => return toString ((← z a) - (← z b))
  | "mul", [a, b] => return toString ((← z a) * (← z b))
  | "div", [a, b] => return toString ((← z a) / (← z b))
  | "checked_div", [a, b] =>
    let (a, b) := (← z a, ← z b)
    return optionString (if b == 0 then none else some (toString (a / b)))
  | "neg", [a] => return toString (-(← z a))
  | "conjugate", [a] => return toString (AzGaussianRat.conj (← z a))
  | "square", [a] => let a ← z a; return toString (a * a)
  | "reciprocal", [a] => return toString (AzGaussianRat.inv (← z a))
  | "pow", [a, e] => return toString (AzGaussianRat.zpow (← z a) (← k e))
  | "abs_squared", [a] => return toString (← z a).absSquared
  | "mul_i", [a] => return toString (gaussRatIPow (← z a) 1)
  | "div_i", [a] => return toString (gaussRatIPow (← z a) 3)
  | "mul_i_pow", [a, e] => return toString (gaussRatIPow (← z a) (← n e))
  | "shl", [a, e] => return toString ((← z a) * gaussRatPowerOf2 (← k e))
  | "shr", [a, e] => return toString ((← z a) * gaussRatPowerOf2 (-(← k e)))
  | "power_of_2", [e] => return toString (gaussRatPowerOf2 (← k e))
  | "sum", [xs] =>
    let xs ← expect "a list" (parseList xs)
    return toString ((← xs.mapM z).foldl (· + ·) 0)
  | "product", [xs] =>
    let xs ← expect "a list" (parseList xs)
    return toString ((← xs.mapM z).foldl (· * ·) 1)
  | "is_unit", [a] => return toString ((← z a) != 0)
  | "is_power_of_2", [a] =>
    let a ← z a
    let r := a.re
    return toString (a.num.im == 0 && azIntPos a.num.re &&
      ((AzNat.isPowerOfTwo r.num && r.den == 1) || (r.num == 1 && AzNat.isPowerOfTwo r.den)))
  | "to_height", [a] | "into_height", [a] =>
    let a ← z a
    let (h, h') := (azRatHeight a.re, azRatHeight a.im)
    return toString (if AzNat.compare h h' == .lt then h' else h)
  | "height_significant_bits", [a] =>
    let a ← z a
    return toString (Nat.max (AzNat.size (azRatHeight a.re)) (AzNat.size (azRatHeight a.im)))
  | "canonical_unit_i_pow", [a] => return toString (canonicalUnitIPow (← z a).num)
  | "canonicalize_unit", [a] => return toString (if (← z a) == 0 then 0 else 1)
  | "canonicalize_gaussian_unit", [a] =>
    let a ← z a
    return toString (AzGaussianRat.ofNumDen (canonicalize a.num) a.den)
  | "content", [a] => return toString (gaussRatContent (← z a))
  | "primitive_part", [a] => return toString (gaussRatPrimitivePart (← z a))
  | "canonical_primitive_part", [a] => return toString (canonicalize (gaussRatPrimitivePart (← z a)))
  | "content_and_primitive_part", [a] =>
    let a ← z a
    return s!"({gaussRatContent a}, {gaussRatPrimitivePart a})"
  | "content_and_canonical_primitive_part", [a] =>
    let a ← z a
    return s!"({gaussRatContent a}, {canonicalize (gaussRatPrimitivePart a)})"
  | "checked_sqrt", [a] => return optionString ((gaussRatSqrt (← z a)).map toString)
  | "checked_sqrts", [a] =>
    let a ← z a
    return "[" ++ ", ".intercalate ((match gaussRatSqrt a with
      | none => []
      | some w => if w == 0 then [w] else if gaussRatLexLe (-w) w then [-w, w] else [w, -w]).map
        toString) ++ "]"
  | op, _ => fail s!"no check for `{op}` lines"

/-- An arithmetic line of the `GaussianRational` demos. -/
def checkGaussRatArithmetic (line : String) : Verdict := do
  let l ← expect "a GaussianRational arithmetic line" (parseGaussLine line)
  expectEq l.op (← gaussRatArithExpected l) (trim l.res)

end Azurite.Oracle
