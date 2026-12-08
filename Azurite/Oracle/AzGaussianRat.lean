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

end Azurite.Oracle
