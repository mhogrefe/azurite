/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Basic
public import Azurite.AzBigExpFloat.ToString
public import Azurite.AzBigExpFloat.OfString

@[expose] public section

/-!
# Decimal strings of complex floats

Malachite's format: `a+bi`, each part written as the real float writes it.  A part that is a (positive)
zero is left out, `0.0` when both are; a `NaN` or infinite imaginary part is followed by `*i`:
`1.5-2.0i`, `1.5`, `-2.0i`, `1.5+NaN*i`.  `joinParts` and `splitParts` are shared with
`AzComplexFloat`, where a negative zero is always written (`1.5-0.0i`).
-/

namespace Azurite.AzComplexBigExpFloat

/-- Put the strings of the two parts together; `omitRe`, `omitIm`: is the part a positive zero?
`special`: is the imaginary part `NaN` or infinite? -/
def joinParts (re im : String) (omitRe omitIm special : Bool) : String :=
  if omitIm then (if omitRe then "0.0" else re)
  else
    let im := im ++ (if special then "*i" else "i")
    if omitRe then im
    else if im.startsWith "-" then re ++ im
    else re ++ "+" ++ im

/-- Is `c` a sign? -/
def isSign (c : Char) : Bool := c == '+' || c == '-'

/-- Split at the sign that begins the imaginary part: the last sign that does not follow an `e` (which
would make it the sign of an exponent), scanning the reversed characters; `acc` holds the characters
already passed. -/
def splitAtSign : List Char → List Char → List Char × List Char
  | [], acc => ([], acc)
  | c :: rest, acc =>
    if isSign c && !(rest.head?.any fun d => d == 'e' || d == 'E') then (rest.reverse, c :: acc)
    else splitAtSign rest (c :: acc)

/-- Split a complex decimal into the decimals of its real and imaginary parts; a part left out is
`0.0`, and `i` alone has the coefficient `1`. -/
def splitParts (s : String) : String × String :=
  match s.toList.reverse with
  | 'i' :: rest =>
    let rest := match rest with
      | '*' :: r => r
      | r => r
    let (re, im) := splitAtSign rest []
    let re := if re.isEmpty then "0.0" else String.ofList re
    let im := match im with
      | [] | ['+'] => "1"
      | ['-'] => "-1"
      | '+' :: r => String.ofList r
      | r => String.ofList r
    (re, im)
  | _ => (s, "0.0")

/-- The shortest decimals of the two parts that read back to them. -/
def toDecimalString (z : AzComplexBigExpFloat) : String :=
  joinParts z.re.toDecimalString z.im.toDecimalString z.re.isZero z.im.isZero (!z.im.isFinite)

instance : ToString AzComplexBigExpFloat := ⟨toDecimalString⟩

/-- Read a complex decimal, the parts rounded independently, with the two comparisons. -/
def ofDecimalStringRound (s : String) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Option (AzComplexBigExpFloat × Ordering × Ordering) :=
  let (a, b) := splitParts s
  (AzBigExpFloat.ofDecimalStringRound a pRe mRe).bind fun x =>
    (AzBigExpFloat.ofDecimalStringRound b pIm mIm).map fun y => (⟨x.1, y.1⟩, x.2, y.2)

/-- Read a complex decimal, rounding both parts to nearest at precision `p`. -/
def ofDecimalString (s : String) (p : Nat) : Option AzComplexBigExpFloat :=
  (ofDecimalStringRound s p p .Nearest .Nearest).map (·.1)

end Azurite.AzComplexBigExpFloat
