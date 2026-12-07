/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.ToString
public import Azurite.AzGaussianInt.Parse
public import Azurite.AzRat.Parse

@[expose] public section

/-!
# `AzGaussianRat.parse`

Parses the form printed by `AzGaussianRat.toString`. A string without `i` is a rational, parsed
by `AzRat.parse`. A string with an `i` is split at its last `+` or `-` that is not the first
character: the part before is the real part (`AzRat.parse`), and the part after, with the sign,
is the imaginary part. With no such sign the whole string is the imaginary part. An imaginary
part `pi/q` (with `p` and `/q` optional) is read as the rational `p/q`, with `p = 1` when it is
missing, by `AzRat.parse`.

Since the rationals are parsed by `AzRat.parse`, the parser also accepts what that accepts: an
unreduced fraction (`"2/4+i"` is `1/2 + i`), a zero part (`"1/2+0i"`), a zero denominator
(`"5/0"` and `"i/0"` are `0`), and the coefficient written before the `i` (`"3/4i"` is
`3i/4`). It rejects `"+i"`, `"i+1/2"`, `"1/2+-i"`, `"-0i"` and parts that do not parse.
`parse (toString z) = some z` is proved in `AzGaussianRat/Equiv/Parse.lean`.
-/

namespace Azurite.AzGaussianRat

/-- Split a list at the first `i`: everything before it, and (if there is one) everything
after. -/
def splitAtI : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: cs =>
    if c = 'i' then ([], some cs)
    else
      let (pre, post) := splitAtI cs
      (c :: pre, post)

/-- The coefficient of an imaginary part `pi/q` (without its sign, `neg` for a `-`): the rational
`p/q`, with `p = 1` when it is missing. -/
def parseImagCoeff (neg : Bool) (t : List Char) : Option AzRat :=
  match splitAtI t with
  | (_, none) => none
  | (a, some b) =>
    AzRat.parse (String.ofList ((if neg then ['-'] else []) ++
      (if a = [] then (AzNat.toString 1).toList else a) ++ b))

/-- Parse the characters of a Gaussian rational. -/
def parseChars (cs : List Char) : Option AzGaussianRat :=
  if 'i' ∈ cs then
    match AzGaussianInt.splitSign cs.reverse with
    | none =>
      if cs.head? = some '-' then (parseImagCoeff true cs.tail).map (ofParts 0)
      else (parseImagCoeff false cs).map (ofParts 0)
    | some (a, sgn, r) =>
      match AzRat.parse (String.ofList r.reverse), parseImagCoeff (sgn == '-') a.reverse with
      | some x, some y => some (ofParts x y)
      | _, _ => none
  else (AzRat.parse (String.ofList cs)).map fun x => ofParts x 0

/-- Parse a Gaussian rational in the form `x+yi`. -/
def parse (s : String) : Option AzGaussianRat := parseChars s.toList

end Azurite.AzGaussianRat
