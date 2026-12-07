/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.ToString
public import Azurite.AzInt.Parse

@[expose] public section

/-!
# `AzGaussianInt.parse`

Parses the form printed by `AzGaussianInt.toString`: a string not ending in `i` is a real
Gaussian integer, parsed by `AzInt.parse`. A string ending in `i` is split at its last `+` or `-`
that is not the first character: the part before is the real part (`AzInt.parse`), and the sign
with the digits after it is the imaginary coefficient, which is `±1` when there are no digits. With
no such sign the whole string before the `i` is the imaginary coefficient (`"i"`, `"-i"`,
`"3i"`, `"-3i"`).

The parts are parsed by `AzInt.parse`, so the parser also accepts what that accepts (a `0x`, `0o`
or `0b` prefix) and non-canonical forms such as `"2+0i"` or `"0+3i"`; it rejects `"+3i"`,
`"2+-3i"`, `"-0i"` and anything with a missing or invalid part. `parse (toString z) = some z` is
proved in `AzGaussianInt/Equiv/Parse.lean`.
-/

namespace Azurite.AzGaussianInt

/-- Is `c` a sign? -/
def isSign (c : Char) : Bool := c == '+' || c == '-'

/-- Split a reversed list at its first sign that is not its last character: `a ++ s :: r` with
`a` sign-free, `s` a sign and `r` nonempty. -/
def splitSign : List Char → Option (List Char × Char × List Char)
  | [] => none
  | c :: cs =>
    if isSign c && !cs.isEmpty then some ([], c, cs)
    else (splitSign cs).map fun p => (c :: p.1, p.2.1, p.2.2)

/-- The imaginary coefficient after a sign: `±1` with no digits, otherwise the signed digits. -/
def parseCoeff (sgn : Char) (l : List Char) : Option AzInt :=
  if l = [] then some (if sgn = '-' then -1 else 1)
  else AzInt.parse (String.ofList (if sgn = '-' then '-' :: l else l))

/-- The imaginary coefficient of a purely imaginary number: `1` for `"i"`, `−1` for `"-i"`,
otherwise the coefficient written out. -/
def parseImag (l : List Char) : Option AzInt :=
  if l = [] then some 1 else if l = ['-'] then some (-1) else AzInt.parse (String.ofList l)

/-- Parse the characters of a Gaussian integer. -/
def parseChars (l : List Char) : Option AzGaussianInt :=
  match l.reverse with
  | 'i' :: rb =>
    match splitSign rb with
    | none => (parseImag rb.reverse).map fun b => ⟨0, b⟩
    | some (a, sgn, r) =>
      match AzInt.parse (String.ofList r.reverse), parseCoeff sgn a.reverse with
      | some x, some y => some ⟨x, y⟩
      | _, _ => none
  | _ => (AzInt.parse (String.ofList l)).map ofAzInt

/-- Parse a Gaussian integer in the form `a+bi`. -/
def parse (s : String) : Option AzGaussianInt := parseChars s.toList

end Azurite.AzGaussianInt
