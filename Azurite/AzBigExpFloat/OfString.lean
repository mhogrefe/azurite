/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.OfSci
public import Azurite.AzRat.FromSci

@[expose] public section

/-!
# Decimal input of an `AzBigExpFloat`

`ofDecimalStringRound s p mode` reads a decimal in the language of `AzRat.fromSci` (an optional
sign, digits with an optional point, an optional `e`/`E` exponent) and rounds the exact value it
denotes to precision `p` with `mode`, returning the float and the comparison with the exact
value; the special spellings `NaN`, `Infinity` and `-Infinity` of `toDecimalString` are accepted
as well.  Anything else is `none`.  The exponent may have any size, as in Malachite's
`BigExponentFloat` (`parseSciBig`), and the value `± n · 10^e` is rounded by `ofSciRound`: on
the exact rational when the exponent is small, otherwise by the certified Ziv loop on directed
roundings of `10^e` and of the product, which never forms `10^|e|`.  No fuel is involved.

A decimal string is an exact rational, and `Equiv/OfString.lean` proves that the result is its
correct rounding and that reading back `toDecimalString x` at the precision of `x` gives `x`.
-/

namespace Azurite.AzBigExpFloat

/-! ### Exponents of any size -/

/-- An exponent: an optional sign, then decimal digits, of any size (Malachite's `Integer`
exponent). -/
def parseExponentBig (cs : List Char) : Option Int :=
  match cs with
  | [] => none
  | c :: rest =>
    if c == '+' then (AzRat.parseDecimalDigits rest).map Int.ofNat
    else if c == '-' then (AzRat.parseDecimalDigits rest).map fun (n : Nat) => -(n : Int)
    else (AzRat.parseDecimalDigits cs).map Int.ofNat

/-- A decimal in the language of `AzRat.fromSci`, with an exponent of any size: the sign
(`true` for `+`), the digits `n` and the exponent `e` of `± n · 10^e`. -/
def parseSciBig (s : String) : Option (Bool × AzNat × Int) := do
  let cs := s.toList
  let (mant, e) ← match AzRat.splitLast AzRat.isExpChar cs with
    | none => some (cs, 0)
    | some ([], _, _) => none
    | some (mant, _, expChars) => (parseExponentBig expChars).map (mant, ·)
  let (digs, e') ← match AzRat.splitFirst (· == '.') mant with
    | none => some (mant, e)
    | some (intPart, frac) =>
      if frac.head?.any AzRat.isSignChar then none else some (intPart ++ frac, e - frac.length)
  let (nonneg, n) ← AzRat.parseSignedDigits 10 digs
  pure (nonneg, n, e')

/-- Read a decimal, rounding to precision `p` with `mode`; `NaN`, `Infinity`, `-Infinity`
are the special values.  The exponent may have any size (`ofSciRound`). -/
def ofDecimalStringRound (s : String) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  if s = "NaN" then some (nan, .eq)
  else if s = "Infinity" then some (infinity true, .eq)
  else if s = "-Infinity" then some (infinity false, .eq)
  else (parseSciBig s).map fun (nonneg, n, e) => ofSciRound nonneg n e p mode

/-- Read a decimal, rounding to nearest at precision `p`. -/
def ofDecimalString (s : String) (p : Nat) : Option AzBigExpFloat :=
  (ofDecimalStringRound s p .Nearest).map (·.1)

end Azurite.AzBigExpFloat
