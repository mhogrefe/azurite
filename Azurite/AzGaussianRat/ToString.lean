/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Parts
public import Azurite.AzGaussianInt.ToString

@[expose] public section

/-!
# `AzGaussianRat.toString`

The form `x+yi` with the parts `x`, `y` as reduced rationals: the real part as `AzRat` prints
it, then the imaginary part with its sign, written `pi/q` for `y = p/q`: the `1` of `p = ±1` is
left out, and so is the `/q` of `q = 1`. A zero part is omitted, and `0` alone prints as `"0"`.

Examples: `"0"`, `"1/2"`, `"i"`, `"-i/2"`, `"3i/4"`, `"1/2-3i/4"`, `"-2+i"`, `"5-7i/3"`.
-/

namespace Azurite.AzGaussianRat

/-- The imaginary part `y·i` of `y = p/q`: its sign, `|p|` unless it is `1`, `i`, and `/q` unless
`q = 1`: `"i"`, `"-i/2"`, `"3i/4"`. -/
def imChars (y : AzRat) : List Char :=
  (if y.sign then [] else ['-']) ++ (if y.num = 1 then [] else (AzNat.toString y.num).toList) ++
    'i' :: (if y.den = 1 then [] else '/' :: (AzNat.toString y.den).toList)

/-- The characters of `toString z`. -/
def toChars (z : AzGaussianRat) : List Char :=
  let x := z.re
  let y := z.im
  if y = 0 then x.toChars
  else if x = 0 then imChars y
  else x.toChars ++ (if y.sign then ['+'] else []) ++ imChars y

/-- The form `x+yi` of a Gaussian rational. -/
def toString (z : AzGaussianRat) : String := String.ofList (toChars z)

instance : ToString AzGaussianRat where
  toString := AzGaussianRat.toString

end Azurite.AzGaussianRat
