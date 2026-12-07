/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Basic
public import Azurite.AzInt.Add
public import Azurite.AzInt.ToString

@[expose] public section

/-!
# `AzGaussianInt.toString`

The decimal form `a+bi`: the real part, then the imaginary part with its sign, followed by `i`.
A zero part is omitted (`0` alone prints as `"0"`), and an imaginary coefficient of `±1` is
written without the `1`. Examples: `"0"`, `"1"`, `"i"`, `"-i"`, `"2+3i"`, `"2-i"`, `"-2-3i"`,
`"-3i"`.
-/

namespace Azurite.AzGaussianInt

/-- The imaginary part `b·i`, with its sign and without a coefficient `1`: `"i"`, `"-i"`,
`"3i"`, `"-3i"`. -/
def imChars (b : AzInt) : List Char :=
  if b = 1 then ['i'] else if b = -1 then ['-', 'i'] else (AzInt.toString b).toList ++ ['i']

/-- The characters of `toString z`. -/
def toChars (z : AzGaussianInt) : List Char :=
  if z.im = 0 then (AzInt.toString z.re).toList
  else if z.re = 0 then imChars z.im
  else (AzInt.toString z.re).toList ++ (if z.im.sign then ['+'] else []) ++ imChars z.im

/-- The decimal form `a+bi` of a Gaussian integer. -/
def toString (z : AzGaussianInt) : String := String.ofList (toChars z)

instance : ToString AzGaussianInt where
  toString := AzGaussianInt.toString

end Azurite.AzGaussianInt
