/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Basic
public import Azurite.AzInt.Conversion

@[expose] public section

/-!
# Conversions between `AzGaussianInt`, `AzNat` and `AzInt`

The total conversions `AzNat.toAzGaussianInt` and `AzInt.toAzGaussianInt` embed a natural or an
integer as a Gaussian integer with imaginary part `0`. The fallible conversions back,
`AzGaussianInt.toAzInt?` and `AzGaussianInt.toAzNat?`, return `none` when the value is not an
integer (a nonzero imaginary part) or not a natural number (also a negative real part).

Their specifications against Mathlib's `GaussianInt` are in `AzGaussianInt/Equiv/Conversion.lean`.
-/

namespace Azurite

/-- A natural number as a Gaussian integer. -/
def AzNat.toAzGaussianInt (n : AzNat) : AzGaussianInt := ⟨n.toAzInt, 0⟩

/-- An integer as a Gaussian integer. -/
def AzInt.toAzGaussianInt (a : AzInt) : AzGaussianInt := AzGaussianInt.ofAzInt a

namespace AzGaussianInt

/-- The integer `z`, if its imaginary part is `0`. -/
def toAzInt? (z : AzGaussianInt) : Option AzInt := if z.im = 0 then some z.re else none

/-- The natural number `z`, if its imaginary part is `0` and its real part is not negative. -/
def toAzNat? (z : AzGaussianInt) : Option AzNat :=
  if z.im = 0 ∧ z.re.sign = true then some z.re.abs else none

/-- Is `z` an integer (imaginary part `0`)? -/
def isInteger (z : AzGaussianInt) : Bool := decide (z.im = 0)

/-- Is `z` a natural number (imaginary part `0`, real part not negative)? -/
def isNatural (z : AzGaussianInt) : Bool := decide (z.im = 0) && z.re.sign

end AzGaussianInt

end Azurite
