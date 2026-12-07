/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Construct
public import Azurite.AzGaussianInt.Conversion
public import Azurite.AzRat.ToString

@[expose] public section

/-!
# Conversions between `AzGaussianRat` and `AzNat`, `AzInt`, `AzRat`, `AzGaussianInt`

Into `AzGaussianRat` (always defined; no gcd is computed, since the inputs are already reduced):

* `AzNat.toAzGaussianRat`, `AzInt.toAzGaussianRat`, `AzGaussianInt.toAzGaussianRat`:
  denominator `1`;
* `AzRat.toAzGaussianRat`: `x = p/q` becomes `(p + 0i)/q`.

Out of `AzGaussianRat` (`none` when the value is not of the target kind):

* `toAzGaussianInt?`: the denominator must be `1`;
* `toAzRat?`: the imaginary part must be `0`;
* `toAzInt?`: both;
* `toAzNat?`: both, and a nonnegative real part.

and the matching tests `isGaussianInteger`, `isRational`, `isInteger`, `isNatural`. The
specifications are in `AzGaussianRat/Equiv/Conversion.lean`.
-/

namespace Azurite

/-- A natural number as a Gaussian rational. -/
def AzNat.toAzGaussianRat (n : AzNat) : AzGaussianRat :=
  AzGaussianRat.ofAzGaussianInt n.toAzGaussianInt

/-- An integer as a Gaussian rational. -/
def AzInt.toAzGaussianRat (a : AzInt) : AzGaussianRat :=
  AzGaussianRat.ofAzGaussianInt a.toAzGaussianInt

/-- A Gaussian integer as a Gaussian rational. -/
def AzGaussianInt.toAzGaussianRat (n : AzGaussianInt) : AzGaussianRat :=
  AzGaussianRat.ofAzGaussianInt n

theorem AzRat.reduced_gaussian (q : AzRat) :
    AzNat.coprime (AzNat.gcd q.numInt.abs (0 : AzInt).abs) q.den = true := by
  have h := (AzNat.coprime_iff _ _).mp q.reduced
  refine (AzNat.coprime_iff _ _).mpr ?_
  rw [AzNat.toNat_gcd]
  exact (Nat.gcd_zero_right _).symm ▸ h

/-- A rational `p/q` as the Gaussian rational `(p + 0i)/q`. -/
def AzRat.toAzGaussianRat (q : AzRat) : AzGaussianRat :=
  ⟨⟨q.numInt, 0⟩, q.den, q.den_nz, q.reduced_gaussian⟩

namespace AzGaussianRat

/-- The Gaussian integer `z`, if its denominator is `1`. -/
def toAzGaussianInt? (z : AzGaussianRat) : Option AzGaussianInt :=
  if z.den = 1 then some z.num else none

theorem reduced_real (z : AzGaussianRat) (h : z.num.im = 0) :
    AzNat.coprime z.num.re.abs z.den = true := by
  have hz := (AzNat.coprime_iff _ _).mp z.reduced
  refine (AzNat.coprime_iff _ _).mpr ?_
  have h0 : (0 : AzInt).abs.toNat = 0 := rfl
  rw [AzNat.toNat_gcd, h, h0, Nat.gcd_zero_right] at hz
  exact hz

/-- The rational `z`, if its imaginary part is `0`. -/
def toAzRat? (z : AzGaussianRat) : Option AzRat :=
  if h : z.num.im = 0 then
    some ⟨z.num.re.sign, z.num.re.abs, z.den, z.den_nz, z.num.re.zero_sign, z.reduced_real h⟩
  else none

/-- The integer `z`, if its imaginary part is `0` and its denominator `1`. -/
def toAzInt? (z : AzGaussianRat) : Option AzInt :=
  if z.den = 1 ∧ z.num.im = 0 then some z.num.re else none

/-- The natural number `z`, if its imaginary part is `0`, its denominator `1`, and its real part
nonnegative. -/
def toAzNat? (z : AzGaussianRat) : Option AzNat :=
  if z.den = 1 ∧ z.num.im = 0 ∧ z.num.re.sign = true then some z.num.re.abs else none

/-- Is `z` a Gaussian integer (denominator `1`)? -/
def isGaussianInteger (z : AzGaussianRat) : Bool := decide (z.den = 1)

/-- Is `z` rational (imaginary part `0`)? -/
def isRational (z : AzGaussianRat) : Bool := decide (z.num.im = 0)

/-- Is `z` an integer? -/
def isInteger (z : AzGaussianRat) : Bool := decide (z.den = 1) && decide (z.num.im = 0)

/-- Is `z` a natural number? -/
def isNatural (z : AzGaussianRat) : Bool :=
  decide (z.den = 1) && decide (z.num.im = 0) && z.num.re.sign

end AzGaussianRat

end Azurite
