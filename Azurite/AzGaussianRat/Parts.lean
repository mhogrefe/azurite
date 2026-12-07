/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Construct
public import Azurite.AzRat.Construct
public import Azurite.AzRat.ToString
public import Azurite.AzInt.Mul
public import Azurite.AzInt.Conversion

@[expose] public section

/-!
# The real and imaginary parts of a Gaussian rational

For `z = (a + bi)/d`:

* the getters `re z = a/d` and `im z = b/d`, reduced `AzRat`s (one gcd each);
* `ofParts x y`, the Gaussian rational `x + yi` from two `AzRat`s: over the denominator
  `d₁d₂`, reduced by `ofNumDen`;
* the setters `setRe z x = x + im(z)·i` and `setIm z y = re(z) + y·i`.

Their specifications against Mathlib are in `AzGaussianRat/Equiv/Parts.lean`.
-/

namespace Azurite.AzGaussianRat

/-- The real part `a/d` of `(a + bi)/d`. -/
def re (z : AzGaussianRat) : AzRat := AzRat.ofAzInts z.num.re z.den.toAzInt

/-- The imaginary part `b/d` of `(a + bi)/d`. -/
def im (z : AzGaussianRat) : AzRat := AzRat.ofAzInts z.num.im z.den.toAzInt

/-- The Gaussian rational `x + yi` from its real and imaginary parts. -/
def ofParts (x y : AzRat) : AzGaussianRat :=
  ofNumDen ⟨x.numInt * y.den.toAzInt, y.numInt * x.den.toAzInt⟩ (x.den * y.den)

/-- Replace the real part: `setRe z x = x + im(z)·i`. -/
def setRe (z : AzGaussianRat) (x : AzRat) : AzGaussianRat := ofParts x z.im

/-- Replace the imaginary part: `setIm z y = re(z) + y·i`. -/
def setIm (z : AzGaussianRat) (y : AzRat) : AzGaussianRat := ofParts z.re y

end Azurite.AzGaussianRat
