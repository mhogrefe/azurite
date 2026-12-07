/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Unary
public import Azurite.AzGaussianInt.Arith
public import Azurite.AzInt.Conversion

@[expose] public section

/-!
# Arithmetic of Gaussian rationals

For `z = n/d` and `w = m/e` (numerators `n`, `m` Gaussian integers, denominators `d`, `e`
naturals), every result is reduced by one call to `ofNumDen`:

* `add z w`: with `g = gcd(d, e)`, the numerator `n·(e/g) + m·(d/g)` over `d·(e/g) = lcm(d, e)`,
  as for rationals: the products stay smaller than over `d·e`;
* `sub z w = z + (−w)`;
* `mul z w = (n·m)/(d·e)`, one Gaussian product (three integer products);
* `inv z = d·conj(n)/|n|²`, the reciprocal; `inv 0 = 0`, as in Mathlib;
* `div z w = e·n·conj(m)/(d·|m|²)`, directly rather than as `z · w⁻¹` (one reduction instead of
  two); division by `0` gives `0`, as in Mathlib.

A zero denominator in `ofNumDen` gives `0`, which is how `inv 0` and `div z 0` come out. The
specifications against Mathlib's `ℚ(i)` are in `AzGaussianRat/Equiv/Arith.lean`.
-/

namespace Azurite.AzGaussianRat

/-- A Gaussian integer times a natural number. -/
def scaleNum (n : AzGaussianInt) (c : AzNat) : AzGaussianInt :=
  ⟨n.re * c.toAzInt, n.im * c.toAzInt⟩

/-- Addition: `n/d + m/e = (n·(e/g) + m·(d/g))/(d·(e/g))` with `g = gcd(d, e)`, reduced. -/
def add (z w : AzGaussianRat) : AzGaussianRat :=
  let g := AzNat.gcd z.den w.den
  let d' := z.den / g
  let e' := w.den / g
  ofNumDen (scaleNum z.num e' + scaleNum w.num d') (z.den * e')

instance : Add AzGaussianRat := ⟨add⟩

/-- Subtraction: `z − w = z + (−w)`. -/
def sub (z w : AzGaussianRat) : AzGaussianRat := add z (-w)

instance : Sub AzGaussianRat := ⟨sub⟩

/-- Multiplication: `(n/d)(m/e) = (n·m)/(d·e)`, reduced. -/
def mul (z w : AzGaussianRat) : AzGaussianRat := ofNumDen (z.num * w.num) (z.den * w.den)

instance : Mul AzGaussianRat := ⟨mul⟩

/-- The reciprocal `1/(n/d) = d·conj(n)/|n|²`, reduced; `inv 0 = 0`. -/
def inv (z : AzGaussianRat) : AzGaussianRat :=
  ofNumDen (scaleNum z.num.conj z.den) (AbsSquared.absSquared z.num)

instance : Inv AzGaussianRat := ⟨inv⟩

/-- Division: `(n/d)/(m/e) = e·n·conj(m)/(d·|m|²)`, reduced; division by `0` gives `0`. -/
def div (z w : AzGaussianRat) : AzGaussianRat :=
  ofNumDen (scaleNum (z.num * w.num.conj) w.den) (z.den * AbsSquared.absSquared w.num)

instance : Div AzGaussianRat := ⟨div⟩

end Azurite.AzGaussianRat
