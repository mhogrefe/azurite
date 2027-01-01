/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Units
public import Azurite.AzGaussianInt.Arith
public import Azurite.AzInt.DivMod
public import Azurite.AzNat.Size

@[expose] public section

/-!
# Division and the greatest common divisor of Gaussian integers

* `divRem x y` is the quotient and the remainder of the division of the Gaussian integers as a Euclidean domain
  (Malachite's `div_rem`): the quotient `q` is the Gaussian integer nearest to `x / y`, each part rounded to the nearest
  integer with ties rounded up, `q = ⌊x ȳ / N(y) + (1 + i)/2⌋`, and `r = x − q y`, so that `N(r) ≤ N(y) / 2`.  For
  `y = 0` they are `0` and `x`.
* `gcd x y` is the greatest common divisor in canonical unit form (Malachite's `gcd`), by the Euclidean algorithm;
  `gcd 0 x` is the canonical associate of `x`.

`Equiv/Div.lean` has the specifications.
-/

namespace Azurite.AzGaussianInt

/-- The nearest quotient and the remainder. -/
def divRem (x y : AzGaussianInt) : AzGaussianInt × AzGaussianInt :=
  if y = 0 then (0, x)
  else
    let t := x * y.conj
    let n := (absSquared y).toAzInt
    let d := n + n
    let q : AzGaussianInt := ⟨(t.re + t.re + n).ediv d, (t.im + t.im + n).ediv d⟩
    (q, x - q * y)

instance : Div AzGaussianInt := ⟨fun x y => (divRem x y).1⟩

instance : Mod AzGaussianInt := ⟨fun x y => (divRem x y).2⟩

/-- The Euclidean algorithm, for at most `fuel` steps. -/
def gcdLoop : ℕ → AzGaussianInt → AzGaussianInt → AzGaussianInt
  | 0, x, _ => x
  | fuel + 1, x, y => if y = 0 then x else gcdLoop fuel y (divRem x y).2

/-- The greatest common divisor, in canonical unit form. -/
def gcd (x y : AzGaussianInt) : AzGaussianInt :=
  canonicalizeUnit (gcdLoop ((absSquared y).size + 1) x y)

end Azurite.AzGaussianInt
