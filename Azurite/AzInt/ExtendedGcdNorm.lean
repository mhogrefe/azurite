/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.ExtendedGcd
public import Azurite.AzInt.BalancedMod
public import Azurite.AzInt.DivMod

@[expose] public section

/-!
# The extended GCD with Malachite's normalization

`AzNat.extendedGcd a b = (g, x, y)` (Malachite's `Natural::extended_gcd`), `g = gcd(a, b)`,
`x·a + y·b = g`, with a canonical Bézout pair:

* `(0, 0, 0)` for `a = b = 0`;
* `(b, 0, 1)` when `b > 0` divides `a` (this includes `a = 0` and `a = b`);
* `(a, 1, 0)` when `a > 0` divides `b` and `a ≠ b` (this includes `b = 0`);
* otherwise, with `a' = a/g`, `b' = b/g`, `x` is the residue of `a'⁻¹ mod b'` in
  `(−b'/2, b'/2]`, and then `−a' < 2y ≤ a'`.

The last pair is obtained from `AzInt.egcd`'s `(g, s, t)` by reducing `s` into the balanced range
modulo `b'` and solving for `y = (g − a x)/b`. Correctness and uniqueness:
`Equiv/ExtendedGcdNorm.lean`.
-/

namespace Azurite.AzNat

/-- **The extended GCD, normalized as in Malachite** (`extended_gcd`). -/
def extendedGcd (a b : AzNat) : AzNat × AzInt × AzInt :=
  if a.limbs.size = 0 ∧ b.limbs.size = 0 then (0, 0, 0)
  else if b.limbs.size ≠ 0 ∧ (a % b).limbs.size = 0 then (b, 0, 1)
  else if a.limbs.size ≠ 0 ∧ (b % a).limbs.size = 0 then (a, 1, 0)
  else
    let e := AzInt.egcd a b
    let g := e.1
    let b' := b / g
    let x := balancedMod (e.2.1.emod b'.toAzInt).abs b'
    (g, x, (g.toAzInt - a.toAzInt * x).ediv b.toAzInt)

end Azurite.AzNat
