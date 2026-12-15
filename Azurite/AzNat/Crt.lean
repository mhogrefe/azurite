/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Gcd
public import Azurite.AzNat.InvMod

@[expose] public section

/-!
# The Chinese remainder theorem for two congruences

`AzNat.crt r1 m1 r2 m2` (Malachite's `Natural::crt`): the unique `x < m1·m2` with `x ≡ r1 (mod m1)`
and `x ≡ r2 (mod m2)` when `m1`, `m2` are nonzero and coprime, `none` otherwise. As in Malachite,
`x = r1 + m1·((r2 − r1)·m1⁻¹ mod m2)` (the residues are first reduced, so unreduced inputs are
accepted). Correctness: `Equiv/Crt.lean`.
-/

namespace Azurite.AzNat

/-- **CRT for two congruences** (Malachite's `crt`): the `x < m1·m2` with `x ≡ r1 (mod m1)`,
`x ≡ r2 (mod m2)`; `none` unless `m1, m2 ≠ 0` are coprime. -/
def crt (r1 m1 r2 m2 : AzNat) : Option AzNat :=
  if m1.limbs.size = 0 ∨ m2.limbs.size = 0 then none
  else if gcd m1 m2 = 1 then
    let a := r1 % m1
    let inv := invMod (m1 % m2) m2
    let s := (r2 % m2 + m2 - a % m2) * inv % m2
    some (a + m1 * s)
  else none

end Azurite.AzNat
