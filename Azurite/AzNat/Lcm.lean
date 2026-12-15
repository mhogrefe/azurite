/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Gcd
public import Azurite.AzNat.Div
public import Azurite.AzNat.Mul

@[expose] public section

/-!
# Least common multiple

`AzNat.lcm a b = (a / gcd(a, b)) · b` (Malachite's `Natural::lcm`, same formula); `lcm(0, x) =
lcm(x, 0) = 0`, as for `Nat.lcm` (no special case is needed: `gcd(0, 0) = 0` and `0 / 0 = 0`).
Correctness: `Equiv/Lcm.lean` (`toNat_lcm`).
-/

namespace Azurite.AzNat

/-- **Least common multiple** (Malachite's `lcm`): `(a / gcd(a, b)) · b`. -/
def lcm (a b : AzNat) : AzNat := a / gcd a b * b

end Azurite.AzNat
