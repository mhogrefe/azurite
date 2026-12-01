/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.ExtendedGcd.Binary
public import Azurite.AzInt.ExtendedGcd.HalfBinary

@[expose] public section

/-!
## Extended GCD

`AzInt.egcd a b = (g, s, t)` with `g = gcd(a, b)` and `s·a + t·b = g`.  Like `AzNat.gcd` it
dispatches on the operand size: the quadratic extended binary GCD (`ExtendedGcd/Binary.lean`,
HAC Algorithm 14.61) up to `egcdHalfBinaryThreshold` bits, the subquadratic extended half-binary
GCD (`ExtendedGcd/HalfBinary.lean`) above.  The coefficients are signed, hence `AzInt`; the
intended use is modular inversion (`AzNat.invMod`, `AzZMod.inv`).
-/

namespace Azurite.AzInt

/-- **Extended GCD.**  Returns `(g, s, t)` where `g = gcd(a, b)` and `s·a + t·b = g` over `ℤ`;
quadratic below `egcdHalfBinaryThreshold` bits, subquadratic above. -/
def egcd (a b : AzNat) : AzNat × AzInt × AzInt :=
  if max a.size b.size ≤ egcdHalfBinaryThreshold then egcdBinary a b else egcdHalfBinary a b

end Azurite.AzInt

/-! ### Tests -/
