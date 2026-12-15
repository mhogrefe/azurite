/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.RingUnits
import Azurite.AzNat.ParseBase

/-! Tests of `Azurite.AzNat.RingUnits` (Malachite's `Sign`, `IsUnit`, `Conjugate`,
`CanonicalizeUnit`, `CanonicalUnitIPow` on naturals). -/

section Tests

open Azurite

private def N (s : String) : AzNat := (AzNat.parse s).get!

#guard Sign.sign (N "0") == .eq
#guard Sign.sign (N "1") == .gt
#guard Sign.sign (N "340282366920938463463374607431768211456") == .gt

#guard HasIsUnit.isUnit (N "0") == false
#guard HasIsUnit.isUnit (N "1") == true
#guard HasIsUnit.isUnit (N "2") == false
#guard HasIsUnit.isUnit (N "18446744073709551617") == false
#guard HasIsUnit.isUnit (N "340282366920938463463374607431768211457") == false

#guard Conjugate.conjugate (N "0") == N "0"
#guard Conjugate.conjugate (N "123") == N "123"

#guard CanonicalizeUnit.canonicalizeUnit (N "0") == N "0"
#guard CanonicalizeUnit.canonicalizeUnit (N "123") == N "123"
#guard AzNat.canonicalizeGaussianUnit (N "0") == N "0"
#guard AzNat.canonicalizeGaussianUnit (N "123") == N "123"

#guard CanonicalUnitIPow.canonicalUnitIPow (N "0") == 0
#guard CanonicalUnitIPow.canonicalUnitIPow (N "123") == 0

end Tests
