/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Equiv.Compare
import Azurite.AzNat.Instances

namespace Azurite.AzNat

-- Malachite's constants: `ZERO`, `ONE`, `TWO`, `MIN` (the `Min` trait, here `⊥`) and `default()`.
#guard (0 : AzNat).toNat == 0
#guard (1 : AzNat).toNat == 1
#guard (2 : AzNat).toNat == 2
#guard (2 : AzNat) == AzNat.ofNat 2
#guard (⊥ : AzNat) == 0
#guard (default : AzNat) == 0
#guard decide ((⊥ : AzNat) ≤ ofNat (2 ^ 100))
#guard decide ((⊥ : AzNat) ≤ 0)

-- Malachite's `eq_abs` and `partial_cmp_abs` against primitive integers.
#guard (ofNat 5).eqAbsUInt64 5
#guard !(ofNat 5).eqAbsUInt64 6
#guard (ofNat 5).eqAbsInt64 (-5)
#guard (ofNat 5).eqAbsInt64 5
#guard !(ofNat 5).eqAbsInt64 (-6)
#guard (0 : AzNat).eqAbsInt64 0
#guard (ofNat (2 ^ 63)).eqAbsInt64 (-9223372036854775808)
#guard !(ofNat (2 ^ 64)).eqAbsInt64 (-9223372036854775808)
#guard (ofNat 5).compareAbsUInt64 7 == .lt
#guard (ofNat (2 ^ 64)).compareAbsUInt64 18446744073709551615 == .gt
#guard (ofNat 5).compareAbsInt64 (-7) == .lt
#guard (ofNat 7).compareAbsInt64 (-5) == .gt
#guard (ofNat 5).compareAbsInt64 (-5) == .eq
#guard (0 : AzNat).compareAbsInt64 0 == .eq
#guard (ofNat (2 ^ 63)).compareAbsInt64 (-9223372036854775808) == .eq
#guard (ofNat (2 ^ 63 - 1)).compareAbsInt64 (-9223372036854775808) == .lt
#guard (ofNat (2 ^ 100)).compareAbsInt64 (-9223372036854775808) == .gt
#guard (unsignedAbsInt64 (-9223372036854775808)).toNat == 2 ^ 63

end Azurite.AzNat
