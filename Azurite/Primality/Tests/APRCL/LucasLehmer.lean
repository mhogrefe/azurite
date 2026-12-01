/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Primality.APRCL.LucasLehmer

namespace Azurite

namespace APRCL

open AzZMod

section Checks

variable (n : AzNat) [NeZero n.toNat]

end Checks

/-! ### Guards -/

-- Fermat primes (`n ≡ 1 (mod 4)`, the (c1) route; `n − 1` a power of two)
#guard llTest (AzNat.ofNat 257) = some true
#guard llTest (AzNat.ofNat 65537) = some true
-- Mersenne primes (`n ≡ 3 (mod 4)`, the (c2) route; `n + 1` a power of two)
#guard llTest (AzNat.ofNat 8191) = some true
#guard llTest (AzNat.ofNat 131071) = some true
#guard llTest (AzNat.parse "2305843009213693951").get! = some true          -- 2^61 − 1
#guard llTest (AzNat.parse "170141183460469231731687303715884105727").get! = some true  -- 2^127 − 1
-- primes needing both sides
#guard llTest (AzNat.ofNat 1000003) = some true
-- composites: Mersenne composite `2^11 − 1 = 23·89`, `341 = 11·31`, `561`, an even number
#guard llTest (AzNat.ofNat 2047) = some false
#guard llTest (AzNat.ofNat 341) = some false
#guard llTest (AzNat.ofNat 561) = some false
#guard llTest (AzNat.ofNat 1000) = some false
-- small cases
#guard llTest (AzNat.ofNat 2) = some true
#guard llTest (AzNat.ofNat 1) = some false
#guard llTest (AzNat.ofNat 3) = some true
#guard llTest (AzNat.ofNat 7) = some true
#guard llTest (AzNat.ofNat 9) = some false

end APRCL

end Azurite
