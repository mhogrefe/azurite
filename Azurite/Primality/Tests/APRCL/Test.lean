/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Primality.APRCL.Test

namespace Azurite

namespace APRCL

open AzZMod

section Checks

variable (n : AzNat) [Fact (1 < n.toNat)]

end Checks

/-! ### Guards -/

#guard aprclTest (AzNat.ofNat 1000003) = some true
#guard aprclTest (AzNat.ofNat 1000033) = some true
#guard aprclTest (AzNat.ofNat 999983) = some true
#guard aprclTest (AzNat.ofNat 1000001) = some false        -- 101 · 9901
#guard aprclTest (AzNat.ofNat 8191) = some true
#guard aprclTest (AzNat.ofNat 561) = some false
#guard aprclTest (AzNat.parse "1000000000000000003").get! = some true  -- 10^18 + 3, prime
#guard aprclTest (AzNat.parse "1000000000000000009").get! = some true  -- 10^18 + 9, prime

end APRCL

end Azurite
