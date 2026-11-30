/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.MillerRabin

/-! Tests of `Azurite.AzNat.Prime.MillerRabin`. -/

section Tests

open Azurite Azurite.AzNat

private def mr (n : ℕ) : Bool :=
  millerRabin (AzNat.ofNat n) 8 0

#guard mr 2 && mr 3 && mr 5 && mr 7 && mr 97 && mr 1009
#guard !(mr 0) && !(mr 1) && !(mr 4) && !(mr 9) && !(mr 91) && !(mr 1001)
-- Carmichael numbers (Fermat liars for all coprime bases)
#guard !(mr 561) && !(mr 1105) && !(mr 41041)
-- 2047 = 23·89 passes base 2 alone…
#guard millerRabinBases (AzNat.ofNat 2047) [AzNat.ofNat 2]
-- …but not the driver
#guard !(mr 2047)
-- Mersenne prime 2^61 − 1 and neighbors
#guard mr 2305843009213693951
#guard !(mr 2305843009213693949) && !(mr 2305843009213693953)

end Tests
