/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.BitScan
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

/-! `#guard` tests for `indexOfNextFalseBit` and `indexOfNextTrueBit`. -/

-- Malachite's examples: 0xb00000000 = 47244640256
#guard [0, 20, 31, 32, 33, 34, 35, 100].map ((N "47244640256").indexOfNextFalseBit ·)
  = [0, 20, 31, 34, 34, 34, 36, 100]
#guard [0, 20, 31, 32, 33, 34, 35, 36, 100].map ((N "47244640256").indexOfNextTrueBit ·)
  = [some 32, some 32, some 32, some 32, some 33, some 35, some 35, none, none]

-- zero
#guard (N "0").indexOfNextFalseBit 7 = 7
#guard (N "0").indexOfNextTrueBit 0 = none

-- 2^200 − 1 − 2^130 − 2^64: runs of ones crossing limb boundaries
#guard [0, 65, 131].map
    ((N "1606938044258990275540600962873478848668331048608992052903935").indexOfNextFalseBit ·)
  = [64, 130, 200]
#guard [64, 130, 200].map
    ((N "1606938044258990275540600962873478848668331048608992052903935").indexOfNextTrueBit ·)
  = [some 65, some 131, none]

-- 2^200 + 2^130: whole zero limbs are skipped
#guard [0, 131, 201].map
    ((N "1606938044258990275543323221808846356376056492212519908147200").indexOfNextTrueBit ·)
  = [some 130, some 200, none]
#guard (N "1606938044258990275543323221808846356376056492212519908147200").indexOfNextFalseBit 200
  = 201
