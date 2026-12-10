/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.CountOnes
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

/-! `#guard` tests for `countOnes`. -/

#guard (N "0").countOnes = 0
#guard (N "1").countOnes = 1
#guard (N "105").countOnes = 4
#guard (N "18446744073709551615").countOnes = 64
#guard (N "1000000000000000000000000000000").countOnes = 37
-- 2^200 + 2^130 + 2^64 + 1
#guard (N "1606938044258990275543323221808846356376074938956593617698817").countOnes = 4
-- 2^200 − 1
#guard (N "1606938044258990275541962092341162602522202993782792835301375").countOnes = 200
-- 3^300
#guard (N ("136891479058588375991326027382088315966463695625337436471480190078368997177499076593" ++
  "800206155688941388250484440597994042813512732765695774566001")).countOnes = 244
