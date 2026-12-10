/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.AssignBits
import Azurite.AzNat.GetBits
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

/-! `#guard` tests for `assignBits` (and `getBits`). -/

-- Malachite's examples
#guard toString ((N "123").assignBits 5 7 (N "456")) = "27"
#guard toString ((N "123").assignBits 64 128 (N "456")) = "8411715297611555537019"
#guard toString ((N "123").assignBits 80 100 (N "456")) = "551270173744270903666016379"

-- empty and reversed ranges leave `n` unchanged
#guard toString ((N "123").assignBits 5 5 (N "456")) = "123"
#guard toString ((N "123").assignBits 7 5 (N "456")) = "123"

-- clearing / overwriting across limb boundaries in 2^200 − 1
#guard toString ((N
    "1606938044258990275541962092341162602522202993782792835301375").assignBits 3 150 (N "0"))
  = "1606938044258988848294269386381281544236233544287656452554759"
#guard toString ((N
    "1606938044258990275541962092341162602522202993782792835301375").assignBits 60 70 (N "5"))
  = "1606938044258990275541962092341162602521029319691103065079807"

-- reading the block back
#guard toString (((N "123").assignBits 80 100 (N "456")).getBits 80 100) = "456"
#guard toString (((N "123").assignBits 5 7 (N "456")).getBits 5 7) = "0"
