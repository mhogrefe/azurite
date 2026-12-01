/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Sub
import Azurite.AzNat.Instances

namespace Azurite.AzNat

-- Malachite's `checked_sub`: `none` when the difference would be negative.
#guard (ofNat 7).checkedSub (ofNat 5) == some (ofNat 2)
#guard (ofNat 5).checkedSub (ofNat 7) == none
#guard (ofNat 5).checkedSub (ofNat 5) == some 0
#guard (0 : AzNat).checkedSub 0 == some 0
#guard (ofNat 5).checkedSub 0 == some (ofNat 5)
#guard (0 : AzNat).checkedSub (ofNat 5) == none
#guard (ofNat (2 ^ 128)).checkedSub (ofNat (2 ^ 128 + 1)) == none
#guard (ofNat (2 ^ 128)).checkedSub 1 == some (ofNat (2 ^ 128 - 1))
#guard (ofNat (2 ^ 64)).checkedSub (ofNat (2 ^ 200)) == none
#guard (ofNat (2 ^ 200)).checkedSub (ofNat (2 ^ 64)) == some (ofNat (2 ^ 200 - 2 ^ 64))
#guard (ofNat (2 ^ 192 + 5)).checkedSub (ofNat (2 ^ 192 + 6)) == none

end Azurite.AzNat
