/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.Parse

/-! Tests of `Azurite.AzZModPow2.Parse`. -/

section Tests
open Azurite Azurite.AzZModPow2
-- `"19"` reduces to `3` in `ℤ/16`; failure propagates as `none`.
#guard ((AzZModPow2.parse (k := 4) "19").map AzZModPow2.val) == some (AzNat.ofNat 3)
#guard ((AzZModPow2.parse (k := 8) "200").map AzZModPow2.val) == some (AzNat.ofNat 200)
#guard ((AzZModPow2.parse (k := 4) "not a number").map AzZModPow2.val) == none
end Tests
