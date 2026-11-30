/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.Conversion

/-! Tests of `Azurite.AzZModPow2.Conversion`. -/

section Tests
open Azurite Azurite.AzZModPow2
-- `ℤ/16`: `+19 → 3`, `-1 → 15`, `-19 → 13`; `ℤ/256`: `-200 → 56`.
#guard Azurite.AzZModPow2.toString (ofAzInt 4 (AzInt.mkNorm true (AzNat.ofNat 19))) == "3"
#guard Azurite.AzZModPow2.toString (ofAzInt 4 (AzInt.mkNorm false (AzNat.ofNat 1))) == "15"
#guard Azurite.AzZModPow2.toString (ofAzInt 4 (AzInt.mkNorm false (AzNat.ofNat 19))) == "13"
#guard Azurite.AzZModPow2.toString (ofAzInt 8 (AzInt.mkNorm false (AzNat.ofNat 200))) == "56"
#guard Azurite.AzZModPow2.toString (ofAzInt 4 (AzInt.mkNorm true (AzNat.ofNat 0))) == "0"
end Tests
