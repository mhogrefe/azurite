/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Conversion

/-! Tests of `Azurite.AzZMod.Conversion`. -/

section Tests
open Azurite Azurite.AzZMod
-- `ℤ/7`: `+19 → 5`, `-1 → 6`, `-19 → 2`, `-0 → 0`; `ℤ/1000`: `-456 → 544`.
#guard Azurite.AzZMod.toString (ofAzInt (AzNat.ofNat 7) (AzInt.mkNorm true (AzNat.ofNat 19))) == "5"
#guard Azurite.AzZMod.toString (ofAzInt (AzNat.ofNat 7) (AzInt.mkNorm false (AzNat.ofNat 1))) == "6"
#guard Azurite.AzZMod.toString (ofAzInt (AzNat.ofNat 7) (AzInt.mkNorm false (AzNat.ofNat 19))) == "2"
#guard Azurite.AzZMod.toString (ofAzInt (AzNat.ofNat 7) (AzInt.mkNorm true (AzNat.ofNat 0))) == "0"
#guard Azurite.AzZMod.toString (ofAzInt (AzNat.ofNat 1000) (AzInt.mkNorm false (AzNat.ofNat 456))) ==
  "544"
end Tests
