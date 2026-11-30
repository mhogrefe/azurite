/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.Pow

/-! Tests of `Azurite.AzZModPow2.Pow`. -/

section Tests

open Azurite Azurite.AzZModPow2

-- `3^4 = 81 ≡ 1 (mod 16)`, `2^10 = 1024 ≡ 0 (mod 256)`, `7^0 = 1`.
#guard Azurite.AzZModPow2.toString ((AzZModPow2.ofNat 4 3).pow 4) == "1"
#guard Azurite.AzZModPow2.toString ((AzZModPow2.ofNat 8 2).pow 10) == "0"
#guard Azurite.AzZModPow2.toString ((AzZModPow2.ofNat 8 7).pow 0) == "1"
-- `3^20 = 3486784401`, already `< 2^32`.
#guard Azurite.AzZModPow2.toString ((AzZModPow2.ofNat 32 3).pow 20) == "3486784401"
-- Multi-limb modulus: `123456789^50 mod 2^128 = 13523750621578854313149582633077514233`.
#guard Azurite.AzZModPow2.toString ((AzZModPow2.ofNat 128 123456789).pow 50) ==
  "13523750621578854313149582633077514233"

end Tests
