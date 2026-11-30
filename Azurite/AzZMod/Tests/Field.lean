/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Field

/-! Tests of `Azurite.AzZMod.Field`. -/

section Tests

open Azurite Azurite.AzZMod

private instance : Fact (Nat.Prime (AzNat.ofNat 7).toNat) := ⟨by rw [AzNat.toNat_ofNat]; decide⟩

-- In `ℤ/7`: `3⁻¹ = 5`, `1/3 = 5`, `6/2 = 3` (`2⁻¹ = 4`, `6·4 = 24 ≡ 3`).
#guard Azurite.AzZMod.toString ((AzZMod.ofNat (AzNat.ofNat 7) 3)⁻¹) == "5"
#guard Azurite.AzZMod.toString
  (AzZMod.ofNat (AzNat.ofNat 7) 1 / AzZMod.ofNat (AzNat.ofNat 7) 3) == "5"
#guard Azurite.AzZMod.toString
  (AzZMod.ofNat (AzNat.ofNat 7) 6 / AzZMod.ofNat (AzNat.ofNat 7) 2) == "3"
-- `0⁻¹ = 0`.
#guard Azurite.AzZMod.toString ((AzZMod.ofNat (AzNat.ofNat 7) 0)⁻¹) == "0"
-- `a / a = 1` for nonzero `a`.
#guard Azurite.AzZMod.toString
  (AzZMod.ofNat (AzNat.ofNat 7) 4 / AzZMod.ofNat (AzNat.ofNat 7) 4) == "1"

end Tests
