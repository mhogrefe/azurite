/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.ParsableElement

/-! Tests of `Azurite.AzZModPow2.ParsableElement`. -/

section Tests
open Azurite Azurite.AzZModPow2

-- The facade renders the canonical residue as decimal and round-trips.
-- `19 mod 16 = 3` in `ℤ/16`; `200 < 256` in `ℤ/256`.
#guard (String.ofList (ParsableElement.toChars (AzZModPow2.ofNat 4 19))) == "3"
#guard (String.ofList (ParsableElement.toChars (AzZModPow2.ofNat 8 200))) == "200"
#guard ((ParsableElement.parseChars (ParsableElement.toChars (AzZModPow2.ofNat 8 200))
  : Option (AzZModPow2 8)).map AzZModPow2.val) == some (AzZModPow2.ofNat 8 200).val
end Tests
