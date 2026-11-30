/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.ParsableElement

/-! Tests of `Azurite.AzZMod.ParsableElement`. -/

section Tests
open Azurite Azurite.AzZMod

-- The facade renders the canonical residue as decimal and round-trips.
-- `19 mod 7 = 5`; `456 < 1000`.
#guard (String.ofList (ParsableElement.toChars (AzZMod.ofNat (AzNat.ofNat 7) 19))) == "5"
#guard (String.ofList (ParsableElement.toChars (AzZMod.ofNat (AzNat.ofNat 1000) 456))) == "456"
#guard ((ParsableElement.parseChars (ParsableElement.toChars (AzZMod.ofNat (AzNat.ofNat 1000) 456))
  : Option (AzZMod (AzNat.ofNat 1000))).map AzZMod.val) == some (AzZMod.ofNat (AzNat.ofNat 1000) 456).val
end Tests
