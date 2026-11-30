/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.ParsableCoeff.AzZMod

/-! Tests of `Azurite.AzMvPolynomial.ParsableCoeff.AzZMod`. -/

section Tests
open Azurite Azurite.AzZMod

private instance : Fact (1 < (AzNat.ofNat 7).toNat) := ⟨by rw [AzNat.toNat_ofNat]; decide⟩

-- The coefficient facade renders/round-trips through `ParsableCoeff`.  `19 mod 7 = 5`.
#guard (String.ofList (ParsableCoeff.toChars (AzZMod.ofNat (AzNat.ofNat 7) 19))) == "5"
#guard ((ParsableCoeff.parseChars (ParsableCoeff.toChars (AzZMod.ofNat (AzNat.ofNat 7) 19))
  : Option (AzZMod (AzNat.ofNat 7))).map AzZMod.val) == some (AzZMod.ofNat (AzNat.ofNat 7) 5).val
end Tests
