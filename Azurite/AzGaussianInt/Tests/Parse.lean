/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Parse
import Azurite.AzInt.Equiv.Basic

/-! Tests of `Azurite.AzGaussianInt.ToString` and `Azurite.AzGaussianInt.Parse`. -/

section Tests
open Azurite

-- The canonical forms round-trip.
#guard ["0", "1", "-1", "i", "-i", "2+3i", "-2-3i", "2-3i", "-2+3i", "2+i", "2-i", "-2+i",
    "-2-i", "3i", "-3i", "123456789012345678901234567890-98765432109876543210i"].all
  fun s => (AzGaussianInt.parse s).map AzGaussianInt.toString == some s

-- The printer on constructed values.
#guard AzGaussianInt.toString 0 == "0"
#guard AzGaussianInt.toString 1 == "1"
#guard AzGaussianInt.toString AzGaussianInt.i == "i"
#guard AzGaussianInt.toString ⟨0, -1⟩ == "-i"
#guard AzGaussianInt.toString ⟨AzInt.ofInt (-2), AzInt.ofInt (-3)⟩ == "-2-3i"
#guard toString (AzGaussianInt.ofAzInt (AzInt.ofInt (-5))) == "-5"

-- Non-canonical forms accepted by the component parser.
#guard (AzGaussianInt.parse "2+0i").map AzGaussianInt.toString == some "2"
#guard (AzGaussianInt.parse "0+3i").map AzGaussianInt.toString == some "3i"
#guard (AzGaussianInt.parse "1i").map AzGaussianInt.toString == some "i"
#guard (AzGaussianInt.parse "-1i").map AzGaussianInt.toString == some "-i"
#guard (AzGaussianInt.parse "0x10+0b11i").map AzGaussianInt.toString == some "16+3i"

-- Rejected inputs.
#guard ["", "+3i", "2+-3i", "-0i", "-0", "i2", "2i3", "--i", "2+", "2-", "+", "-", "ii", "2+3",
    "2 + 3i", "3i+2", "a+bi"].all fun s => (AzGaussianInt.parse s).isNone
end Tests
