/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.LimbDigits

namespace Azurite

-- Sanity checks.
-- Single limb, non-power-of-2 base.
#guard ((AzNat.ofLimbs #[100]).limbDigits 10) = #[0, 0, 1]
#guard ((AzNat.ofLimbs #[12345]).limbDigits 10) = #[5, 4, 3, 2, 1]
#guard ((0 : AzNat).limbDigits 10) = #[]
#guard ((1 : AzNat).limbDigits 10) = #[1]

-- Power-of-2 base routes through `limbDigitsPow2`.
#guard ((AzNat.ofLimbs #[0xDEADBEEF]).limbDigits 16) =
       #[0xF, 0xE, 0xE, 0xB, 0xD, 0xA, 0xE, 0xD]
#guard ((AzNat.ofLimbs #[0xDEADBEEF]).limbDigits 2) =
       (AzNat.ofLimbs #[0xDEADBEEF]).limbDigitsPow2 1

-- Multi-limb, non-power-of-2 base: 2^64 = 18446744073709551616 in decimal.
#guard ((AzNat.ofLimbs #[0, 1]).limbDigits 10) =
       #[6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1]

-- Degenerate (b < 2).
#guard ((AzNat.ofLimbs #[42]).limbDigits 0) = #[]
#guard ((AzNat.ofLimbs #[42]).limbDigits 1) = #[]

end Azurite
