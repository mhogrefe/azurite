/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.UInt64.MaxPow

namespace UInt64

-- Sanity checks.
-- 10^19 = 10_000_000_000_000_000_000 fits in UInt64 (MAX = 2^64 - 1 ≈ 1.84e19).
#guard maxPow 10 == (10000000000000000000, 19)
-- 2^63 is the largest 2-power below 2^64.
#guard maxPow 2 == (9223372036854775808, 63)
-- 16^15 = 2^60.
#guard maxPow 16 == (1152921504606846976, 15)
-- 3^40 ≈ 1.22e19 fits; 3^41 doesn't.
#guard maxPow 3 == (12157665459056928801, 40)
-- Degenerate bases.
#guard maxPow 0 == (1, 0)
#guard maxPow 1 == (1, 0)
-- Single-power bases: base itself already saturates one digit.
#guard maxPow 0xFFFF_FFFF_FFFF_FFFF == (0xFFFF_FFFF_FFFF_FFFF, 1)
#guard maxPow 0x8000_0000_0000_0000 == (0x8000_0000_0000_0000, 1)

end UInt64
