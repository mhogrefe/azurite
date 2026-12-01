/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.UInt64.OfDigits

namespace UInt64

-- Sanity checks.
-- Direct construction in various bases.
#guard ofDigits 10 #[5, 4, 3, 2, 1] = 12345
#guard ofDigits 10 #[] = 0
#guard ofDigits 16 #[0xF, 0xE, 0xE, 0xB, 0xD, 0xA, 0xE, 0xD] = 0xDEADBEEF
#guard ofDigits 2 #[0, 1, 1, 0, 1] = 0b10110
#guard ofDigits 8 #[5, 5, 7] = 0o755

-- Round-trip with `digits`.
#guard ofDigits 10 (digits 10 12345) = 12345
#guard ofDigits 16 (digits 16 0xDEADBEEF) = 0xDEADBEEF
#guard ofDigits 2 (digits 2 1234567890) = 1234567890
#guard ofDigits 10 (digits 10 0xFFFF_FFFF_FFFF_FFFF) = 0xFFFF_FFFF_FFFF_FFFF

-- Top-bit-set values still round-trip.
#guard ofDigits 16 (digits 16 0x8000_0000_0000_0000) = 0x8000_0000_0000_0000

end UInt64
