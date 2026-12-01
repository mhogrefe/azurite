/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.UInt64.Digits

namespace UInt64

-- Sanity checks (hex, octal, decimal, base 2).
-- 0xDEADBEEF in hex, LSB-first: [F, E, E, B, D, A, E, D].
#guard UInt64.digitsPow2 4 0xDEADBEEF ==
       #[0xF, 0xE, 0xE, 0xB, 0xD, 0xA, 0xE, 0xD]
-- 0o755 in octal, LSB-first: [5, 5, 7].
#guard UInt64.digitsPow2 3 0o755 == #[5, 5, 7]
-- Single bits.
#guard UInt64.digitsPow2 1 0b10110 == #[0, 1, 1, 0, 1]
-- Zero.
#guard UInt64.digitsPow2 4 0 == #[]
-- Top-bit-set UInt64 (matches the boxed-Nat boundary).
#guard UInt64.digitsPow2 4 0xF000_0000_0000_0000 ==
       #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xF]

-- Generic dispatcher: hex routes through digitsPow2.
#guard UInt64.digits 16 0xDEADBEEF == UInt64.digitsPow2 4 0xDEADBEEF
-- Generic dispatcher: base 10 uses div+mod.
#guard UInt64.digits 10 12345 == #[5, 4, 3, 2, 1]
#guard UInt64.digits 10 0 == #[]
-- Degenerate bases.
#guard UInt64.digits 0 42 == #[]
#guard UInt64.digits 1 42 == #[]

end UInt64
