/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.ToStringBase

namespace Azurite

-- Decimal path agrees with the underlying `parse` round-trip.
#guard (AzNat.ofLimbs #[12345]).toString = "12345"
#guard (0 : AzNat).toString = "0"
#guard (1 : AzNat).toString = "1"
#guard (AzNat.ofLimbs #[0, 1]).toString = "18446744073709551616"
#guard (AzNat.ofLimbs #[1, 2]).toString = "36893488147419103233"

-- Base 2 / 8 / 16 (no prefix).
#guard (AzNat.ofLimbs #[100]).toStringBase 16 = "64"
#guard (AzNat.ofLimbs #[0xDEADBEEF]).toStringBase 16 = "deadbeef"
#guard (AzNat.ofLimbs #[100]).toStringBase 2 = "1100100"
#guard (AzNat.ofLimbs #[0o755]).toStringBase 8 = "755"
#guard (0 : AzNat).toStringBase 16 = "0"

-- Base > 10: lowercase letters by default; uppercase via the explicit flag.
#guard (AzNat.ofLimbs #[35]).toStringBase 36 = "z"
#guard (AzNat.ofLimbs #[35]).toStringBaseWith 36 true false = "Z"
#guard (AzNat.ofLimbs #[0xDEADBEEF]).toStringBaseWith 16 true false = "DEADBEEF"

-- Prefix flag: applies only for b ∈ {2, 8, 16}.
#guard (AzNat.ofLimbs #[100]).toStringBaseWith 16 false true = "0x64"
#guard (AzNat.ofLimbs #[100]).toStringBaseWith 2 false true = "0b1100100"
#guard (AzNat.ofLimbs #[0o755]).toStringBaseWith 8 false true = "0o755"
#guard (AzNat.ofLimbs #[100]).toStringBaseWith 10 false true = "100" -- no prefix at b=10
#guard (AzNat.ofLimbs #[0xDEADBEEF]).toStringBaseWith 16 true true = "0xDEADBEEF"
#guard (0 : AzNat).toStringBaseWith 16 false true = "0x0"

-- Out-of-range bases: empty string.
#guard (AzNat.ofLimbs #[100]).toStringBase 1 = ""
#guard (AzNat.ofLimbs #[100]).toStringBase 63 = ""
#guard (AzNat.ofLimbs #[100]).toStringBase 37 = "2Q"

end Azurite
