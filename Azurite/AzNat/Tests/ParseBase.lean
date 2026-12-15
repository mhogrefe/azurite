/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.ParseBase

namespace Azurite

-- Default decimal.
#guard (AzNat.parse "123").map AzNat.toString == some "123"
#guard (AzNat.parse "0").map AzNat.toString == some "0"
#guard (AzNat.parse "12345").map AzNat.toString == some "12345"

-- Empty / malformed input.
#guard AzNat.parse "" = none
#guard AzNat.parse "12abc" = none
#guard AzNat.parse "0x" = none
#guard AzNat.parse "0b" = none

-- Auto-detected prefix (lowercase only).
#guard (AzNat.parse "0b101").map AzNat.toString == some "5"
#guard (AzNat.parse "0xff").map AzNat.toString == some "255"
#guard (AzNat.parse "0o17").map AzNat.toString == some "15"
#guard (AzNat.parse "0xDEADBEEF").map AzNat.toString == some "3735928559"

-- Uppercase prefixes are not recognised (matches Lean / C / Rust convention).
-- "0X" / "0B" / "0O" fall through to decimal parsing and fail on the second char.
#guard AzNat.parse "0XFF" = none
#guard AzNat.parse "0B101" = none

-- Mixed case in hex digits is fine.
#guard (AzNat.parse "0xDeAdBeEf").map AzNat.toString == some "3735928559"

-- Base given, prefix ignored.
#guard (AzNat.parseBase 10 "123").map AzNat.toString == some "123"
#guard (AzNat.parseBase 16 "ff").map AzNat.toString == some "255"
#guard (AzNat.parseBase 16 "FF").map AzNat.toString == some "255"
#guard (AzNat.parseBase 2 "101").map AzNat.toString == some "5"
#guard (AzNat.parseBase 8 "755").map AzNat.toString == some "493"

-- Prefix stripped regardless of match with the user-supplied base.
#guard (AzNat.parseBase 16 "0xff").map AzNat.toString == some "255"
-- "0x10" with parseBase 10 strips the "0x" and parses "10" in decimal.
#guard (AzNat.parseBase 10 "0x10").map AzNat.toString == some "10"

-- Up-to base 36, both cases.
#guard (AzNat.parseBase 36 "z").map AzNat.toString == some "35"
#guard (AzNat.parseBase 36 "Z").map AzNat.toString == some "35"
#guard (AzNat.parseBase 36 "10").map AzNat.toString == some "36"

-- Out-of-range bases.
#guard AzNat.parseBase 1 "0" = none
#guard AzNat.parseBase 63 "0" = none
#guard (AzNat.parseBase 37 "0").map AzNat.toString == some "0"

-- Invalid digit (digit ≥ base).
#guard AzNat.parseBase 10 "12a" = none
#guard AzNat.parseBase 2 "012" = none
#guard AzNat.parseBase 10 "12A" = none

-- Leading zeros allowed.
#guard (AzNat.parse "007").map AzNat.toString == some "7"
#guard (AzNat.parseBase 16 "0000ff").map AzNat.toString == some "255"

-- Round-trip via `parse` and `toString`.
#guard AzNat.parse (AzNat.ofLimbs #[12345]).toString = some (AzNat.ofLimbs #[12345])
#guard AzNat.parse (AzNat.ofLimbs #[0xDEADBEEF]).toString = some (AzNat.ofLimbs #[0xDEADBEEF])

-- Multi-limb values.
#guard (AzNat.parse "18446744073709551616").map AzNat.toString == some "18446744073709551616"
#guard (AzNat.parse "36893488147419103233").map AzNat.toString == some "36893488147419103233"
#guard (AzNat.parse "0xffffffffffffffff").map AzNat.toString == some "18446744073709551615"
#guard (AzNat.parse "0x10000000000000000").map AzNat.toString == some "18446744073709551616"

end Azurite
