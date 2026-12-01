/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.LimbDigitsPow2

namespace Azurite

-- k = 64 short-circuit: limbs ARE the digits.
-- 2^64 = 1 + 1*2^64, limbs = [0, 1]
#guard ((AzNat.ofLimbs #[0, 1]).limbDigitsPow2 64) = #[0, 1]
-- AzNat 100 fits in one limb.
#guard ((AzNat.ofLimbs #[100]).limbDigitsPow2 64) = #[100]
-- Zero: empty digit array.
#guard ((0 : AzNat).limbDigitsPow2 64) = #[]

-- k | 64 with k < 64 (digitsPow2 path).
-- 100 in base 16 = 0x64, LSB-first hex digits [4, 6].
#guard ((AzNat.ofLimbs #[100]).limbDigitsPow2 4) = #[4, 6]
-- 0xFFFF_FFFF_FFFF_FFFF in base 16 = 16 hex Fs.
#guard ((AzNat.ofLimbs #[0xFFFF_FFFF_FFFF_FFFF]).limbDigitsPow2 4) =
       #[0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF, 0xF]
-- Cross-limb in base 2^32: limbs [a, b] split as [a-low, a-high, b-low, b-high].
-- 1 + 1*2^64 has limbs [1, 1], in base 2^32 digits [1, 0, 1] (trailing zero from b-high trimmed).
#guard ((AzNat.ofLimbs #[1, 1]).limbDigitsPow2 32) = #[1, 0, 1]

-- k ∤ 64 (getBits path).
-- 100 in base 8 (k=3): 100 = 4 + 4*8 + 1*64 = 0o144, LSB-first [4, 4, 1].
#guard ((AzNat.ofLimbs #[100]).limbDigitsPow2 3) = #[4, 4, 1]
-- Cross-limb base 2^5: 2^64 = ... base 32. 2^64 / 32^12 = 32^... let's just check digit 12.
-- 2^64 has limbs [0, 1]. In base 32: 2^64 = 32^(64/5) ... not clean.
-- Instead, check a simpler cross-limb pattern via 2^65 = 36893488147419103232.
-- Limbs of 2^65 = [0, 2]. In base 32 (k=5): 2^65 = 2 * 2^64 = 2 * 32^12.8 — fractional.
-- Just check round-trip property: bit 65 should appear at base-32 position 13.
-- digit 13 = bits [65, 70) of n. Bit 65 = 1, rest 0. So digit 13 = 1. All others below are 0.
#guard ((AzNat.ofLimbs #[0, 2]).limbDigitsPow2 5) =
       #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
-- Zero gives empty.
#guard ((0 : AzNat).limbDigitsPow2 3) = #[]

-- Degenerate (k out of range).
#guard ((AzNat.ofLimbs #[42]).limbDigitsPow2 0) = #[]
#guard ((AzNat.ofLimbs #[42]).limbDigitsPow2 65) = #[]

end Azurite
