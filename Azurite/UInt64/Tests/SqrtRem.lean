/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.UInt64.SqrtRem

section Examples

open Azurite.UInt64

-- Perfect squares and basic values.
#guard sqrtRem 0 = (0, 0)
#guard sqrtRem 1 = (1, 0)
#guard sqrtRem 2 = (1, 1)
#guard sqrtRem 3 = (1, 2)
#guard sqrtRem 4 = (2, 0)
#guard sqrtRem 100 = (10, 0)
#guard sqrtRem 101 = (10, 1)
#guard sqrtRem 9999 = (99, 198)
#guard sqrtRem 10000 = (100, 0)

-- Just below and above 2^53 (Float precision boundary).
#guard sqrtRem (((1 : UInt64) <<< 53) - 1) = (94906265, 118490766)
#guard sqrtRem ((1 : UInt64) <<< 53) = (94906265, 118490767)

-- Powers of two above the Float-exact range.
#guard sqrtRem ((1 : UInt64) <<< 60) = ((1 : UInt64) <<< 30, 0)
#guard sqrtRem (((1 : UInt64) <<< 60) + 1) = ((1 : UInt64) <<< 30, 1)
#guard sqrtRem ((1 : UInt64) <<< 62) = ((1 : UInt64) <<< 31, 0)

-- Near UInt64.maxValue (the Float guess overflows to 2^32 here; the
-- clamp + down-correction must recover).
#guard sqrtRem ((0 : UInt64) - 1) = (4294967295, 8589934590)
#guard sqrtRem ((4294967295 : UInt64) * 4294967295) = (4294967295, 0)

end Examples
