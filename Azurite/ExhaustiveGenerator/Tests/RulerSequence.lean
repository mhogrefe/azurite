/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.RulerSequence

namespace Azurite

open ExhaustiveGenerator

-- The Malachite doctest, verbatim.
#guard (List.range 20).map rulerSequence
  = [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2]

-- Tightness at depth: position `2^20 - 1` attains `20`.
#guard rulerSequence (2 ^ 20 - 1) == 20

-- Occurrence positions: value `5` at `2^5 - 1 + m * 2^6` for `m = 0, 3, 100`.
#guard rulerSequence (2 ^ 5 - 1) == 5
#guard rulerSequence (2 ^ 5 - 1 + 3 * 2 ^ 6) == 5
#guard rulerSequence (2 ^ 5 - 1 + 100 * 2 ^ 6) == 5

-- Growth: the whole first `2^10`-block stays within `log₂`.
#guard (List.range 1024).all fun n => rulerSequence n ≤ Nat.log 2 (n + 1)

-- Density sanity: in any `2^k`-block, half the values are `0`.
#guard ((List.range 64).map rulerSequence).count 0 == 32
#guard ((List.range 64).map rulerSequence).count 1 == 16

end Azurite
