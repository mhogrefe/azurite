/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.CompressFast

namespace Azurite

namespace CappedRoundRobin

variable {m : ℕ}

end CappedRoundRobin

namespace CompressFast

open CappedRoundRobin

variable {m : ℕ}

open ExhaustiveGenerator

/-! ### Guards

Small cross-checks of `countBelow` against the brute-force filter count. The
generator-level guards — `countBelow` = `rankSpec` on the raw capped
builders, `fastUnrank` = spec `unrank`, and the `10^12 + 39`-card scale
demonstration — live with the builders and bridges in `FairCapped.lean`. -/

-- `Ordering × Ordering`-shaped caps (all-capped, cards `3 × 3` on `2 + 2`
-- bits, 9 live among 16 valid counters): `countBelow` = brute-force filter
-- count.
#guard (List.range 64).all fun n =>
  countBelow ![some 2, some 2] ![3, 3] n
    == ((List.range n).filter fun k => decide (Live ![some 2, some 2] ![3, 3] k)).length

-- `Ordering × AzNat`-shaped caps (mixed): same sweep on the mixed regime.
#guard (List.range 64).all fun n =>
  countBelow ![some 2, none] ![3, 0] n
    == ((List.range n).filter fun k => decide (Live ![some 2, none] ![3, 0] k)).length

end CompressFast

end Azurite
