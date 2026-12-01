/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.FairVecs

namespace Azurite

open ExhaustiveGenerator

-- Length 2: the fair pairs table as lists (Malachite
-- `exhaustive_vecs_fixed_length_from_single(2, …)` doctest prefix).
#guard (firstN (List.Vector AzNat 2) 10).map (fun v => v.toList.map (·.toNat))
  = [[0, 0], [0, 1], [1, 0], [1, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 0], [2, 1]]

-- Length 3: Malachite `exhaustive_vecs_fixed_length_from_single(3, …)` test
-- sequence (20 terms) — identical to the flat triples order.
#guard (firstN (List.Vector AzNat 3) 20).map (fun v => v.toList.map (·.toNat))
  = [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1],
     [0, 0, 2], [0, 0, 3], [0, 1, 2], [0, 1, 3], [1, 0, 2], [1, 0, 3], [1, 1, 2], [1, 1, 3],
     [0, 2, 0], [0, 2, 1], [0, 3, 0], [0, 3, 1]]

-- Length 0: the single empty vec (and the enumeration caps at 1).
#guard (firstN (List.Vector AzNat 0) 10).map (fun v => v.toList.map (·.toNat)) = [[]]
#guard (firstN (List.Vector AzNat 0) 10).length == 1

-- Length 1: the component order (`roundRobin 1` deinterleave is the identity).
#guard (firstN (List.Vector AzNat 1) 5).map (fun v => v.toList.map (·.toNat))
  = [[0], [1], [2], [3], [4]]

-- Balance spot check: `k = 511 = 0b111111111` (9 set bits) at length 3 splits
-- as 3 bits per coordinate, so all three coordinates are `7 ≈ 511^⅓`.
#guard (gen (T := List.Vector AzNat 3) 511).map (fun v => v.toList.map (·.toNat))
  = some [7, 7, 7]

end Azurite
