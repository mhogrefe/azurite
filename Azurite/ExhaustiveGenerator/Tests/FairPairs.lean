/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.FairPairs

namespace Azurite

namespace ExhaustiveGenerator

variable {T : Type*}

end ExhaustiveGenerator

open ExhaustiveGenerator

#guard (firstN (AzNat × AzNat) 10).map (fun p => (p.1.toNat, p.2.toNat))
  = [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1)]

-- Heterogeneous: `AzNat × AzInt`, second component in `integersGen` order
-- `0, 1, -1, 2, -2, …`.
#guard (firstN (AzNat × AzInt) 8).map (fun p => (p.1.toNat, p.2.toInt))
  = [(0, 0), (0, 1), (1, 0), (1, 1), (0, -1), (0, 2), (1, -1), (1, 2)]

-- Deeper fairness spot check: `k = 100 = 0b1100100`; fst reads the odd bits
-- (`0b100 = 4`), snd the even bits (`0b1010 = 10`) — both `≈ √100`.
#guard (gen (T := AzNat × AzNat) 100).map (fun p => (p.1.toNat, p.2.toNat)) = some (4, 10)

-- Round-trip: the index of `(2, 1)` computed via `interleave` is `9`, exactly
-- where the doctest prefix above found it.
#guard fairPairAssignment.interleave ![2, 1] == 9
#guard ((firstN (AzNat × AzNat) 10)[fairPairAssignment.interleave ![2, 1]]?).map
    (fun p => (p.1.toNat, p.2.toNat)) = some (2, 1)

end Azurite
