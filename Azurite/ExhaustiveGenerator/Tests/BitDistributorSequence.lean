/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.BitDistributorSequence

namespace Azurite

open ExhaustiveGenerator

-- Doctest 1, verbatim: `bit_distributor_sequence(normal(1), normal(2))`.
#guard (List.range 50).map (bitDistributorSequenceNormal 1 2 (by norm_num) (by norm_num))
  = [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2,
     3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1]

-- Doctest 2, verbatim: `bit_distributor_sequence(normal(2), normal(1))`.
#guard (List.range 50).map (bitDistributorSequenceNormal 2 1 (by norm_num) (by norm_num))
  = [0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 8, 9, 10, 11, 8, 9, 10, 11, 12, 13, 14,
     15, 12, 13, 14, 15, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 8, 9]

-- Weights `1, 1`: OEIS A059905 (the even-indexed bits of `n`).
#guard (List.range 16).map (bitDistributorSequenceNormal 1 1 (by norm_num) (by norm_num))
  = [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 0, 1, 2, 3, 2, 3]

-- `x` tiny, `y` normal (`[normal(1), tiny()]` distributor): the streamed slot
-- reads the RULER positions `{0, 1, 3, 7, …}` — slow growth.
#guard (List.range 16).map (bitDistributorSequence fairPairAssignmentTinySecond)
  = [0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7]

-- `x` normal, `y` tiny (`[tiny(), normal(1)]` distributor): the streamed slot
-- reads everything EXCEPT the ruler positions — fast growth.
#guard (List.range 16).map (bitDistributorSequence fairPairAssignmentTinyFirst)
  = [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1]

-- Recurrence at depth: value `5` recurs past `10^6` in the `2,1` doctest
-- configuration (the theorem made concrete: `deinterleave 0` of the witness
-- sweeps, `deinterleave 1` stays pinned).
#guard (let P := weightedRoundRobin ![1, 2] (by norm_num) (by decide);
  bitDistributorSequence P (P.interleave ![10 ^ 6, 5])) == 5

end Azurite
