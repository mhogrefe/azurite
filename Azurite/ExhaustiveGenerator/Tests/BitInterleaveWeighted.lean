/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.BitInterleaveWeighted

namespace Azurite

variable {m : ℕ}

/-! ### Guards (pin Malachite's weighted semantics)

The `[normal(2); 3]` `bit_map_as_slice` doctest: consecutive weight-2 blocks
in decreasing slot order, `[2, 2, 1, 1, 0, 0]` repeating. -/

#guard (List.range 12).map
    (fun i => ((weightedRoundRobin ![2, 2, 2] (by omega) (by decide)).slotOf i).val)
  == [2, 2, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0]

-- Rust `bit_distributor_sequence(normal(1), normal(2))`: the constructor
-- SWAPS the arguments — `BitDistributor::new(&[y_output_type, x_output_type])`
-- with `x = normal(1)`, `y = normal(2)` — and streams `get_output(1)`. So the
-- doctest sequence is slot 1 of the WEIGHTS-`![2, 1]` distributor:
-- `[0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, …]` (grows like `n^(1/3)`).
#guard (List.range 50).map ((weightedRoundRobin ![2, 1] (by omega) (by decide)).deinterleave 1)
  == [0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3,
      2, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1]

-- Rust `bit_distributor_sequence(normal(2), normal(1))`: slot 1 of the
-- weights-`![1, 2]` distributor: `[0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, …]`
-- (grows like `n^(2/3)`).
#guard (List.range 50).map ((weightedRoundRobin ![1, 2] (by omega) (by decide)).deinterleave 1)
  == [0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 8, 9, 10, 11, 8, 9, 10, 11, 12,
      13, 14, 15, 12, 13, 14, 15, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 8, 9]

-- Round-trips both ways under weighted assignments.
#guard (let A := weightedRoundRobin ![1, 2] (by omega) (by decide);
  (List.range 40).all fun k => A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k] == k)
#guard (let A := weightedRoundRobin ![3, 1, 2] (by omega) (by decide);
  (List.range 40).all fun k =>
    A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k, A.deinterleave 2 k] == k)
#guard (let A := weightedRoundRobin ![1, 2] (by omega) (by decide);
  let k := A.interleave ![5, 11];
  (A.deinterleave 0 k, A.deinterleave 1 k)) == (5, 11)

end Azurite
