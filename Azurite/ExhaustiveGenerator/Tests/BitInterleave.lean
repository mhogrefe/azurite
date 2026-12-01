/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.BitInterleave

namespace Azurite

namespace BitAssignment

variable {m : ℕ} (A : BitAssignment m)

end BitAssignment

/-! ### Guards (pin Malachite's `Z`-order) -/

-- The exact `BitDistributor` pairs doctest (`[normal(1); 2]`): slot 0 = x owns
-- offset 1, slot 1 = y owns offset 0.
#guard (let A := roundRobin 2 (by norm_num);
  (List.range 10).map (fun k => (A.deinterleave 0 k, A.deinterleave 1 k)))
  == [(0,0),(0,1),(1,0),(1,1),(0,2),(0,3),(1,2),(1,3),(2,0),(2,1)]

-- `m = 3` spot checks. Offsets: slot 0 = 2, slot 1 = 1, slot 2 = 0.
-- k = 0b111 = 7: bit0→slot2, bit1→slot1, bit2→slot0, so (1,1,1).
#guard (let A := roundRobin 3 (by norm_num);
  (A.deinterleave 0 7, A.deinterleave 1 7, A.deinterleave 2 7)) == (1, 1, 1)
-- k = 0b111000 = 56: bits 3,4,5 → r=1 of slots 2,1,0, so (2,2,2).
#guard (let A := roundRobin 3 (by norm_num);
  (A.deinterleave 0 56, A.deinterleave 1 56, A.deinterleave 2 56)) == (2, 2, 2)

-- `m = 1` deinterleave is the identity.
#guard (let A := roundRobin 1 Nat.one_pos;
  (List.range 6).map (A.deinterleave 0)) == [0, 1, 2, 3, 4, 5]

-- Round-trips both ways.
#guard (let A := roundRobin 2 (by norm_num);
  let k := A.interleave ![5, 3]; (A.deinterleave 0 k, A.deinterleave 1 k)) == (5, 3)
#guard (let A := roundRobin 2 (by norm_num);
  (List.range 12).all (fun k => A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k] == k))
#guard (let A := roundRobin 3 (by norm_num);
  (List.range 20).all (fun k =>
    A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k, A.deinterleave 2 k] == k))
#guard (let A := roundRobin 3 (by norm_num); A.interleave ![2, 2, 2]) == 56

end Azurite
