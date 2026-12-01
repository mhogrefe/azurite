/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.BitInterleaveTiny

namespace Azurite

variable {m : ℕ}

/-! ### Guards (pin Malachite's tiny semantics)

The ruler positions and the two rank maps. -/

#guard ((List.range 20).filter (fun i => isRulerPos i)) == [0, 1, 3, 7, 15]
#guard (List.range 8).map rulerBlockIdx == [1, 2, 2, 2, 3, 3, 3, 3]
#guard (List.range 8).map nonRulerPos == [2, 4, 5, 6, 8, 9, 10, 11]

/-! The exact `[normal(2), tiny()]` `bit_map_as_slice` doctest (first 32 of the
64 entries): slot 1 (the tiny) at the ruler positions `0, 1, 3, 7, 15, 31`.
The tiny slot's weight entry is `0`, mirroring Malachite's internal
representation — it is never read. -/

#guard (List.range 32).map (fun i =>
    ((tinyAssignment ![false, true] ![2, 0] (by decide) (by decide)
      (by decide)).slotOf i).val)
  == [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

#guard (List.range 16).map (fun i => (twoTinyDemoAssignment.slotOf i).val)
  == [2, 0, 1, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2]

/-! Tiny + WEIGHTED normals (`m = 3`, tiny `{2}`, normals `{0, 1}` with
weights `(1, 2)`): the non-ruler positions carry the weighted rotation
`[1, 1, 0]` per period — hand-transcribed from `update_bit_map`. -/

#guard (List.range 17).map (fun i =>
    ((tinyAssignment ![false, false, true] ![1, 2, 0] (by decide) (by decide)
      (by decide)).slotOf i).val)
  == [2, 2, 1, 2, 1, 0, 1, 2, 1, 0, 1, 1, 0, 1, 1, 2, 0]

/-! The tiny component's LOGARITHMIC growth (the `bit_distributor_sequence
(tiny(), normal(1))` stream, which Rust documents as `O(log n)`): the first 34
values of the tiny slot's deinterleave, hand-derived from the bit map — the
tiny slot reads counter bits `0, 1, 3, 7, 15, …`, so the value stays `≤ 7`
through `k = 127` and first reaches `8` at `k = 128 = 2 ^ 7 + 1 - 1`'s bit 7. -/

#guard (List.range 34).map (fairPairAssignmentTinyFirst.deinterleave 0)
  == [0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7,
      0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 0, 1]
#guard ((List.range 128).map (fairPairAssignmentTinyFirst.deinterleave 0)).all (· ≤ 7)
#guard fairPairAssignmentTinyFirst.deinterleave 0 128 == 8

open ExhaustiveGenerator

#guard ((List.range 30).filterMap
    (fairPairGenTinyFirst naturalsGen naturalsGen
      gen_ne_none_of_infinite gen_ne_none_of_infinite).gen).map
    (fun p => (p.1.toNat, p.2.toNat))
  == [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1),
      (4, 0), (5, 0), (6, 0), (7, 0), (4, 1), (5, 1), (6, 1), (7, 1),
      (0, 2), (1, 2), (2, 2), (3, 2), (0, 3), (1, 3), (2, 3), (3, 3),
      (4, 2), (5, 2), (6, 2), (7, 2), (4, 3), (5, 3)]

-- Deep spot check: `k = 100 = 0b1100100` has no ruler bits set (`x = 0`) and
-- non-ruler bits at positions 2, 5, 6 = non-ruler ranks 0, 2, 3 (`y = 13`).
#guard ((fairPairGenTinyFirst naturalsGen naturalsGen
    gen_ne_none_of_infinite gen_ne_none_of_infinite).gen 100).map
    (fun p => (p.1.toNat, p.2.toNat)) = some (0, 13)

/-! Round-trips both ways under tiny assignments. -/

#guard (let A := fairPairAssignmentTinyFirst;
  (List.range 40).all fun k => A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k] == k)
#guard (let A := twoTinyDemoAssignment;
  (List.range 40).all fun k =>
    A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k, A.deinterleave 2 k] == k)
#guard (let A := fairPairAssignmentTinyFirst;
  let k := A.interleave ![5, 11];
  (A.deinterleave 0 k, A.deinterleave 1 k)) == (5, 11)
-- The index of `(2, 1)` computed via `interleave`: tiny value 2 = bit at ruler
-- rank 1 = counter bit 1; normal value 1 = counter bit 2; so `k = 2 + 4 = 6` —
-- exactly where the pair prefix above shows `(2, 1)`.
#guard fairPairAssignmentTinyFirst.interleave ![2, 1] == 6

end Azurite
