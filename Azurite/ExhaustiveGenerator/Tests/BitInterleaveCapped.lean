/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.BitInterleaveCapped

namespace Azurite

namespace CappedBitAssignment

variable {m : ℕ} (A : CappedBitAssignment m)

end CappedBitAssignment

namespace CappedRoundRobin

variable {m : ℕ}

end CappedRoundRobin

namespace CappedRoundRobin

variable {m : ℕ}

end CappedRoundRobin

/-! ### Guards (pin `update_bit_map`'s drop-out rotation)

Weight-1 `update_bit_map` trace for `cap = ![some 2, none]` (slot 0 capped
at 2): rounds emit active slots in decreasing order, so round 0 emits
`1, 0`, round 1 emits `1, 0` — exhausting slot 0's cap — and every later
round emits `1` alone: positions `1, 3` belong to slot 0, all others to
slot 1. (The task-description table `[1, 0, 1, 0, 0, 0, …]` is realized by
the MIRRORED vector `![none, some 2]`; with `![some 2, none]` it would let
slot 0 own infinitely many positions despite `cap 0 = some 2`, contradicting
`pos_rank`. `update_bit_map`'s `set_max_bits` doctest pins the cap to the
output index, as here.) -/

#guard (let A := cappedRoundRobin ![some 2, none];
  (List.range 8).map A.slotOf)
  = [some 1, some 0, some 1, some 0, some 1, some 1, some 1, some 1]
#guard (let A := cappedRoundRobin ![none, some 2];
  (List.range 8).map A.slotOf)
  = [some 1, some 0, some 1, some 0, some 0, some 0, some 0, some 0]

-- Symmetric caps `![some 3, some 3]`: pure alternation for 6 positions, then
-- unowned; `Owned i ↔ i < 6` and `Valid k ↔ k < 64`.
#guard (let A := cappedRoundRobin ![some 3, some 3];
  (List.range 8).map A.slotOf)
  = [some 1, some 0, some 1, some 0, some 1, some 0, none, none]
#guard (let A := cappedRoundRobin ![some 3, some 3];
  (List.range 10).map (fun i => decide (A.Owned i)))
  = [true, true, true, true, true, true, false, false, false, false]
#guard (let A := cappedRoundRobin ![some 3, some 3];
  (List.range 80).all fun k => decide (A.Valid k) == decide (k < 64))

-- No caps: `slotOf` matches `roundRobin 2`.
#guard (let A := cappedRoundRobin (fun _ : Fin 2 => none);
  let B := roundRobin 2 (by norm_num);
  (List.range 6).map A.slotOf = (List.range 6).map (fun i => some (B.slotOf i)))

-- 3-slot mixed `![some 1, none, some 2]`, hand-computed from
-- `update_bit_map`: round 0 emits `2, 1, 0` (slot 0 exhausted, cap 1);
-- round 1 emits `2, 1` (slot 2 exhausted, cap 2); rounds ≥ 2 emit `1` alone.
--   positions:  0  1  2  3  4  5  6  7
--   slots:      2  1  0  2  1  1  1  1
#guard (let A := cappedRoundRobin ![some 1, none, some 2];
  (List.range 8).map A.slotOf)
  = [some 2, some 1, some 0, some 2, some 1, some 1, some 1, some 1]

-- A cap of 0 means the slot owns nothing at all (`card = 1` components).
#guard (let A := cappedRoundRobin ![some 0, none];
  (List.range 4).map A.slotOf) = [some 1, some 1, some 1, some 1]

-- Round-trips. `![some 2, none]` has an uncapped slot, so every `k` is
-- valid; `f 0 = 3 < 2 ^ 2` respects slot 0's cap.
#guard (let A := cappedRoundRobin ![some 2, none];
  (A.deinterleave 0 (A.interleave ![3, 11]), A.deinterleave 1 (A.interleave ![3, 11]))) == (3, 11)
#guard (let A := cappedRoundRobin ![some 2, none];
  (List.range 40).all fun k => A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k] == k)
#guard (let A := cappedRoundRobin ![some 3, some 3];
  (List.range 64).all fun k => A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k] == k)
#guard (let A := cappedRoundRobin ![some 1, none, some 2];
  (List.range 32).all fun k =>
    A.interleave ![A.deinterleave 0 k, A.deinterleave 1 k, A.deinterleave 2 k] == k)

-- The unconditional capped-output bound, at arbitrary (even invalid) `k`.
#guard (let A := cappedRoundRobin ![some 2, none];
  (List.range 200).all fun k => A.deinterleave 0 k < 4)

end Azurite
