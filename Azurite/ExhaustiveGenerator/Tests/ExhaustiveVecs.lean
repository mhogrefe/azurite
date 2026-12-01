/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.ExhaustiveVecs

namespace Azurite

open ExhaustiveGenerator

/-! ### Guards

The interleaving is OURS (absolute slots with holes; the Rust re-targets its
scheduler after the length-`0` fiber exhausts — see the module header), so
the stream table pins our order. The per-length SUBSEQUENCES are where the
two agree step for step, and those guards are Malachite's `exhaustive_vecs`
doctest values verbatim. -/

-- Our stream over `AzNat`: 40 counters, 21 values (odd counters plus
-- counter `0`; every even counter past `0` revisits the exhausted
-- length-`0` fiber).
#guard ((List.range 40).filterMap (gen (T := List AzNat))).map (·.map (·.toNat))
  = [[], [0], [0, 0], [1], [0, 0, 0], [2], [0, 1], [3], [0, 0, 0, 0], [4], [1, 0], [5],
     [0, 0, 1], [6], [1, 1], [7], [0, 0, 0, 0, 0], [8], [0, 2], [9], [0, 1, 0]]

-- THE FINITE-FIBER HOLES (the length-`0` generator is finite): the single
-- empty vec arrives at counter `0`; every later visit to slot `0` is dead.
#guard (gen (T := List AzNat) 0) == some []
#guard (gen (T := List AzNat) 2).isNone
#guard (gen (T := List AzNat) 4).isNone
#guard (gen (T := List AzNat) 6).isNone
#guard ((List.range 40).filter fun n => (gen (T := List AzNat) n).isNone).length == 19

-- Per-length subsequences: the Rust doctest's fiber orders, verbatim
-- (its length-1 values in order, its length-2 values, its length-3 values).
#guard ((((List.range 120).filterMap (gen (T := List AzNat))).filter
      fun l => l.length == 1).map (·.map (·.toNat))).take 10
  = [[0], [1], [2], [3], [4], [5], [6], [7], [8], [9]]
#guard ((((List.range 120).filterMap (gen (T := List AzNat))).filter
      fun l => l.length == 2).map (·.map (·.toNat))).take 4
  = [[0, 0], [0, 1], [1, 0], [1, 1]]
#guard ((((List.range 120).filterMap (gen (T := List AzNat))).filter
      fun l => l.length == 3).map (·.map (·.toNat))).take 3
  = [[0, 0, 0], [0, 0, 1], [0, 1, 0]]

-- Occurs-once, concrete: a long prefix has no duplicates.
#guard ((List.range 200).filterMap (gen (T := List AzNat))).Nodup

-- The finite-`T` rail (`Ordering`, every fiber finite — capped instances):
-- all lengths keep arriving through the hole-dense stream.
#guard ((List.range 48).filterMap (gen (T := List Ordering)))
  = [[], [.lt], [.lt, .lt], [.eq], [.lt, .lt, .lt], [.gt], [.lt, .eq],
     [.lt, .lt, .lt, .lt], [.eq, .lt], [.lt, .lt, .eq], [.eq, .eq],
     [.lt, .lt, .lt, .lt, .lt], [.lt, .gt], [.lt, .eq, .lt], [.eq, .gt],
     [.lt, .lt, .lt, .eq]]

end Azurite
