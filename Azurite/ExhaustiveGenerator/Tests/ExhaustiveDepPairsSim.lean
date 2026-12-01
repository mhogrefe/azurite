/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.ExhaustiveDepPairsSim

namespace Azurite

namespace ExhaustiveGenerator

namespace DepPairsSim

variable {X : Type*} {B : X → Type*}

end DepPairsSim

end ExhaustiveGenerator

open ExhaustiveGenerator

-- Malachite's `exhaustive_vecs(exhaustive_unsigneds::<u32>())` doctest,
-- verbatim: lengths `0, 1, 2, …` as `xs`, the fair fixed-length vecs as
-- fibers, ruler-scheduled. Note the third output `[1]`: the length-`0`
-- fiber dies at step `2` and the scheduler re-targets slot `0` at the
-- length-`1` fiber — the exact behavior the clean port renders as a hole.
#guard (DepPairsSim.firstN (fun k => some k)
      (fun n j => (gen (T := List.Vector AzNat n) j).map (fun v => v.toList.map (·.toNat)))
      rulerSequence 0 20).map (·.2)
  = [[], [0], [1], [0, 0, 0], [2], [0, 0], [3], [0, 0, 0, 0], [4], [0, 1], [5], [0, 0, 1],
     [6], [1, 0], [7], [0, 0, 0, 0, 0], [8], [1, 1], [9], [0, 1, 0]]

-- Malachite's duplicated-`xs` doctest, verbatim — structurally out of reach
-- of the clean port (`xs = [1, 2, 3, 2, 3, 2, 2]` repeats values; `2` maps
-- to an EMPTY fiber): note the repeated `(3, 300)` (two separate fibers for
-- the duplicated `3`) and the exact 9-value termination, which exercises
-- the whole machine — mid-call cascaded removals, `xs`-end discovery, and
-- `i %= len` wraparound.
#guard (DepPairsSim.firstN (fun k => [1, 2, 3, 2, 3, 2, 2][k]?)
      (fun x j => (match x with
        | 1 => [100, 101, 102]
        | 3 => [300, 301, 302]
        | _ => ([] : List ℕ))[j]?)
      rulerSequence 8 20).map (fun p => (p.1, p.2))
  = [(1, 100), (3, 300), (1, 101), (3, 300), (1, 102), (3, 301), (3, 302), (3, 301),
     (3, 302)]

-- The no-exhaustion regime (the 50-pair multiples doctest): simulator and
-- CLEAN generator agree step for step — no removal ever fires, so the
-- absolute-slot and live-list views coincide.
#guard (DepPairsSim.firstN (fun k => some (k + 1)) (fun x j => some ((j + 1) * x))
      rulerSequence 0 50).map (fun p => (p.1, p.2))
  = (firstN ((_ : {n : AzNat // 0 < n}) × AzNat) 50).map
      (fun p => (p.1.val.toNat, (p.2.toNat + 1) * p.1.val.toNat))

-- Cross-check against the clean `exhaustive_vecs`: the streams interleave
-- differently but enumerate the same lists — every simulator value appears
-- in a clean-generator prefix, and the simulator emits no duplicates.
#guard (let sim := (DepPairsSim.firstN (fun k => some k)
      (fun n j => (gen (T := List.Vector AzNat n) j).map List.Vector.toList)
      rulerSequence 0 30).map (·.2)
  sim.Nodup && (let clean := (List.range 200).filterMap (gen (T := List AzNat))
    sim.all (· ∈ clean)))

end Azurite
