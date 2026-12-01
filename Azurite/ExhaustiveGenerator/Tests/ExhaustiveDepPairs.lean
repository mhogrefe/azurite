/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.ExhaustiveDepPairs

namespace Azurite

open ExhaustiveGenerator

/-! ### Guards

The 50-value table is Malachite's `exhaustive_dependent_pairs` doctest
VERBATIM: `x` over the positive naturals, fiber of `x` the positive multiples
`x, 2x, 3x, …`, ruler-scheduled. The doctest's `MultiplesGeneratorHelper` is
the naturals fiber displayed through `(j+1)·x`, so the Σ-instance over
`{n : AzNat // 0 < n} × AzNat` replays it exactly (all parts infinite — the
no-holes regime where port and Rust agree step for step). -/

-- Malachite's doctest, verbatim.
#guard (firstN ((_ : {n : AzNat // 0 < n}) × AzNat) 50).map
    (fun p => (p.1.val.toNat, (p.2.toNat + 1) * p.1.val.toNat))
  = [(1, 1), (2, 2), (1, 2), (3, 3), (1, 3), (2, 4), (1, 4), (4, 4), (1, 5), (2, 6),
     (1, 6), (3, 6), (1, 7), (2, 8), (1, 8), (5, 5), (1, 9), (2, 10), (1, 10), (3, 9),
     (1, 11), (2, 12), (1, 12), (4, 8), (1, 13), (2, 14), (1, 14), (3, 12), (1, 15),
     (2, 16), (1, 16), (6, 6), (1, 17), (2, 18), (1, 18), (3, 15), (1, 19), (2, 20),
     (1, 20), (4, 12), (1, 21), (2, 22), (1, 22), (3, 18), (1, 23), (2, 24), (1, 24),
     (5, 10), (1, 25), (2, 26)]

section MixedGuard

/-- A genuinely dependent family with a FINITE fiber: `false ↦ Ordering`
(3 values, then holes), `true ↦ AzNat` (infinite). -/
private def mixedB : Bool → Type := fun b => match b with
  | false => Ordering
  | true => AzNat

@[reducible] private def mixedGB : (b : Bool) → ExhaustiveGenerator (mixedB b) := fun b => match b with
  | false => orderingsIncreasingGen
  | true => naturalsGen

private def mixedRender : ((b : Bool) × mixedB b) → Bool × ℕ
  | ⟨false, c⟩ => (false, match (c : Ordering) with | .lt => 0 | .eq => 1 | .gt => 2)
  | ⟨true, n⟩ => (true, (n : AzNat).toNat)

-- Explicit builder, mixed fibers, OUR hole order (not a Rust doctest — the
-- Rust re-targets its scheduler after exhaustion; see the module header):
-- 16 ruler-scheduled counters, the `false` fiber exhausts after 3 values,
-- `s n ≥ 2` are `boolsGen` holes — 7 values survive.
#guard ((List.range 16).filterMap
    ((exhaustiveDepPairGen rulerSequence exists_le_and_rulerSequence_eq
      boolsGen mixedGB).gen)).map mixedRender
  = [(false, 0), (true, 0), (false, 1), (false, 2), (true, 1), (true, 2), (true, 3)]

end MixedGuard

-- The other certified scheduler: `bit_distributor_sequence(normal(1),
-- normal(1))` (OEIS A059905) plugs into the same builder via
-- `exists_le_and_bitDistributorSequence_eq`.
#guard ((List.range 12).filterMap
    ((exhaustiveDepPairGen
      (bitDistributorSequence (weightedRoundRobin ![1, 1] (by norm_num) (by decide)))
      (exists_le_and_bitDistributorSequence_eq _)
      naturalsGen (fun _ => naturalsGen)).gen)).map (fun p => (p.1.toNat, p.2.toNat))
  = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (3, 0), (2, 1), (3, 1), (0, 2), (1, 2),
     (0, 3), (1, 3)]

end Azurite
