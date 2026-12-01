/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.ExhaustiveDepPairsSimGen

namespace Azurite

/-! ### Guards

The Level-2 generator's stream IS the Level-1 simulator's, and hence the
Rust's — checked concretely on the two headline configurations. -/

open ExhaustiveGenerator ExhaustiveGenerator.DepPairsSim

section Guards

/-- Fibers of the `exhaustive_vecs` configuration are contiguous (needed by
the Rust semantics: iterator end = generator end). -/
private theorem vecContig : ∀ (n k : ℕ),
    (gen (T := List.Vector AzNat n) k) = none →
    (gen (T := List.Vector AzNat n) (k + 1)) = none :=
  fun _ => Contiguous.contig

/-- Fibers of the `exhaustive_vecs` configuration are nonempty (excluding
the Rust hang: every length has at least one vec over a nonempty type). -/
private theorem vecNe : ∀ n : ℕ, (gen (T := List.Vector AzNat n) 0) ≠ none
  | 0 => fun h => Option.some_ne_none _ h
  | _ + 1 => fun h => Option.some_ne_none _ h

end Guards

-- Level 2 ≡ Level 1, all-infinite configuration (ruler-scheduled ℕ-pairs):
-- the proven generator's stream is the simulator's, value for value.
#guard ((List.range 20).filterMap
    ((DepPairsSim.simGen lengthsGen (fun _ => lengthsGen)
      (fun n h => absurd h (Option.some_ne_none n))
      (fun _ n h => absurd h (Option.some_ne_none n))
      (fun _ h => Option.some_ne_none 0 h)
      rulerSequence exists_le_and_rulerSequence_eq).gen))
  = DepPairsSim.firstN (fun k => some k) (fun _ j => some j) rulerSequence 0 20

-- Level 2 ≡ Level 1 on the `exhaustive_vecs` configuration — finite
-- length-0 fiber, removals, re-targeting: the proven stream is the RUST
-- stream (third output `[1]`).
#guard ((List.range 20).filterMap
    ((DepPairsSim.simGen lengthsGen
      (fun n => (inferInstance : ExhaustiveGenerator (List.Vector AzNat n)))
      (fun n h => absurd h (Option.some_ne_none n))
      vecContig vecNe rulerSequence exists_le_and_rulerSequence_eq).gen)).map
    (fun p => p.2.toList.map (·.toNat))
  = [[], [0], [1], [0, 0, 0], [2], [0, 0], [3], [0, 0, 0, 0], [4], [0, 1], [5], [0, 0, 1],
     [6], [1, 0], [7], [0, 0, 0, 0, 0], [8], [1, 1], [9], [0, 1, 0]]

-- Occurs-exactly-once, concrete: a long prefix of the Rust-order stream has
-- no duplicates (the theorem's uniqueness half made visible).
#guard ((List.range 60).filterMap
    ((DepPairsSim.simGen lengthsGen
      (fun n => (inferInstance : ExhaustiveGenerator (List.Vector AzNat n)))
      (fun n h => absurd h (Option.some_ne_none n))
      vecContig vecNe rulerSequence exists_le_and_rulerSequence_eq).gen)).map
    (fun p => p.2.toList.map (·.toNat)) |>.Nodup

end Azurite
