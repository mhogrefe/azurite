/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.VecsLengthRange

namespace Azurite

open ExhaustiveGenerator

-- Malachite's `shortlex_vecs_length_range(2, 4, exhaustive_bools())`
-- doctest, verbatim — 12 values (`2^2 + 2^3`), then exhausted.
#guard (@firstN _ (shortlexVecsLengthRange 2 4 boolsGen FiniteGenerator.card_pos
      FiniteGenerator.gen_none FiniteGenerator.gen_some) 20).map (·.val)
  = [[false, false], [false, true], [true, false], [true, true],
     [false, false, false], [false, false, true], [false, true, false], [false, true, true],
     [true, false, false], [true, false, true], [true, true, false], [true, true, true]]
#guard (@firstN _ (shortlexVecsLengthRange 2 4 boolsGen FiniteGenerator.card_pos
      FiniteGenerator.gen_none FiniteGenerator.gen_some) 20).length == 12

-- The empty range (`a ≥ b`) produces nothing (Malachite's `a > b` clamp).
#guard (@firstN _ (shortlexVecsLengthRange 3 3 boolsGen FiniteGenerator.card_pos
      FiniteGenerator.gen_none FiniteGenerator.gen_some) 5).length == 0

-- Our fair order over `AzNat` elements, lengths in `[2, 4)`: absolute
-- slots — scheduler values `≥ 2` are holes past the exhausted range.
#guard ((List.range 40).filterMap
    ((exhaustiveVecsLengthRange 2 4 (fun n =>
      (inferInstance : ExhaustiveGenerator (List.Vector AzNat n)))).gen)).map
    (fun l => l.val.map (·.toNat))
  = [[0, 0], [0, 0, 0], [0, 1], [1, 0], [0, 0, 1], [1, 1], [0, 2], [0, 1, 0],
     [0, 3], [1, 2], [0, 1, 1], [1, 3], [2, 0], [1, 0, 0], [2, 1], [3, 0],
     [1, 0, 1], [3, 1], [2, 2], [1, 1, 0], [2, 3], [3, 2], [1, 1, 1], [3, 3],
     [0, 4], [0, 0, 2], [0, 5], [1, 4], [0, 0, 3], [1, 5]]

-- Malachite's `exhaustive_vecs_length_range(2, 4, exhaustive_unsigneds())`
-- doctest, VERBATIM through the Rust-exact simulator: the length iterator
-- `[2, 4)` exhausts after two pulls, and the scheduler wraps (`i %= 2`).
#guard (DepPairsSim.firstN (fun i => if i < 2 then some (2 + i) else none)
      (fun n j => (gen (T := List.Vector AzNat n) j).map (fun v => v.toList.map (·.toNat)))
      rulerSequence 0 20).map (·.2)
  = [[0, 0], [0, 0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 1], [0, 2], [0, 1, 0],
     [0, 3], [0, 1, 1], [1, 2], [1, 3], [2, 0], [1, 0, 0], [2, 1], [3, 0],
     [3, 1], [1, 0, 1], [2, 2], [2, 3]]

-- THE REQUESTED SHAPE: bounded-degree polynomials over `AzZMod 3` — all
-- coefficient lists of length `< 3` (degree `< 2`), enumerated fairly
-- through the finite rail; exactly `1 + 3 + 9 = 13` values, then exhausted.
#guard ((List.range 200).filterMap
    ((exhaustiveVecsLengthRange 0 3 (fun n =>
      (inferInstance : ExhaustiveGenerator (List.Vector (AzZMod (AzNat.ofNat 3)) n)))).gen)).map
    (fun l => l.val.map (·.val.toNat))
  = [[], [0], [0, 0], [1], [2], [0, 1], [1, 0], [1, 1], [0, 2], [1, 2],
     [2, 0], [2, 1], [2, 2]]
#guard ((List.range 200).filterMap
    ((exhaustiveVecsLengthRange 0 3 (fun n =>
      (inferInstance : ExhaustiveGenerator (List.Vector (AzZMod (AzNat.ofNat 3)) n)))).gen)).length
  == 13

end Azurite
