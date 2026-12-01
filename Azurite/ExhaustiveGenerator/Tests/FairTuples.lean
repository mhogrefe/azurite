/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.FairTuples

namespace Azurite

open ExhaustiveGenerator

-- Malachite `exhaustive_triples_from_single` (test sequence, 20 terms). This
-- guard is ALSO the priority check: nested pair-of-pair resolution of
-- `A × (B × C)` would give `(1, 0, 0)` at index 2 and `(0, 1, 0)` at index 4
-- (swapped relative to the flat order below), and `(0, 0, 2)`/`(0, 2, 0)`
-- would trade places at indices 8 and 16.
#guard (firstN (AzNat × AzNat × AzNat) 20).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat))
  = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1),
     (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (1, 0, 2), (1, 0, 3), (1, 1, 2), (1, 1, 3),
     (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1)]

-- Explicit priority check: forcing the nested pair-of-pair instance on the
-- SAME type gives a DIFFERENT order — `(1, 0, 0)` at index 2, where the flat
-- instance (above) has `(0, 1, 0)`.
#guard ((instExhaustiveGeneratorProd (A := AzNat) (B := AzNat × AzNat)).gen 2).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat)) = some (1, 0, 0)
#guard (gen (T := AzNat × AzNat × AzNat) 2).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat)) = some (0, 1, 0)

-- Balance spot check: `k = 511 = 0b111111111` (9 set bits) splits as 3 bits
-- per slot, so all three components are `7 ≈ 511^⅓`.
#guard (gen (T := AzNat × AzNat × AzNat) 511).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat)) = some (7, 7, 7)

-- Heterogeneous: `AzNat × AzInt × AzNat`, middle component in `integersGen`
-- order `0, 1, -1, 2, …`.
#guard (firstN (AzNat × AzInt × AzNat) 10).map
    (fun t => (t.1.toNat, t.2.1.toInt, t.2.2.toNat))
  = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1),
     (0, 0, 2), (0, 0, 3)]

-- Round-trip: the index of `(0, 2, 0)` computed via `interleave` is `16`,
-- exactly where the test sequence above finds it.
#guard fairTripleAssignment.interleave ![0, 2, 0] == 16

-- Quadruples: the first 16 terms count in binary with one bit per component
-- (4-way Z-order, first component slowest).
#guard (firstN (AzNat × AzNat × AzNat × AzNat) 16).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.1.toNat, t.2.2.2.toNat))
  = [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1),
     (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1),
     (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1),
     (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)]

-- Quadruple balance spot check: `k = 65535 = 0b1111111111111111` (16 set bits)
-- splits as 4 bits per slot, so all four components are `15 ≈ 65535^¼`.
#guard (gen (T := AzNat × AzNat × AzNat × AzNat) 65535).map
    (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.1.toNat, t.2.2.2.toNat)) = some (15, 15, 15, 15)

end Azurite
