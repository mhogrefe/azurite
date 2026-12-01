/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Stream

namespace Azurite

open ExhaustiveGenerator

namespace StreamFor

variable {T : Type*} {g : ExhaustiveGenerator T}

end StreamFor

namespace ExhaustiveGenerator

variable {T : Type*}

variable {g : ExhaustiveGenerator T} {N : Option ℕ}
  {h : ∀ n, Under N (rankSpec g n) → ∃ k, n ≤ k ∧ (g.gen k).isSome}

end ExhaustiveGenerator

/-! ### Guards

Each real stream is pinned to the spec rail on the existing doctest prefixes,
plus a longer Calkin–Wilf prefix that the pure `gen` would compute in O(n²)
bignum steps while the stream does O(n). -/

-- The Calkin–Wilf streams reproduce the Malachite doctest prefixes.
#guard ((positiveRationalsStream.firstNStream 7).map (·.val.toString)) ==
  ["1", "1/2", "2", "1/3", "3/2", "2/3", "3"]
#guard ((negativeRationalsStream.firstNStream 7).map (·.val.toString)) ==
  ["-1", "-1/2", "-2", "-1/3", "-3/2", "-2/3", "-3"]
#guard ((nonnegativeRationalsStream.firstNStream 7).map (·.val.toString)) ==
  ["0", "1", "1/2", "2", "1/3", "3/2", "2/3"]
#guard ((nonzeroRationalsStream.firstNStream 7).map (·.val.toString)) ==
  ["1", "-1", "1/2", "-1/2", "2", "-2", "1/3"]
#guard ((rationalsStream.firstNStream 10).map AzRat.toString) ==
  ["0", "1", "-1", "1/2", "-1/2", "2", "-2", "1/3", "-1/3", "3/2"]
-- Stream rail = spec rail on the doctest prefix.
#guard ((rationalsStream.firstNStream 10).map AzRat.toString) ==
  ((ExhaustiveGenerator.firstN AzRat 10).map AzRat.toString)
-- A longer prefix: O(n) via the stream (one `sternBrocotStep` per element),
-- O(n²) via the pure `gen`. Spot value: `rationals 299 = positiveRationals 149
-- = fusc 150 / fusc 151 = 18/25`.
#guard (rationalsStream.firstNStream 300).length == 300
#guard ((rationalsStream.firstNStream 300).getLast?.map AzRat.toString) == some "18/25"

-- The compressed demo generator and its stream: holes deleted, order kept.
#guard (@ExhaustiveGenerator.firstN _ holeyDemoGen 6) == [false, true]
#guard holeyDemoStream.firstNStream 5 == [false, true]
#guard holeyDemoStream.firstNStream 5 == (@ExhaustiveGenerator.firstN _ holeyDemoCompressed 5)

-- Cheap exemplars against their doctest prefixes.
#guard ((naturalsStream.firstNStream 5).map (·.toNat)) == [0, 1, 2, 3, 4]
#guard ((naturalsStream.firstNStream 5).map (·.toNat)) ==
  ((ExhaustiveGenerator.firstN AzNat 5).map (·.toNat))
#guard ((integersStream.firstNStream 10).map (·.toInt)) ==
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5]
#guard ((integersStream.firstNStream 10).map (·.toInt)) ==
  ((ExhaustiveGenerator.firstN AzInt 10).map (·.toInt))
#guard (((azNatRangeStream (AzNat.ofNat 3) (AzNat.ofNat 7)).firstNStream 10).map
  (·.val.toNat)) == [3, 4, 5, 6]
#guard (((azNatRangeStream (AzNat.ofNat 5) (AzNat.ofNat 5)).firstNStream 10).map
  (·.val.toNat)) == []

end Azurite
