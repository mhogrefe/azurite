/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.AzRanges

namespace Azurite

open ExhaustiveGenerator

/-! ### Guards -/

#guard (@firstN _ (azNatRangeGen (AzNat.ofNat 3) (AzNat.ofNat 7)) 10).map (·.val.toNat) = [3, 4, 5, 6]
#guard (@firstN _ (azNatRangeInclusiveGen (AzNat.ofNat 3) (AzNat.ofNat 7)) 10).map (·.val.toNat) = [3, 4, 5, 6, 7]
-- descending ranges (Malachite's `.rev()`)
#guard (@firstN _ (azNatRangeRevGen (AzNat.ofNat 3) (AzNat.ofNat 7)) 10).map (·.val.toNat) = [6, 5, 4, 3]
#guard (@firstN _ (azNatRangeInclusiveRevGen (AzNat.ofNat 3) (AzNat.ofNat 7)) 10).map (·.val.toNat) = [7, 6, 5, 4, 3]
#guard (@firstN _ (azNatRangeRevGen (AzNat.ofNat 7) (AzNat.ofNat 7)) 10).map (·.val.toNat) = []
#guard (@firstN _ (azNatRangeRevGen (AzNat.ofNat 8) (AzNat.ofNat 7)) 10).map (·.val.toNat) = []
#guard (@firstN _ (azNatRangeInclusiveRevGen (AzNat.ofNat 7) (AzNat.ofNat 7)) 10).map (·.val.toNat) = [7]
#guard (@firstN _ (azNatRangeInclusiveRevGen (AzNat.ofNat 8) (AzNat.ofNat 7)) 10).map (·.val.toNat) = []
#guard (@firstN _ (azNatRangeRevGen (AzNat.ofNat 0) (AzNat.ofNat 100)) 100).map (·.val.toNat) =
  ((@firstN _ (azNatRangeGen (AzNat.ofNat 0) (AzNat.ofNat 100)) 100).map (·.val.toNat)).reverse
#guard (@firstN _ (azIntIncreasingRangeGen (AzInt.ofInt (-2)) (AzInt.ofInt 3)) 10).map (·.val.toInt) = [-2, -1, 0, 1, 2]
#guard (@firstN _ (azNatRangeToInfinityGen (AzNat.ofNat 5)) 10).map (·.val.toNat) = [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
#guard (@firstN _ (azIntIncreasingRangeToInfinityGen (AzInt.ofInt (-3))) 10).map (·.val.toInt) = [-3, -2, -1, 0, 1, 2, 3, 4, 5, 6]
#guard (@firstN _ (azIntDecreasingRangeToNegativeInfinityGen (AzInt.ofInt 3)) 10).map (·.val.toInt) = [3, 2, 1, 0, -1, -2, -3, -4, -5, -6]
-- Magnitude-ordered `AzInt` ranges (Malachite doctests).
#guard (@firstN _ (azIntRangeGen (AzInt.ofInt (-5)) (AzInt.ofInt 5)) 20).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, -3, 4, -4, -5]
#guard (@firstN _ (azIntRangeInclusiveGen (AzInt.ofInt (-5)) (AzInt.ofInt 5)) 20).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5]
#guard (@firstN _ (azIntRangeGen (AzInt.ofInt 3) (AzInt.ofInt 3)) 20).map (·.val.toInt) = []
-- Wide `AzInt` magnitude range: the closed form yields the leading interleave
-- instantly (the old materialize-and-sort would build a 2·10^12-element list).
#guard (@firstN _ (azIntRangeGen (AzInt.ofInt (-(10 ^ 12))) (AzInt.ofInt (10 ^ 12))) 7).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, -3]
-- A deep index is O(1): position 2·10^9 in the interleave is `-(10^9)`.
#guard (@gen _ (azIntRangeGen (AzInt.ofInt (-(10 ^ 12))) (AzInt.ofInt (10 ^ 12))) (2 * 10 ^ 9)).map (·.val.toInt) =
  some (-(10 ^ 9))
-- Magnitude-ordered infinite rays (Malachite doctests).
#guard (@firstN _ (azIntRangeToInfinityGen (AzInt.ofInt (-2))) 10).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, 4, 5, 6, 7]
#guard (@firstN _ (azIntRangeToInfinityGen (AzInt.ofInt 3)) 10).map (·.val.toInt) =
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
#guard (@firstN _ (azIntRangeToNegativeInfinityGen (AzInt.ofInt 2)) 10).map (·.val.toInt) =
  [0, 1, -1, 2, -2, -3, -4, -5, -6, -7]
-- Empty range.
#guard (@firstN _ (azNatRangeGen (AzNat.ofNat 5) (AzNat.ofNat 5)) 10).map (·.val.toNat) = []

end Azurite
