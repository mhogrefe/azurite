/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Ranges

namespace Azurite

open ExhaustiveGenerator

/-! ### Guards -/

-- Concrete ranges (Malachite doctests).
#guard (@firstN _ (int8RangeGen (-2) 3) 10).map (·.val.toInt) = [-2, -1, 0, 1, 2]
#guard (@firstN _ (int8RangeInclusiveGen (-2) 3) 10).map (·.val.toInt) = [-2, -1, 0, 1, 2, 3]
#guard (@firstN _ (uint8RangeGen 3 7) 10).map (·.val.toNat) = [3, 4, 5, 6]
#guard (@firstN _ (uint8RangeInclusiveGen 3 7) 10).map (·.val.toNat) = [3, 4, 5, 6, 7]
-- Empty ranges: `a = b`, reversed `a > b`.
#guard (@firstN _ (int8RangeGen 5 5) 10).map (·.val.toInt) = []
#guard (@firstN _ (int8RangeGen 5 2) 10).map (·.val.toInt) = []

-- Magnitude-ordered ranges (Malachite doctests): key `(|x|, positive-first)`.
#guard (@firstN _ (int8SignedRangeGen (-5) 5) 20).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, -3, 4, -4, -5]
#guard (@firstN _ (int8SignedRangeInclusiveGen (-5) 5) 20).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5]
-- All-positive range stays ascending (all in the `NonNegative` case).
#guard (@firstN _ (int8SignedRangeGen 2 6) 20).map (·.val.toInt) = [2, 3, 4, 5]
-- All-negative range `[-6, -2)` = {-6,-5,-4,-3}: closest-to-0 first.
#guard (@firstN _ (int8SignedRangeGen (-6) (-2)) 20).map (·.val.toInt) = [-3, -4, -5, -6]
-- Empty range.
#guard (@firstN _ (int8SignedRangeGen 3 3) 20).map (·.val.toInt) = []
-- Wide `Int64` magnitude range: the closed form yields the leading interleave
-- instantly — the old materialize-and-sort would have built a 10^12-element list.
#guard (@firstN _ (int64SignedRangeGen (-(10 ^ 12)) (10 ^ 12)) 7).map (·.val.toInt) =
  [0, 1, -1, 2, -2, 3, -3]
-- A deep index is O(1): position 2·10^9 in the interleave is `-(10^9)`.
#guard (@gen _ (int64SignedRangeGen (-(10 ^ 12)) (10 ^ 12)) (2 * 10 ^ 9)).map (·.val.toInt) =
  some (-(10 ^ 9))

end Azurite
