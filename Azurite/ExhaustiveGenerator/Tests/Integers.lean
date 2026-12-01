/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Integers

namespace Azurite

-- Demonstrate the three generators produce Malachite's doctest sequences.
#guard (positiveIntegers 0).toInt == 1
#guard (positiveIntegers 9).toInt == 10
#guard (nonnegativeIntegers 0).toInt == 0
#guard (nonnegativeIntegers 9).toInt == 9
#guard (negativeIntegers 0).toInt == -1
#guard (negativeIntegers 9).toInt == -10
#guard ((ExhaustiveGenerator.firstN {z : AzInt // 0 < z} 10).map (·.val.toInt)) ==
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
#guard ((ExhaustiveGenerator.firstN {z : AzInt // 0 ≤ z} 10).map (·.val.toInt)) ==
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard ((ExhaustiveGenerator.firstN {z : AzInt // z < 0} 10).map (·.val.toInt)) ==
  [-1, -2, -3, -4, -5, -6, -7, -8, -9, -10]

-- The two zig-zag generators, previewed via `firstN` (Malachite doctests).
#guard ((ExhaustiveGenerator.firstN AzInt 10).map (·.toInt)) ==
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5]
#guard ((ExhaustiveGenerator.firstN {z : AzInt // z ≠ 0} 10).map (·.val.toInt)) ==
  [1, -1, 2, -2, 3, -3, 4, -4, 5, -5]

end Azurite
