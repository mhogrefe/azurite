/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Signeds

namespace Azurite

section
open ExhaustiveGenerator

end

-- First-10 of one of each shape (Malachite doctests) + finiteness.
#guard ((ExhaustiveGenerator.firstN {x : Int8 // 0 ≤ x} 10).map (·.val.toInt)) ==
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard ((ExhaustiveGenerator.firstN {x : Int8 // x < 0} 10).map (·.val.toInt)) ==
  [-1, -2, -3, -4, -5, -6, -7, -8, -9, -10]
#guard ((ExhaustiveGenerator.firstN {x : Int8 // 0 < x} 10).map (·.val.toInt)) ==
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
-- Finiteness: nonnegative `Int8` stops at its cardinality `128`, not at `300`.
#guard (ExhaustiveGenerator.firstN {x : Int8 // 0 ≤ x} 300).length == 128

-- Zig-zag signeds (Malachite doctests) + the MIN-tail / finiteness edge.
#guard ((ExhaustiveGenerator.firstN Int8 10).map (·.toInt)) ==
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5]
#guard ((ExhaustiveGenerator.firstN {x : Int8 // x ≠ 0} 10).map (·.val.toInt)) ==
  [1, -1, 2, -2, 3, -3, 4, -4, 5, -5]
-- Full `Int8` enumeration ends at `MIN = -128` (the lone last index) and has `256` elements.
#guard ((ExhaustiveGenerator.firstN Int8 256).getLast?.map (·.toInt)) == some (-128)
#guard (ExhaustiveGenerator.firstN Int8 300).length == 256
-- Nonzero `Int8` stops at cardinality `255`, also ending at `MIN = -128`.
#guard (ExhaustiveGenerator.firstN {x : Int8 // x ≠ 0} 300).length == 255
#guard ((ExhaustiveGenerator.firstN {x : Int8 // x ≠ 0} 255).getLast?.map (·.val.toInt)) ==
  some (-128)

end Azurite
