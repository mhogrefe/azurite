/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Unsigneds

namespace Azurite

-- The unsigned generators start `0, 1, 2, …`.
#guard ((ExhaustiveGenerator.firstN UInt8 10).map (·.toNat)) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard ((ExhaustiveGenerator.firstN UInt16 10).map (·.toNat)) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard ((ExhaustiveGenerator.firstN UInt32 10).map (·.toNat)) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard ((ExhaustiveGenerator.firstN UInt64 10).map (·.toNat)) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

-- Finiteness: `UInt8` stops at its cardinality `256`, not at the requested `300`.
#guard (ExhaustiveGenerator.firstN UInt8 300).length == 256

-- Positive unsigneds start `1, 2, …`; and stop at cardinality `2^w - 1`.
#guard ((ExhaustiveGenerator.firstN {x : UInt8 // 0 < x} 10).map (·.val.toNat)) ==
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
#guard (ExhaustiveGenerator.firstN {x : UInt8 // 0 < x} 300).length == 255

end Azurite
