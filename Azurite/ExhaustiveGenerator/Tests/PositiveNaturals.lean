/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.PositiveNaturals

namespace Azurite

-- Demonstrate the positive-naturals generator produces `1, 2, 3, …, 10`
-- (Malachite's `exhaustive_positive_naturals` doctest).
#guard (positiveNaturals 0).toNat == 1
#guard (positiveNaturals 1).toNat == 2
#guard (positiveNaturals 9).toNat == 10
#guard ((ExhaustiveGenerator.firstN {n : AzNat // 0 < n} 10).map (·.val.toNat)) ==
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

end Azurite
