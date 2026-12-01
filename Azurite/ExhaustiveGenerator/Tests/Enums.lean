/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Enums

namespace Azurite

open ExhaustiveGenerator

/-! ### Guards -/

#guard firstN Bool 10 = [false, true]
#guard firstN Ordering 10 = [.lt, .eq, .gt]
#guard (@firstN Ordering orderingsGen 10) = [.eq, .lt, .gt]
#guard firstN RoundingMode 10 = [.Down, .Up, .Floor, .Ceiling, .Nearest]
-- Finiteness: each stops at its cardinality, not at the requested `10`.
#guard (firstN Bool 10).length == 2
#guard (firstN RoundingMode 10).length == 5

end Azurite
