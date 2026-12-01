/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.ExhaustiveGenerator.Basic

namespace Azurite

namespace ExhaustiveGenerator

variable {T : Type*} [ExhaustiveGenerator T]

end ExhaustiveGenerator

-- Demonstrate the `AzNat` generator produces `0, 1, 2, …`.
#guard ((ExhaustiveGenerator.firstN AzNat 5).map (·.toNat)) == [0, 1, 2, 3, 4]

end Azurite
