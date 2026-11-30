/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Algorithm.FastPow

/-! Tests of `Azurite.Algorithm.FastPow`. -/

namespace Azurite

section Tests

#guard fastPow (2 : ℕ) 0 = 1
#guard fastPow (2 : ℕ) 1 = 2
#guard fastPow (2 : ℕ) 10 = 1024
#guard fastPow (3 : ℕ) 5 = 243
#guard fastPow (7 : ℕ) 0 = 1
#guard fastPow (1 : ℕ) 100 = 1
#guard fastPow (5 : ℕ) 3 = 125

end Tests

end Azurite
