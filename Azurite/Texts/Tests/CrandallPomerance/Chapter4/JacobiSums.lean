/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CrandallPomerance.Chapter4.JacobiSums

/-! Tests of `Azurite.Texts.CrandallPomerance.Chapter4.JacobiSums`. -/

open MulChar Finset

section Tests

open Azurite.CP

-- `b(p) = 1` for non-Wieferich primes (all known primes except
-- `1093` and `3511`)
#guard bValue 3 = 1
#guard bValue 5 = 1
#guard bValue 7 = 1
#guard bValue 13 = 1
#guard bValue 101 = 1

end Tests
