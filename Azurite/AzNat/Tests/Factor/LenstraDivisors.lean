/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.LenstraDivisors

/-! Tests of `Azurite.AzNat.Factor.LenstraDivisors`. -/

namespace Azurite

namespace AzNat

section Tests

-- the divisors of `91` congruent to `2 (mod 5)`: exactly `7`
#guard ofNat 7 ∈ lenstraDivisors (ofNat 91) (ofNat 2) (ofNat 5) (ofNat 3)
#guard ofNat 13 ∉ lenstraDivisors (ofNat 91) (ofNat 2) (ofNat 5) (ofNat 3)

-- the `(50, 1, 4)` instance where the book's printed window loses `5`
#guard ofNat 1 ∈ lenstraDivisors (ofNat 50) (ofNat 1) (ofNat 4) (ofNat 1)
#guard ofNat 5 ∈ lenstraDivisors (ofNat 50) (ofNat 1) (ofNat 4) (ofNat 1)
#guard ofNat 25 ∈ lenstraDivisors (ofNat 50) (ofNat 1) (ofNat 4) (ofNat 1)
#guard ofNat 10 ∉ lenstraDivisors (ofNat 50) (ofNat 1) (ofNat 4) (ofNat 1)

-- `1001 = 7·11·13`, divisors `≡ 1 (mod 10)`
#guard ofNat 11 ∈ lenstraDivisors (ofNat 1001) (ofNat 1) (ofNat 10) (ofNat 1)
#guard ofNat 91 ∈ lenstraDivisors (ofNat 1001) (ofNat 1) (ofNat 10) (ofNat 1)
#guard ofNat 7 ∉ lenstraDivisors (ofNat 1001) (ofNat 1) (ofNat 10) (ofNat 1)

end Tests

end AzNat

end Azurite
