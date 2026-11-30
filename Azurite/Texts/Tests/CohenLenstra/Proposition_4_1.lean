/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CohenLenstra.Proposition_4_1

/-! Tests of `Azurite.Texts.CohenLenstra.Proposition_4_1`. -/

open Finset

section Tests

-- Table 1 spot checks (exact values; the paper prints approximations
-- from `e(60)` onward)
#guard Azurite.CL.e 2 = 24
#guard Azurite.CL.e 12 = 65520
#guard Azurite.CL.e 60 = 6814407600

-- Table 2: the complete prime factorization of `e(5040)`
-- (`5040 = 2^4·3^2·5·7`; the 27 primes `q` with `q − 1 ∣ 5040`)
#guard Azurite.CL.e 5040
  = 2^6 * 3^3 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 29 * 31 * 37 * 41 * 43
    * 61 * 71 * 73 * 113 * 127 * 181 * 211 * 241 * 281 * 337 * 421
    * 631 * 1009 * 2521

end Tests
