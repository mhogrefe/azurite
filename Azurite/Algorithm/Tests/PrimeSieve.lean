/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Algorithm.PrimeSieve

/-! Tests of `Azurite.Algorithm.PrimeSieve`. -/

section Tests

open Azurite Azurite.AzNat

-- the bitset at `n = 10`: bits 2, 3, 5, 7 ⟹ 4 + 8 + 32 + 128 = 172
#guard (primeSieve 10).toNat == 172
#guard primesUpTo 30 == #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

-- the cache IS the sieve's first hundred primes
#guard smallPrimes == primesUpTo 541
#guard smallPrimes.size == 100

-- π(10^4) = 1229, π(10^5) = 9592 (classic checkpoints)
#guard (primesUpTo 10000).size == 1229
#guard (primesUpTo 100000).size == 9592

-- degenerate ranges
#guard primesUpTo 0 == #[]
#guard primesUpTo 1 == #[]
#guard primesUpTo 2 == #[2]

end Tests
