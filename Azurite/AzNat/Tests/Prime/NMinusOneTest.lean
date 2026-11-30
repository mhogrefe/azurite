/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.NMinusOneTest

/-! Tests of `Azurite.AzNat.Prime.NMinusOneTest`. -/

section Tests

open Azurite Azurite.AzNat

private def nm1 (n : ℕ) (factors : List (ℕ × ℕ)) : Option Bool :=
  nMinusOneTest (ofNat n) (factors.map (fun qe => (ofNat qe.1, qe.2))) 64 0

-- stage 2 (`F ≥ √n`): 10⁹ + 7 with `F = 500000003` (10⁹ + 6 = 2·500000003)
#guard nm1 1000000007 [(500000003, 1)] == some true

-- stage 3 (BLS band): 271 with `F = 10` (270 = 2·3³·5; disc 7² − 4·2 = 41)
#guard nm1 271 [(2, 1), (5, 1)] == some true

-- stage 4 (KP band): 223 with `F = 6` (222 = 2·3·37)
#guard nm1 223 [(2, 1), (3, 1)] == some true

-- composites are rejected (Fermat, for a generic witness)
#guard nm1 341 [(2, 2), (5, 1)] == some false      -- 341 = 11·31, F = 20

-- invalid input: `F` does not divide `n − 1`
#guard nm1 271 [(7, 1)] == none

-- invalid input: `F` below `n^(3/10)`
#guard nm1 1000000007 [(2, 1)] == none

-- invalid input: `n < 214`
#guard nm1 191 [(2, 1), (5, 1)] == none

end Tests
