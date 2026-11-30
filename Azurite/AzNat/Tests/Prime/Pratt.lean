/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.Pratt

/-! Tests of `Azurite.AzNat.Prime.Pratt`. -/

section Tests

open Azurite Azurite.AzNat

-- 1009: single link, all factors by trial division
#guard checkPrattChain []
  [(ofNat 1009, ofNat 11, [(ofNat 2, 4), (ofNat 3, 2), (ofNat 7, 1)])]

-- a genuine chain: 1013 first (1012 = 2^2·11·23), then 2027 citing it
#guard checkPrattChain []
  [(ofNat 1013, ofNat 3, [(ofNat 2, 2), (ofNat 11, 1), (ofNat 23, 1)]),
   (ofNat 2027, ofNat 2, [(ofNat 2, 1), (ofNat 1013, 1)])]

-- wrong witness order: 3 has order dividing 1008/… — rejected
#guard !(checkPrattChain []
  [(ofNat 1009, ofNat 3, [(ofNat 2, 4), (ofNat 3, 2), (ofNat 7, 1)])])

-- incomplete factorization of p − 1: rejected
#guard !(checkPrattChain []
  [(ofNat 1009, ofNat 11, [(ofNat 2, 4), (ofNat 3, 2)])])

-- generated Proth-shaped proven primes (deterministic for a fixed seed)
#guard (findPrattPrime 16 0 64 3).isSome
#guard (findPrattPrime 61 0 64 3).isSome

end Tests
