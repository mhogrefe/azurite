/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.Squarefree
import Azurite.AzNat.Factor.Moebius
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def S (s : String) : Bool := isSquarefree (AzNat.parse s).get!

/-! `#guard` tests for `isSquarefree` and `isSquarefreeOfFactor`. -/

-- squarefree n for 0 ≤ n ≤ 30 (0 is not squarefree, 1 is)
#guard (List.range 31).filter (fun i => isSquarefree (ofNat i)) =
  [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30]

-- 2^61 − 1 (prime), 2^64 + 1 = 274177 · 67280421310721, (2^64 + 1)^2
#guard S "2305843009213693951" = true
#guard S "18446744073709551617" = true
#guard S "340282366920938463500268095579187314689" = false
-- 1000000007 · 1000000009, times 3, times 45
#guard isSquarefree (ofNat (1000000007 * 1000000009)) = true
#guard isSquarefree (ofNat (3 * 1000000007 * 1000000009)) = true
#guard isSquarefree (ofNat (45 * 1000000007 * 1000000009)) = false

-- agreement with the Möbius function
#guard (List.range 300).all fun k => isSquarefree (ofNat k) == (moebius (ofNat k) != 0)

-- `isSquarefreeOfFactor` on hand-written factorizations
#guard isSquarefreeOfFactor [] = true
#guard isSquarefreeOfFactor [(ofNat 2, 1), (ofNat 3, 1), (ofNat 5, 1)] = true
#guard isSquarefreeOfFactor [(ofNat 2, 1), (ofNat 3, 2)] = false
#guard (List.range 200).all fun k =>
  k == 0 || isSquarefreeOfFactor (factor (ofNat k)) == isSquarefree (ofNat k)

end Azurite.AzNat
