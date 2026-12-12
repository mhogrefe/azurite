/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.Divisors

/-! Tests of `Azurite.AzNat.Factor.Divisors`. -/

section Tests

open Azurite Azurite.AzNat

private def D (k : Nat) : List Nat := (divisors (ofNat k)).map toNat

#guard D 0 == [] && D 1 == [1] && D 2 == [1, 2] && D 12 == [1, 2, 3, 4, 6, 12]
-- a perfect square lists its root once
#guard D 36 == [1, 2, 3, 4, 6, 9, 12, 18, 36]
#guard D 360 == [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90,
  120, 180, 360]
#guard D (2 ^ 61 - 1) == [1, 2 ^ 61 - 1]
#guard D (2 ^ 64 + 1) == [1, 274177, 67280421310721, 2 ^ 64 + 1]
#guard D (1000000007 * 1000000009) == [1, 1000000007, 1000000009, 1000000007 * 1000000009]
#guard D (2 ^ 100) == (List.range 101).map (2 ^ ·)
#guard (D (10 ^ 20)).length == 441 && (D (Nat.factorial 20)).length == 41040
-- against the divisors by direct search
#guard (List.range 300).all fun k =>
  D k == (List.range (k + 1)).filter fun d => d != 0 && k % d == 0

-- `divisorsOfFactor`: on `factor n`, and on factorizations written by hand
#guard (List.range 300).all fun k =>
  k == 0 || ((divisorsOfFactor (factor (ofNat k))).map toNat) == D k
#guard (divisorsOfFactor []).map toNat == [1]
#guard (divisorsOfFactor [(ofNat 2, 3), (ofNat 3, 1)]).map toNat == [1, 2, 3, 4, 6, 8, 12, 24]
#guard (divisorsOfFactor [(ofNat 7, 1), (ofNat 2, 2)]).map toNat == [1, 2, 4, 7, 14, 28]
#guard (divisorsOfFactor [(ofNat (2 ^ 61 - 1), 1), (ofNat (2 ^ 89 - 1), 1)]).map toNat ==
  [1, 2 ^ 61 - 1, 2 ^ 89 - 1, (2 ^ 61 - 1) * (2 ^ 89 - 1)]

-- `divisorsTrial`: unordered, the root of a square twice
#guard ((divisorsTrial (ofNat 36)).map toNat).mergeSort == [1, 2, 3, 4, 6, 6, 9, 12, 18, 36]
#guard (divisorsTrial (ofNat 0)).isEmpty
#guard (List.range 300).all fun k =>
  ((divisorsTrial (ofNat k)).map toNat).mergeSort.dedup == D k

end Tests
