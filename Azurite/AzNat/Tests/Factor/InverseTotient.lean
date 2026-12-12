/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.InverseTotient

/-! Tests of `Azurite.AzNat.Factor.InverseTotient`. -/

section Tests

open Azurite Azurite.AzNat

private def I (k : Nat) : List Nat := (inverseTotient (ofNat k)).map toNat

#guard I 0 == [0] && I 1 == [1, 2] && I 2 == [3, 4, 6] && I 3 == [] && I 4 == [5, 8, 10, 12]
#guard I 6 == [7, 9, 14, 18] && I 8 == [15, 16, 20, 24, 30] && I 14 == [] && I 7 == []
#guard I 12 == [13, 21, 26, 28, 36, 42] && I 16 == [17, 32, 34, 40, 48, 60]
#guard I 24 == [35, 39, 45, 52, 56, 70, 72, 78, 84, 90]
#guard I 72 == [73, 91, 95, 111, 117, 135, 146, 148, 152, 182, 190, 216, 222, 228, 234, 252, 270]
#guard (I 1000000).length == 43 && (I (4 * 1000000007)).isEmpty
-- `φ(m) = 2^32`: thirty-two solutions, from `2^33` to `4 · 3 · 5 · 17 · 257 · 65537`
#guard let l := I (2 ^ 32); l.length == 32 && l.head? == some (2 ^ 33) &&
  l.getLast? == some (4 * (2 ^ 32 - 1))
#guard (I (Nat.factorial 12)).length == 52844
-- `p − 1` for a large prime `p`
#guard [1000000007, 2000000014].all (I 1000000006).contains
#guard ((divisorsOfFactors (factor (ofNat 12))).map toNat).mergeSort == [1, 2, 3, 4, 6, 12]
#guard (totientPrimes (ofNat 12)).map toNat == [13, 7, 5, 3, 2]
-- against the totient of every number of a range (`φ(m) ≤ 60` only for `m < 400`)
#guard (List.range 61).all fun k =>
  I k == (List.range 400).filter fun m => (totient (ofNat m)).toNat == k

-- `inverseTotientOfFactor`: on `factor n`, and on factorizations written by hand
#guard (List.range 61).all fun k =>
  k == 0 || (inverseTotientOfFactor (factor (ofNat k))).map toNat == I k
#guard (inverseTotientOfFactor []).map toNat == [1, 2]
#guard (inverseTotientOfFactor [(ofNat 2, 3), (ofNat 3, 1)]).map toNat == I 24
#guard (inverseTotientOfFactor [(ofNat 3, 1), (ofNat 2, 1), (ofNat 2, 1)]).map toNat == I 12
#guard (totientPrimesOfFactor [(ofNat 2, 2), (ofNat 3, 1)]).map toNat == [13, 7, 5, 3, 2]
-- `φ(m) = 2 p q` for the primes `p = 2^89 − 1`, `q = 2^107 + 8055` (`n` would take minutes to
-- factor): the solutions are `ℓ = 2 p q + 1` (prime) and `2ℓ`; and none for `q = 2^107 − 1`
#guard (inverseTotientOfFactor [(ofNat 2, 1), (ofNat (2 ^ 89 - 1), 1),
  (ofNat (2 ^ 107 + 8055), 1)]).map toNat ==
  [200867255532373784442745261228098378673292385554005529444627,
    401734511064747568885490522456196757346584771108011058889254]
#guard (inverseTotientOfFactor [(ofNat 2, 1), (ofNat (2 ^ 89 - 1), 1),
  (ofNat (2 ^ 107 - 1), 1)]).isEmpty

end Tests
