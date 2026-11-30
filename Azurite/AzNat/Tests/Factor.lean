/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor

/-! Tests of `Azurite.AzNat.Factor`. -/

section Tests

open Azurite Azurite.AzNat

private def F (k : Nat) : List (Nat × Nat) := (factor (ofNat k)).map fun (p, e) => (p.toNat, e)

#guard F 0 == [] && F 1 == [] && F 2 == [(2, 1)] && F 3 == [(3, 1)] && F 4 == [(2, 2)]
#guard F 12 == [(2, 2), (3, 1)] && F 360 == [(2, 3), (3, 2), (5, 1)]
#guard F 97 == [(97, 1)] && F 1024 == [(2, 10)] && F (2 ^ 64) == [(2, 64)]
#guard F 600851475143 == [(71, 1), (839, 1), (1471, 1), (6857, 1)]
#guard F (2 ^ 32 + 1) == [(641, 1), (6700417, 1)]
-- a prime above the trial bound, and powers of one
#guard F 1000003 == [(1000003, 1)] && F (1000003 ^ 3) == [(1000003, 3)]
#guard F (2 ^ 5 * 3 ^ 4 * 1000003 ^ 2) == [(2, 5), (3, 4), (1000003, 2)]
-- cofactors with two primes above the trial bound: complete trial division
#guard F (10007 * 10009) == [(10007, 1), (10009, 1)]
#guard F (7 * 10007 ^ 2 * 10009) == [(7, 1), (10007, 2), (10009, 1)]
#guard F (2 ^ 61 - 1) == [(2 ^ 61 - 1, 1)]
#guard F (10 ^ 30) == [(2, 30), (5, 30)]
#guard F (2 ^ 127 - 1) == [(2 ^ 127 - 1, 1)]
#guard F (Nat.factorial 30) ==
  [(2, 26), (3, 14), (5, 7), (7, 4), (11, 2), (13, 2), (17, 1), (19, 1), (23, 1), (29, 1)]
-- every number of a range multiplies back, with increasing primes
#guard (List.range 2000).all fun k =>
  let f := F (k + 1)
  f.foldl (fun acc pe => acc * pe.1 ^ pe.2) 1 == k + 1 &&
    (f.zip f.tail).all fun (a, b) => a.1 < b.1
-- cofactors that Pollard's rho method splits
#guard F ((2 ^ 31 - 1) * (2 ^ 61 - 1)) == [(2 ^ 31 - 1, 1), (2 ^ 61 - 1, 1)]
#guard F (1000003 * 1000033 * 1000037) == [(1000003, 1), (1000033, 1), (1000037, 1)]
#guard F (1000003 ^ 2 * 1000033) == [(1000003, 2), (1000033, 1)]
#guard F (2 ^ 64 + 1) == [(274177, 1), (67280421310721, 1)]
#guard F (10 ^ 30 + 1) ==
  [(61, 1), (101, 1), (3541, 1), (9901, 1), (27961, 1), (4188901, 1), (39526741, 1)]
-- above 2^63: the general path, with cofactors that go back to machine words
#guard F (2 ^ 64 - 1) == [(3, 1), (5, 1), (17, 1), (257, 1), (641, 1), (65537, 1), (6700417, 1)]
#guard F (2 ^ 63) == [(2, 63)] && F (2 ^ 63 - 1) ==
  [(7, 2), (73, 1), (127, 1), (337, 1), (92737, 1), (649657, 1)]
#guard F ((2 ^ 61 - 1) * 1000003 * 1000033) == [(1000003, 1), (1000033, 1), (2 ^ 61 - 1, 1)]
-- the check of a proposal
#guard checkFactors (ofNat 15) [ofNat 3, ofNat 5] && !checkFactors (ofNat 15) [ofNat 15]
#guard !checkFactors (ofNat 16) [ofNat 3, ofNat 5] && !checkFactors (ofNat 15) []
#guard checkFactors (ofNat 1) [] && !checkFactors (ofNat 12) [ofNat 2, ofNat 6]
-- two prime factors of 15 digits each: the quadratic sieve (or a lucky curve)
#guard F (100000000000031 * 100000000000067) == [(100000000000031, 1), (100000000000067, 1)]
-- the pieces
#guard (trialFactor (ofNat 360)).map toNat == [2, 2, 2, 3, 3, 5]
#guard (splitFactors (fun _ => some (ofNat 10007)) 40 (ofNat (10007 * 10009))).map toNat
  == [10007, 10009]
#guard (splitFactors (fun _ => some (ofNat 5)) 40 (ofNat (10007 * 10009))).map toNat
  == [10007, 10009]
#guard groupRuns [ofNat 2, ofNat 2, ofNat 3, ofNat 7, ofNat 7] ==
  [(ofNat 2, 2), (ofNat 3, 1), (ofNat 7, 2)]

end Tests
