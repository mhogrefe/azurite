/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.PerfectPower

/-! Tests of `Azurite.AzNat.PerfectPower`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

private def E (k : Nat) : Option (Nat × Nat) :=
  (expressAsPower (N k)).map fun (x, e) => (x.toNat, e)

#guard (List.range 40).filter (fun k => isPerfectPower (N k)) ==
  [0, 1, 4, 8, 9, 16, 25, 27, 32, 36]
#guard E 0 == some (0, 2) && E 1 == some (1, 2) && E 2 == none && E 3 == none
#guard E 4 == some (2, 2) && E 8 == some (2, 3) && E 16 == some (2, 4)
#guard E 64 == some (2, 6) && E 729 == some (3, 6) && E 46656 == some (6, 6)
#guard E (3 ^ 5) == some (3, 5) && E (3 ^ 5 + 2) == none
#guard E (10 ^ 30) == some (10, 30) && E (10 ^ 30 + 1) == none
#guard E (12 ^ 77) == some (12, 77) && E (12 ^ 77 * 5) == none
#guard E ((10 ^ 20 + 39) ^ 7) == some (10 ^ 20 + 39, 7)
#guard E ((10 ^ 20 + 39) ^ 7 + 2) == none
#guard E ((2 ^ 100 + 277) ^ 2) == some (2 ^ 100 + 277, 2)
#guard E ((2 ^ 64 * 3) ^ 15) == some (2 ^ 64 * 3, 15)
#guard E (2 ^ 97) == some (2, 97) && E (2 ^ 97 * 3) == none
#guard E (7 ^ 210) == some (7, 210) && E (15 ^ 64) == some (15, 64)
-- agreement with the root-by-root test on a range
#guard (List.range 3000).all fun k =>
  isPerfectPower (N k) == (k ≤ 1 || (List.range 12).any fun j => isPow (N k) (j + 2))
-- the hints: inverses and roots modulo powers of two
#guard (invModPow2Hint (N 12345) 100 * N 12345).modPow2 100 == N 1
#guard powModPow2 (N 3) 10 7 == N (3 ^ 7 % 1024)
#guard powModPow2 (N 3) 0 7 == N 0 && powModPow2 (N 3) 5 0 == N 1
-- the same in machine words
#guard powWord 3 7 == 2187 && powWord 3 0 == 1 && powWord 2 64 == 0
#guard lowBitsWord 1000 4 == 8 && lowBitsWord 1000 64 == 1000 && lowBitsWord 1000 0 == 0
#guard invWordHint 12345 * 12345 == 1
#guard (List.range 200).all fun i =>
  let m := (2 * i + 1).toUInt64 * 6700417
  let k := 3 + 2 * (i % 9)
  powWord (rootWordHint m k) k == m
#guard (oddRootWord? (N (37 ^ 11)) 11).map toNat == some 37
#guard oddRootWord? (N (37 ^ 11 + 2)) 11 == none
#guard (oddRootWord? (N (4294967291 ^ 3)) 3).map toNat == some 4294967291
#guard oddRootWord? (N (4294967291 ^ 3 + 2)) 3 == none
-- the candidate of `oddRoot?` is right, so the fallback is not taken
#guard (List.range 200).all fun i =>
  let m := N (2 * i + 1)
  let k := 3 + 2 * (i % 4)
  let b := (m.size + k - 1) / k
  let r := (rootHint (invModPow2Hint m b) (invModPow2Hint (N k) b) k b).modPow2 b
  (powModPow2 r b k) == m.modPow2 b

end Tests
