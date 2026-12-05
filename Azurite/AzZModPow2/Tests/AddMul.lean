/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.AddMul

/-! Tests of `Azurite.AzZModPow2.AddMul` (Malachite's `mod_power_of_2_add_mul`,
`mod_power_of_2_sub_mul`). -/

section Tests

open Azurite

/-- `addMul` and `subMul` of `a, b, c` modulo `2^k`, as naturals. -/
private def am (k a b c : Nat) : Nat × Nat :=
  let f := AzZModPow2.ofNat k
  ((AzZModPow2.addMul (f a) (f b) (f c)).val.toNat,
    (AzZModPow2.subMul (f a) (f b) (f c)).val.toNat)

#guard am 3 2 3 4 == (6, 6)
#guard am 4 15 15 15 == (0, 14)
#guard am 0 5 6 7 == (0, 0)
#guard am 8 0 0 9 == (0, 0)

private def chk (k a b c : Nat) : Bool :=
  am k a b c == ((a + b * c) % 2 ^ k, (a % 2 ^ k + 2 ^ k - (b * c) % 2 ^ k) % 2 ^ k)

#guard (List.range 30).all fun i =>
  [1, 5, 63, 64, 65, 128, 200 + 7 * i].all fun k =>
    [(0, 0, 0), (1, 2, 3), (7 ^ (20 + i), 5 ^ (30 + i), 3 ^ (50 + i)),
      (2 ^ 300 + i, 11, 13 ^ (40 + i)), (i, 3 ^ (90 + i), 17)].all fun (a, b, c) =>
      chk k a b c

/-- `addMulShl` and `subMulShl` modulo `2^k`, as naturals. -/
private def ams (k a b c s : Nat) : Nat × Nat :=
  let f := AzZModPow2.ofNat k
  ((AzZModPow2.addMulShl (f a) (f b) (f c) s).val.toNat,
    (AzZModPow2.subMulShl (f a) (f b) (f c) s).val.toNat)

#guard ams 4 1 3 5 2 == (13, 5)
#guard ams 4 1 3 5 4 == (1, 1)
#guard ams 4 1 3 5 3 == (9, 9)
#guard ams 0 5 6 7 1 == (0, 0)

private def chks (k a b c s : Nat) : Bool :=
  let t := (b * c * 2 ^ s) % 2 ^ k
  ams k a b c s == ((a % 2 ^ k + t) % 2 ^ k, (a % 2 ^ k + 2 ^ k - t) % 2 ^ k)

#guard (List.range 12).all fun i =>
  [1, 5, 63, 64, 65, 128, 200 + 7 * i].all fun k =>
    [0, 1, 3, 63, 64, 65, 127, 128, 199 + i, 300].all fun s =>
      [(1, 2, 3), (7 ^ (20 + i), 5 ^ (30 + i), 3 ^ (50 + i)), (i, 3 ^ (90 + i), 17)].all
        fun (a, b, c) => chks k a b c s

end Tests
