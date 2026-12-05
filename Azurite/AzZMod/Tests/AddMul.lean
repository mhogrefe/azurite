/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.AddMul

/-! Tests of `Azurite.AzZMod.AddMul` (Malachite's `mod_add_mul`, `mod_sub_mul`). -/

section Tests

open Azurite

/-- `addMul` and `subMul` of `a, b, c` modulo `m`, as naturals. -/
private def am (m a b c : Nat) : Nat × Nat :=
  let M := AzNat.ofNat m
  if h : M.toNat ≠ 0 then
    haveI : NeZero M.toNat := ⟨h⟩
    let f := AzZMod.ofNat M
    ((AzZMod.addMul (f a) (f b) (f c)).val.toNat, (AzZMod.subMul (f a) (f b) (f c)).val.toNat)
  else (0, 0)

#guard am 7 2 3 4 == (0, 4)
#guard am 7 0 0 5 == (0, 0)
#guard am 7 6 6 6 == (0, 5)
#guard am 1 0 0 0 == (0, 0)
#guard am 10 9 9 9 == (0, 8)

private def chk (m a b c : Nat) : Bool :=
  am m a b c == ((a + b * c) % m, (a % m + m - (b % m) * (c % m) % m) % m)

#guard (List.range 30).all fun i =>
  [7, 2 ^ 64 - 59, 2 ^ 64, 2 ^ 64 + 13, 3 ^ (40 + 9 * i), 10 ^ (20 + 7 * i) + 2 * i].all fun m =>
    [(0, 0, 0), (1, 2, 3), (7 ^ (20 + i), 5 ^ (30 + i), 3 ^ (50 + i)),
      (2 ^ 300 + i, 11, 13 ^ (40 + i)), (i, 3 ^ (90 + i), 17)].all fun (a, b, c) =>
      chk m a b c

/-- `addMulShl` and `subMulShl` modulo `m`, as naturals. -/
private def ams (m a b c s : Nat) : Nat × Nat :=
  let M := AzNat.ofNat m
  if h : M.toNat ≠ 0 then
    haveI : NeZero M.toNat := ⟨h⟩
    let f := AzZMod.ofNat M
    ((AzZMod.addMulShl (f a) (f b) (f c) s).val.toNat,
      (AzZMod.subMulShl (f a) (f b) (f c) s).val.toNat)
  else (0, 0)

#guard ams 7 2 3 4 1 == (5, 6)
#guard ams 7 0 0 5 9 == (0, 0)
#guard ams 1 3 4 5 6 == (0, 0)

-- short shifts (one reduction) and long ones (modular power of two), against `Nat`
private def chks (m a b c s : Nat) : Bool :=
  let t := (b % m) * (c % m) * (2 ^ s % m) % m
  ams m a b c s == ((a % m + t) % m, (a % m + m - t) % m)

#guard (List.range 12).all fun i =>
  [7, 2 ^ 64 - 59, 2 ^ 64 + 13, 3 ^ (40 + 9 * i), 10 ^ (20 + 7 * i) + 2 * i].all fun m =>
    [0, 1, 63, 64, 65, 300, 511, 512, 513, 2000 + 37 * i, 100000 + i].all fun s =>
      [(1, 2, 3), (7 ^ (20 + i), 5 ^ (30 + i), 3 ^ (50 + i)), (i, 3 ^ (90 + i), 17)].all
        fun (a, b, c) => chks m a b c s

end Tests
