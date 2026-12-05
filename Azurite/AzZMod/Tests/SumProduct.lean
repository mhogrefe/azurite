/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.SumProduct

/-! Tests of `Azurite.AzZMod.SumProduct` (Malachite's `mod_sum`, `mod_product`). -/

section Tests

open Azurite

/-- `sum` and `product` of `xs` modulo `m`, as naturals. -/
private def sp (m : Nat) (xs : List Nat) : Nat × Nat :=
  let M := AzNat.ofNat m
  if h : M.toNat ≠ 0 then
    haveI : NeZero M.toNat := ⟨h⟩
    let l := xs.map fun x => AzZMod.ofNat M x
    ((AzZMod.sum l).val.toNat, (AzZMod.product l).val.toNat)
  else (0, 0)

#guard sp 7 [] == (0, 1)
#guard sp 7 [5] == (5, 5)
#guard sp 7 [3, 4, 5] == (5, 4)
#guard sp 10 [3, 4, 0, 5] == (2, 0)
#guard sp 1 [3, 4] == (0, 0)
#guard sp 1000 [999, 999, 999] == (997, 999)
-- Montgomery path: odd modulus, at least eight factors
#guard sp 13 [2, 3, 4, 5, 6, 7, 8, 9, 10] == (2, 6)
#guard sp 11 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] == (0, 10)  -- Wilson

-- against `Nat`, odd and even, one- and multi-limb moduli, short and long lists
private def chk (m : Nat) (xs : List Nat) : Bool :=
  sp m xs == ((xs.map (· % m)).sum % m, (xs.map (· % m)).prod % m)

#guard (List.range 30).all fun i =>
  let ms := [3 ^ (5 + 7 * i) + 2 * i, 2 ^ (3 + 9 * i), 10 ^ (4 + 3 * i) + 1, 2 ^ 64 + 2 * i + 1]
  ms.all fun m =>
    [1, 2, 7, 8, 9, 20, 41].all fun n =>
      chk m ((List.range n).map fun j => 7 ^ (3 * j + i) + 5 ^ (2 * i + j) + j)

end Tests
