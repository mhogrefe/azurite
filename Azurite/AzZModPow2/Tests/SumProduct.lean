/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.SumProduct

/-! Tests of `Azurite.AzZModPow2.SumProduct` (Malachite's `mod_power_of_2_sum`,
`mod_power_of_2_product`). -/

section Tests

open Azurite

/-- `sum` and `product` of `xs` modulo `2^k`, as naturals. -/
private def sp (k : Nat) (xs : List Nat) : Nat × Nat :=
  let l := xs.map fun x => AzZModPow2.ofNat k x
  ((AzZModPow2.sum l).val.toNat, (AzZModPow2.product l).val.toNat)

#guard sp 4 [] == (0, 1)
#guard sp 4 [5] == (5, 5)
#guard sp 4 [3, 4, 5] == (12, 12)
#guard sp 4 [7, 9, 15] == (15, 1)
#guard sp 4 [2, 4, 6, 8] == (4, 0)
#guard sp 0 [3, 4] == (0, 0)
#guard sp 3 [3, 0, 5] == (0, 0)

private def chk (k : Nat) (xs : List Nat) : Bool :=
  sp k xs == ((xs.map (· % 2 ^ k)).sum % 2 ^ k, (xs.map (· % 2 ^ k)).prod % 2 ^ k)

#guard (List.range 30).all fun i =>
  [1, 5, 63, 64, 65, 128, 200 + 7 * i].all fun k =>
    [1, 2, 7, 8, 9, 20, 41].all fun n =>
      chk k ((List.range n).map fun j => 7 ^ (3 * j + i) + 5 ^ (2 * i + j) + j)

end Tests
