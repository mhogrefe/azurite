/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.PPlusMinusOne

/-! Tests of `Azurite.AzNat.Factor.PPlusMinusOne`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

private def big : Nat := 10 ^ 50 + 151

-- `p − 1 = 2 ⋯ 659 · 677 · 683`: first stage
#guard (PM1.pMinusOne (N (249257417243 * big)) 2 1000 20000).map toNat == some 249257417243
-- `p − 1 = ⋯ 727 · 773 · 11783`: second stage; not found without it
#guard (PM1.pMinusOne (N (1091614439518223 * big)) 2 1000 20000).map toNat ==
  some 1091614439518223
#guard PM1.pMinusOne (N (1091614439518223 * big)) 2 1000 1000 == none
#guard PM1.pMinusOne (N (1091614439518223 * big)) 2 1000 11000 == none
-- `2` has order `101` modulo `2^101 − 1`: the base `3` finds `7432339208719`
-- (`p − 1 = 2 · 3 · 101 · 44029 · 278557`, second stage)
#guard (PM1.pMinusOne (N (2 ^ 101 - 1)) 2 50000 300000).map toNat == some 7432339208719
-- `p + 1 = ⋯ 449 · 587 · 821`: first stage of `p + 1` (for a `P` with `P² − 4` a non-residue)
-- (the first `P` for which it is one is 15: for a square `P² − 4` this is a `p − 1` method)
#guard (PM1.pPlusOne (N (150171344761 * big)) 15 1000 20000).map toNat == some 150171344761
#guard PM1.pPlusOne (N (150171344761 * big)) 3 1000 20000 == none
#guard PM1.pMinusOne (N (150171344761 * big)) 2 1000 20000 == none
-- `p + 1 = ⋯ 499 · 839 · 15643`: second stage of `p + 1`
#guard ([3, 5, 7, 11].filterMap fun P =>
  (PM1.pPlusOne (N (1270305450585217 * big)) P 1000 20000).map toNat).contains 1270305450585217
#guard ([3, 5, 7, 11].filterMap fun P =>
  (PM1.pPlusOne (N (1270305450585217 * big)) P 1000 1000).map toNat) == []
-- the Lucas sequence: `V_k(3)` modulo `1009`, against the recurrence
#guard (List.range 40).all fun i =>
  let n := N 1009
  let ctx := MontCtx.make n
  let two := ctx.toMont (N 2)
  let ref := (List.range i).foldl (fun (a, b) _ => (b, (3 * b + 1009 - a) % 1009)) (3, 7)
  ctx.fromMont (PM1.lucasPair ctx n two (ctx.toMont (N 3)) (i + 1)).1 == N ref.1
#guard PM1.primePower 2 1000 == 512 && PM1.primePower 31 1000 == 961 && PM1.primePower 997 1000
  == 997

end Tests
