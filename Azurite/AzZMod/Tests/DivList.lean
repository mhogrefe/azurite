/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.DivList

/-! Tests of `Azurite.AzZMod.divList` (Malachite's `mod_div_list`). -/

section Tests

open Azurite

/-- `divList x y` modulo `m` as naturals (`x`, `y` reduced first). -/
private def dl (m x y : Nat) : Option (Nat × Nat × Nat) :=
  let M := AzNat.ofNat m
  if h : M.toNat ≠ 0 then
    haveI : NeZero M.toNat := ⟨h⟩
    (AzZMod.divList (AzZMod.ofNat M x) (AzZMod.ofNat M y)).map
      fun (s, d, l) => (s.val.toNat, d.toNat, l.toNat)
  else none

-- Malachite's examples
#guard dl 10 6 4 == some (4, 5, 2)
#guard dl 10 2 5 == none
#guard dl 7 3 5 == some (2, 7, 1)
#guard dl 12 0 0 == some (0, 1, 12)
#guard dl 12 5 0 == none
#guard dl 12 8 6 == none
#guard dl 12 6 8 == none
#guard dl 12 4 8 == some (2, 3, 4)
#guard dl 1 0 0 == some (0, 1, 1)

/-- The brute-force answer: all `q < m` with `q y ≡ x`. -/
private def brute (m x y : Nat) : List Nat :=
  (List.range m).filter fun q => (q * y) % m == x % m

/-- `divList` against brute force. -/
private def chk (m x y : Nat) : Bool :=
  match dl m x y with
  | none => brute m x y == []
  | some (s, d, l) => brute m x y == (List.range l).map fun i => s + d * i

#guard (List.range 60).all fun m =>
  (List.range (m + 1)).all fun x => (List.range (m + 1)).all fun y => chk (m + 1) x y

-- multi-limb moduli: the quotients satisfy the congruence and are spaced by `m / g`
private def chkBig (m x y : Nat) : Bool :=
  let g := Nat.gcd (y % m) m
  match dl m x y with
  | none => (x % m) % g != 0
  | some (s, d, l) =>
    l == g && d == m / g && s < d && (s * y) % m == x % m && ((s + d * (l - 1)) * y) % m == x % m

#guard (List.range 20).all fun i =>
  [2 ^ 64, 2 ^ 128 + 3 * 2 ^ 70, 3 ^ (60 + i) * 2 ^ (10 + i), 10 ^ (30 + i)].all fun m =>
    [(7 ^ (40 + i), 5 ^ (30 + i)), (2 ^ (70 + i) * 3, 2 ^ (65 + i) * 9), (6 * i + 6, 4 * i + 4),
      (3 ^ (40 + i), 6 ^ (20 + i))].all fun (x, y) => chkBig m x y

end Tests
