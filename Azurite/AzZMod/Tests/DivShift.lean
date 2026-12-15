/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.DivShift

/-! Tests of `Azurite.AzZMod.div?`, `shl`, `shr`. -/

namespace Azurite.AzZMod

private def withMod (m : Nat) (f : (M : AzNat) → [NeZero M.toNat] → Option Nat) : Option Nat :=
  let M := AzNat.ofNat m
  if h : M.toNat ≠ 0 then
    haveI : NeZero M.toNat := ⟨h⟩
    f M
  else none

private def dv (m x y : Nat) : Option Nat :=
  let M := AzNat.ofNat m
  if h : M.toNat ≠ 0 then
    haveI : NeZero M.toNat := ⟨h⟩
    (div? (ofNat M x) (ofNat M y)).map (·.val.toNat)
  else none

private def sl (m x : Nat) (s : Int) : Option Nat :=
  withMod m fun M _ => some (shl (ofNat M x) s).val.toNat

private def sr (m x : Nat) (s : Int) : Option Nat :=
  withMod m fun M _ => some (shr (ofNat M x) s).val.toNat

#guard dv 10 6 4 == some 4
#guard dv 10 2 5 == none
#guard dv 7 3 5 == some 2
#guard dv 12 0 0 == some 0
#guard dv 12 4 0 == none
-- the least quotient, against a naive search, for every `m ≤ 30`
#guard (List.range 31).all fun m => m == 0 ||
  (List.range m).all fun x => (List.range m).all fun y =>
    dv m x y == (List.range m).find? fun q => q * y % m == x

#guard sl 10 3 2 == some 2
#guard sl 10 7 (-1) == some 3
#guard sl 1000 3 100 == some (3 * 2 ^ 100 % 1000)
#guard sr 10 7 1 == some 3
#guard sr 10 3 (-2) == some 2
#guard sr 10 3 0 == some 3

end Azurite.AzZMod
