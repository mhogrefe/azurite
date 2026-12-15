/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.DiscreteLog
import Azurite.AzNat.ParseBase
import Azurite.AzNat.ToStringBase

/-! Tests of `Azurite.AzZMod.discreteLog` (Malachite's `mod_discrete_log`). -/

namespace Azurite.AzZMod

private def N (s : String) : AzNat := (AzNat.parse s).get!

private def dlog (b a m : String) : Option String :=
  let mm := N m
  if h : mm.limbs.size = 0 then none
  else
    haveI : NeZero mm.toNat := ⟨fun h0 => h ((AzNat.toNat_eq_zero_iff _).mp h0)⟩
    (discreteLog (ofAzNat mm (N b)) (ofAzNat mm (N a))).map AzNat.toString

#guard dlog "8" "2" "11" == some "3"
#guard dlog "1" "2" "11" == some "0"
#guard dlog "3" "3" "7" == some "1"
#guard dlog "3" "2" "7" == none
#guard dlog "2" "4" "7" == some "2"
-- non-invertible bases
#guard dlog "0" "0" "10" == some "1"
#guard dlog "1" "0" "10" == some "0"
#guard dlog "5" "0" "10" == none
#guard dlog "4" "2" "12" == some "2"
#guard dlog "8" "2" "12" == some "3"
#guard dlog "0" "0" "1" == some "0"
-- larger moduli (checked against SymPy's `discrete_log`)
#guard dlog "13" "3" "1000003" == none
#guard dlog "123456789" "5" "1000000007" == some "981640996"
#guard dlog "123456789" "2" "1000000007000000063" == none

/-- The least `x < bound` with `aˣ ≡ b (mod m)`, by trying every `x`. -/
private def bruteNat (b a m bound : Nat) : Option Nat :=
  (List.range bound).find? fun x => a ^ x % m == b % m

-- Exhaustive agreement with the naive search for every `m ≤ 40` and all residues `a`, `b`
-- (a solution, if any, is below `m`).
#guard (List.range 41).all fun m => m == 0 ||
  (List.range m).all fun a => (List.range m).all fun b =>
    let mm := AzNat.ofNat m
    if h : mm.toNat ≠ 0 then
      haveI : NeZero mm.toNat := ⟨h⟩
      (discreteLog (ofNat mm b) (ofNat mm a)).map AzNat.toNat == bruteNat b a m (m + 1)
    else true

end Azurite.AzZMod
