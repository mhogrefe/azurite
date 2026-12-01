/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Inv
public import Azurite.AzZMod.Equiv.Conversion
public import Azurite.AzZMod.Instances
public import Azurite.AzZMod.ToString
public import Azurite.AzInt.Equiv.ExtendedGcd

@[expose] public section

/-!
## Correctness of the modular inverse `AzZMod.inv`

`inv` is a two-sided inverse of any residue coprime to the modulus (and hence
such a residue is a unit).  The proof casts the Bézout identity
`s · a.val + t · m = 1` into `ZMod m.toNat`, where the `t · m` term vanishes
(`m ≡ 0`), leaving `s · a.val = 1`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- **Correctness:** `inv` is a right inverse. -/
@[simp] theorem mul_inv [NeZero m.toNat] (a : AzZMod m) (h : Nat.Coprime a.val.toNat m.toNat) :
    a * a.inv h = 1 := by
  apply toZMod_injective
  rw [toZMod_mul, toZMod_one]
  show toZMod a * toZMod (ofAzInt m (AzInt.egcd a.val m).2.1) = 1
  rw [toZMod_ofAzInt]
  -- Bézout `s · a.val + t · m = gcd = 1`, cast into `ZMod m.toNat`.
  have hg1 : (AzInt.egcd a.val m).1.toNat = 1 := (AzInt.egcd_gcd a.val m).trans h
  have hb := AzInt.egcd_bezout a.val m
  rw [hg1, Nat.cast_one] at hb
  have hbz := congrArg (fun z : ℤ => (z : ZMod m.toNat)) hb
  push_cast at hbz
  rw [ZMod.natCast_self, mul_zero, add_zero] at hbz
  -- hbz : ↑s.toInt * ↑a.val.toNat = 1; goal is the same product commuted.
  rw [mul_comm]
  exact hbz

/-- **Correctness:** `inv` is a left inverse. -/
@[simp] theorem inv_mul [NeZero m.toNat] (a : AzZMod m) (h : Nat.Coprime a.val.toNat m.toNat) :
    a.inv h * a = 1 := by
  rw [mul_comm]; exact mul_inv a h

/-- A residue coprime to the modulus is a unit of `ℤ / m`. -/
theorem isUnit_of_coprime [NeZero m.toNat] (a : AzZMod m) (h : Nat.Coprime a.val.toNat m.toNat) :
    IsUnit a :=
  ⟨⟨a, a.inv h, mul_inv a h, inv_mul a h⟩, rfl⟩

/-- `(ofNat m a).val` is the reduced literal — convenient for discharging
coprimality of concrete residues. -/
@[simp] theorem val_toNat_ofNat [NeZero m.toNat] (a : Nat) :
    (ofNat m a).val.toNat = a % m.toNat := by
  show ((AzNat.ofNat a % m).toNat) = a % m.toNat
  rw [AzNat.toNat_mod, AzNat.toNat_ofNat]

end Azurite.AzZMod

/-! ### Tests -/
