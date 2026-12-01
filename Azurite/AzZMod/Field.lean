/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Inv
public import Azurite.AzZMod.Equiv.Inv
public import Azurite.AzZMod.Instances
public import Azurite.AzZMod.ToString
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
## `ℤ / p` is a field for prime `p`

When the modulus is prime, every nonzero residue is coprime to it, so the
extended-GCD inverse `AzZMod.inv` applies.  Packaging the total inverse `fieldInv`
(with the `0⁻¹ = 0` convention) yields a computable `Field (AzZMod p)`, hence the
`/` and `⁻¹` operations.  The field is pinned to `ZMod p.toNat` (a field by
`Fact (Nat.Prime p.toNat)`) through `toZMod`.
-/

namespace Azurite.AzZMod

variable {p : AzNat}

/-- A prime modulus is nonzero, so the residue-ring instances apply. -/
instance instNeZeroToNatOfPrime [Fact (Nat.Prime p.toNat)] : NeZero p.toNat :=
  ⟨(Fact.out (p := Nat.Prime p.toNat)).pos.ne'⟩

/-- Total inverse for a prime modulus: `0⁻¹ = 0`, and any nonzero residue is
coprime to the prime `p` (it lies in `(0, p)`), so its extended-GCD `inv` applies. -/
def fieldInv [Fact (Nat.Prime p.toNat)] (a : AzZMod p) : AzZMod p :=
  if h : a.val.limbs.size = 0 then 0
  else a.inv (by
    have hprime : Nat.Prime p.toNat := Fact.out
    have hpos : 0 < a.val.toNat :=
      Nat.pos_of_ne_zero (fun h0 => h ((AzNat.toNat_eq_zero_iff a.val).mp h0))
    exact ((hprime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hpos a.isLt)).symm)

/-- **`ℤ / p` is a field** for prime `p`: every nonzero residue is invertible via
the extended-GCD `inv`, with the usual `0⁻¹ = 0` convention. -/
instance instField [Fact (Nat.Prime p.toNat)] : Field (AzZMod p) where
  inv := fieldInv
  exists_pair_ne := ⟨0, 1, by
    have : Fact (1 < p.toNat) := ⟨(Fact.out (p := Nat.Prime p.toNat)).one_lt⟩
    intro h
    have hz : toZMod (0 : AzZMod p) = toZMod (1 : AzZMod p) := by rw [h]
    rw [toZMod_zero, toZMod_one] at hz
    exact zero_ne_one hz⟩
  mul_inv_cancel a ha := by
    have hsz : a.val.limbs.size ≠ 0 := by
      intro h0
      apply ha
      apply ext
      rw [val_zero]
      apply AzNat.toNat_injective
      rw [(AzNat.toNat_eq_zero_iff a.val).mpr h0, AzNat.toNat_zero]
    show a * fieldInv a = 1
    unfold fieldInv
    rw [dite_eq_right hsz]
    exact mul_inv a _
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

end Azurite.AzZMod

/-! ### Tests -/
