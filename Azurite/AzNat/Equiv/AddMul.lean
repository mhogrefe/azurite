/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.AddMul
public import Azurite.AzNat.Equiv.FusedMulAdd
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.ModPow2
public import Azurite.AzNat.Equiv.Mul.Karatsuba
public import Azurite.UInt64.Equiv.MulAddWithCarry
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Correctness of `addMul` and `addMulShl`

`addMulLimbsAt_toNat` is the invariant of the fused pass: after it, the pushed limbs are
`out + 2^(64(s+i)) · carry` plus `2^(64s)` times the part of `x[off:] + f · b` not yet read.
From it, `toNat_addMulLimbsShifted` (`x + f · b · 2^(64q)`, the low limbs of `x` copied),
`toNat_addMul` (`x + y · z`) and `toNat_addMulShl` (`x + y · z · 2^k`).
-/

namespace Azurite.AzNat


/-- A one-limb `AzNat` is its limb. -/
theorem toNat_eq_getD_of_size_eq_one (a : AzNat) (h : a.limbs.size = 1) :
    a.toNat = (a.limbs.getD 0 0).toNat := by
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (show a.limbs.toList.length = 1 by simpa using h)
  show toNatLimbsList a.limbs.toList = _
  rw [getD_eq_toList_getD, hu]
  simp [toNatLimbsList]

/-- `addMulLimbShifted x y z q` is `x + y · z · 2^(64q)`. -/
theorem toNat_addMulLimbShifted (x y z : AzNat) (q : Nat) :
    (addMulLimbShifted x y z q).toNat = x.toNat + y.toNat * z.toNat * 2 ^ (64 * q) := by
  unfold addMulLimbShifted
  have hx : toNatLimbsList x.limbs.toList = x.toNat := rfl
  split_ifs with h0 hz hy
  · rcases h0 with h0 | h0
    · rw [(toNat_eq_zero_iff y).mpr h0]; simp
    · rw [(toNat_eq_zero_iff z).mpr h0]; simp
  · rw [toNat_addMulLimbsShifted, hx, toNat_eq_getD_of_size_eq_one z hz]; rfl
  · rw [toNat_addMulLimbsShifted, hx, toNat_eq_getD_of_size_eq_one y hy]
    show x.toNat + z.toNat * _ * _ = _
    ring
  · rw [toNat_addMulLimbsShifted, hx]
    show x.toNat + (y * z).toNat * (1 : UInt64).toNat * _ = _
    rw [toNat_mul]; simp

/-- `addMul x y z` is `x + y · z`. -/
theorem toNat_addMul (x y z : AzNat) : (addMul x y z).toNat = x.toNat + y.toNat * z.toNat := by
  unfold addMul
  split_ifs
  · rw [toNat_addMulLimbShifted]; simp
  · rw [toNat_add, toNat_mul]

/-- `addMulShl x y z k` is `x + y · z · 2^k`. -/
theorem toNat_addMulShl (x y z : AzNat) (k : Nat) :
    (addMulShl x y z k).toNat = x.toNat + y.toNat * z.toNat * 2 ^ k := by
  have hk : 2 ^ k = 2 ^ (k % 64) * 2 ^ (64 * (k / 64)) := by
    rw [← Nat.pow_add]; congr 1; omega
  unfold addMulShl
  split_ifs
  · rw [toNat_addMulLimbShifted, toNat_hShiftLeft, Nat.shiftLeft_eq, hk]; ring
  · rw [toNat_addMulLimbShifted, toNat_hShiftLeft, Nat.shiftLeft_eq, hk]; ring
  · rw [toNat_addMulLimbShifted, toNat_hShiftLeft, Nat.shiftLeft_eq, hk]; ring
  · rw [toNat_addMulLimbShifted, toNat_hShiftLeft, Nat.shiftLeft_eq, hk]; ring
  · rw [toNat_add, toNat_hShiftLeft, Nat.shiftLeft_eq, toNat_mul]

end Azurite.AzNat
