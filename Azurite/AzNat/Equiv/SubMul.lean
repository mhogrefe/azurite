/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.SubMul
public import Azurite.AzNat.Equiv.FusedMulAdd
public import Azurite.AzNat.Equiv.AddMul
public import Azurite.AzNat.Equiv.Sub
public import Azurite.UInt64.Equiv.MulWithCarry

@[expose] public section

/-!
# Correctness of `subMul` and `checkedSubMul`

`subMulLimbPass_spec` is the invariant of the fused pass; with it, `checkedSubMulLimb` is the
partial subtraction `Nat.psub x (f · b)` (a nonzero final carry exactly when `f · b > x`, since
the written limbs are below `2^(64n)`).  `checkedSubMul_map_toNat`: `checkedSubMul` is
`Nat.psub x (y · z)`; `toNat_subMul`: `subMul` is `x - y · z` truncated.
-/

namespace Azurite.AzNat


/-- A nonzero `AzNat` is at least `2^(64(size - 1))`. -/
theorem pow_size_sub_one_le_toNat (a : AzNat) (h : a.limbs.size ≠ 0) :
    2 ^ (64 * (a.limbs.size - 1)) ≤ a.toNat := by
  have hne : a.limbs.toList ≠ [] := by
    intro he; apply h; simpa using congrArg List.length he
  have hl : a.limbs.toList.getLast? ≠ some 0 := by
    have := a.last_ne_zero; rwa [← Array.getLast?_toList] at this
  have := pow_le_toNatLimbsList a.limbs.toList hne hl
  rwa [Array.length_toList] at this

/-- `checkedSubMul x y z` is partial subtraction: `none` iff `y · z > x`. -/
theorem checkedSubMul_map_toNat (x y z : AzNat) :
    (checkedSubMul x y z).map toNat = Nat.psub x.toNat (y.toNat * z.toNat) := by
  unfold checkedSubMul
  have hx : toNatLimbsList x.limbs.toList = x.toNat := rfl
  split_ifs with h0 hbig hz hy
  · rcases h0 with h0 | h0
    · rw [(toNat_eq_zero_iff y).mpr h0, Nat.zero_mul, Nat.psub_eq_sub (Nat.zero_le _)]; rfl
    · rw [(toNat_eq_zero_iff z).mpr h0, Nat.mul_zero, Nat.psub_eq_sub (Nat.zero_le _)]; rfl
  · rw [not_or] at h0
    have hy := pow_size_sub_one_le_toNat y h0.1
    have hz := pow_size_sub_one_le_toNat z h0.2
    have hxl := toNat_lt_pow x
    have hyz : 2 ^ (64 * (y.limbs.size - 1)) * 2 ^ (64 * (z.limbs.size - 1)) ≤
        y.toNat * z.toNat := Nat.mul_le_mul hy hz
    rw [← Nat.pow_add] at hyz
    have hpw : 2 ^ (64 * x.limbs.size) ≤
        2 ^ (64 * (y.limbs.size - 1) + 64 * (z.limbs.size - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.psub_eq_none.mpr (by omega)).symm
  · rw [checkedSubMulLimb_map_toNat, hx, toNat_eq_getD_of_size_eq_one z hz]; rfl
  · rw [checkedSubMulLimb_map_toNat, hx, toNat_eq_getD_of_size_eq_one y hy, Nat.mul_comm]; rfl
  · rw [toNat_checkedSub, toNat_mul]

/-- `checkedSubMul x y z` is `none` exactly when `y · z > x`. -/
theorem checkedSubMul_eq_none_iff (x y z : AzNat) :
    checkedSubMul x y z = none ↔ x.toNat < y.toNat * z.toNat := by
  rw [← Option.map_eq_none_iff (f := toNat), checkedSubMul_map_toNat, Nat.psub_eq_none]

/-- `subMul x y z` is `x - y · z`, truncated at `0`. -/
theorem toNat_subMul (x y z : AzNat) :
    (subMul x y z).toNat = x.toNat - y.toNat * z.toNat := by
  have h := checkedSubMul_map_toNat x y z
  unfold subMul
  cases hc : checkedSubMul x y z with
  | none =>
    rw [hc, Option.map_none] at h
    have := Nat.psub_eq_none.mp h.symm
    simp only [Option.getD_none, toNat_zero]; omega
  | some v =>
    rw [hc, Option.map_some] at h
    have := Nat.psub_eq_some.mp h.symm
    simp only [Option.getD_some]; omega

end Azurite.AzNat
