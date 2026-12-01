/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.MulAddMul
public import Azurite.AzNat.Equiv.AddMul
public import Azurite.AzNat.Equiv.SubMul

@[expose] public section

/-!
# Correctness of `mulAddMul`, `checkedMulSubMul` and `mulSubMul`

`toNat_mulAddMul`: `x · y + z · w`.  `checkedMulSubMul_map_toNat`: `Nat.psub (x · y) (z · w)`
(`none` exactly when `z · w > x · y`, `checkedMulSubMul_eq_none_iff`).  `toNat_mulSubMul`:
`x · y - z · w`, truncated.
-/

namespace Azurite.AzNat

/-- `mulAddMul x y z w` is `x · y + z · w`. -/
theorem toNat_mulAddMul (x y z w : AzNat) :
    (mulAddMul x y z w).toNat = x.toNat * y.toNat + z.toNat * w.toNat := by
  unfold mulAddMul
  split_ifs
  · rw [toNat_addMul, toNat_mul]
  · rw [toNat_addMul, toNat_mul]; ring

/-- `checkedMulSubMul` is partial subtraction: `Nat.psub (x · y) (z · w)`. -/
theorem checkedMulSubMul_map_toNat (x y z w : AzNat) :
    (checkedMulSubMul x y z w).map toNat
      = Nat.psub (x.toNat * y.toNat) (z.toNat * w.toNat) := by
  unfold checkedMulSubMul
  split_ifs with h
  · obtain ⟨hz0, hw0, hs⟩ := h
    have hz := pow_size_sub_one_le_toNat z hz0
    have hw := pow_size_sub_one_le_toNat w hw0
    have hzw : 2 ^ (64 * (z.limbs.size - 1)) * 2 ^ (64 * (w.limbs.size - 1)) ≤
        z.toNat * w.toNat := Nat.mul_le_mul hz hw
    rw [← Nat.pow_add] at hzw
    have hxy : x.toNat * y.toNat < 2 ^ (64 * x.limbs.size) * 2 ^ (64 * y.limbs.size) :=
      Nat.mul_lt_mul_of_lt_of_le (toNat_lt_pow x) (toNat_lt_pow y).le (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at hxy
    have hpw : 2 ^ (64 * x.limbs.size + 64 * y.limbs.size) ≤
        2 ^ (64 * (z.limbs.size - 1) + 64 * (w.limbs.size - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.psub_eq_none.mpr (by omega)).symm
  · rw [checkedSubMul_map_toNat, toNat_mul]

/-- `checkedMulSubMul x y z w` is `none` exactly when `z · w > x · y`. -/
theorem checkedMulSubMul_eq_none_iff (x y z w : AzNat) :
    checkedMulSubMul x y z w = none ↔ x.toNat * y.toNat < z.toNat * w.toNat := by
  rw [← Option.map_eq_none_iff (f := toNat), checkedMulSubMul_map_toNat, Nat.psub_eq_none]

/-- `mulSubMul x y z w` is `x · y - z · w`, truncated at `0`. -/
theorem toNat_mulSubMul (x y z w : AzNat) :
    (mulSubMul x y z w).toNat = x.toNat * y.toNat - z.toNat * w.toNat := by
  have h := checkedMulSubMul_map_toNat x y z w
  unfold mulSubMul
  cases hc : checkedMulSubMul x y z w with
  | none =>
    rw [hc, Option.map_none] at h
    have := Nat.psub_eq_none.mp h.symm
    simp only [Option.getD_none, toNat_zero]; omega
  | some v =>
    rw [hc, Option.map_some] at h
    have := Nat.psub_eq_some.mp h.symm
    simp only [Option.getD_some]; omega

end Azurite.AzNat
