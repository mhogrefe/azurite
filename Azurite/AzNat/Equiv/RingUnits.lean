/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.RingUnits
public import Azurite.AzNat.Equiv.RingEquiv
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

/-!
# Correctness of the `RingUnits` classes on `AzNat`

`sign_eq` (`sign x = compare x.toNat 0`), `isUnit_iff` (agreement with Mathlib's `IsUnit`),
`isUnit_eq_true_iff` (`x.toNat = 1`), `conjugate_eq`, `canonicalizeUnit_eq` and
`toNat_canonicalizeUnit` (Mathlib's `normalize` on `ℕ`), `canonicalUnitIPow_eq`.
-/

namespace Azurite.AzNat

/-- `sign` is the comparison of the value with `0`. -/
theorem sign_eq (x : AzNat) : x.sign = Ord.compare x.toNat 0 := by
  unfold sign
  by_cases h : x.limbs.size = 0
  · simp [h, (toNat_eq_zero_iff x).mpr h]
  · have : x.toNat ≠ 0 := fun e => h ((toNat_eq_zero_iff x).mp e)
    simp only [h, ↓reduceIte]
    exact (compare_gt_iff_gt.mpr (Nat.pos_of_ne_zero this)).symm

/-- `isUnit x` holds iff `x` is `1`. -/
theorem isUnit_eq_true_iff (x : AzNat) : x.isUnit = true ↔ x.toNat = 1 := by
  unfold isUnit; rw [beqUInt64_eq]; rfl

/-- **`isUnit` decides Mathlib's `IsUnit`.** -/
theorem isUnit_iff (x : AzNat) : x.isUnit = true ↔ _root_.IsUnit x := by
  rw [isUnit_eq_true_iff, ← isUnit_map_iff ringEquivNat x, ringEquivNat_apply, Nat.isUnit_iff]

@[simp] theorem conjugate_eq (x : AzNat) : x.conjugate = x := rfl

@[simp] theorem canonicalizeUnit_eq (x : AzNat) : x.canonicalizeUnit = x := rfl

/-- `canonicalizeUnit` is Mathlib's `normalize` on the values. -/
theorem toNat_canonicalizeUnit (x : AzNat) : x.canonicalizeUnit.toNat = normalize x.toNat := by
  rw [canonicalizeUnit_eq, normalize_eq]

@[simp] theorem canonicalUnitIPow_eq (x : AzNat) : x.canonicalUnitIPow = 0 := rfl

end Azurite.AzNat
