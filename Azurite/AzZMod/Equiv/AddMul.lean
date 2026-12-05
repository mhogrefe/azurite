/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.AddMul
public import Azurite.AzZMod.Equiv.RingEquiv
public import Azurite.AzNat.Equiv.AddMul
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzZMod.Equiv.Pow

@[expose] public section

/-!
# Correctness of `AzZMod.addMul` and `AzZMod.subMul`

`toZMod_addMul`, `toZMod_subMul` in `ZMod m`; `addMul_eq`, `subMul_eq`: `a + b * c` and
`a - b * c` in the ring `AzZMod m`; the same for `addMulShl`, `subMulShl` with the factor
`2 ^ s` (`toZMod_shlMod` for the shifted product, both paths).
-/

namespace Azurite.AzZMod

variable {m : AzNat}

theorem toZMod_addMul [NeZero m.toNat] (a b c : AzZMod m) :
    toZMod (addMul a b c) = toZMod a + toZMod b * toZMod c := by
  unfold addMul
  rw [toZMod_ofAzNat, AzNat.toNat_addMul]
  push_cast
  rfl

theorem toZMod_subMul [NeZero m.toNat] (a b c : AzZMod m) :
    toZMod (subMul a b c) = toZMod a - toZMod b * toZMod c := by
  unfold subMul
  rw [toZMod_sub, toZMod_ofAzNat, AzNat.toNat_mul]
  push_cast
  rfl

/-- **`addMul` is `a + b * c`.** -/
theorem addMul_eq [NeZero m.toNat] (a b c : AzZMod m) : addMul a b c = a + b * c := by
  apply toZMod_injective
  rw [toZMod_addMul, toZMod_add, toZMod_mul]

/-- **`subMul` is `a - b * c`.** -/
theorem subMul_eq [NeZero m.toNat] (a b c : AzZMod m) : subMul a b c = a - b * c := by
  apply toZMod_injective
  rw [toZMod_subMul, toZMod_sub, toZMod_mul]

/-- `shlMod t s` is `t 2^s` in `ZMod m`, on both paths. -/
theorem toZMod_shlMod [NeZero m.toNat] (t : AzNat) (s : ℕ) :
    toZMod (shlMod (m := m) t s) = (t.toNat : ZMod m.toNat) * 2 ^ s := by
  unfold shlMod
  split_ifs
  · rw [toZMod_ofAzNat, AzNat.toNat_hShiftLeft, Nat.shiftLeft_eq]; push_cast; rfl
  · rw [toZMod_mul, toZMod_ofAzNat, toZMod_pow]
    congr 1
    show toZMod ((2 : ℕ) : AzZMod m) ^ s = _
    rw [toZMod_natCast]; rfl

theorem toZMod_addMulShl [NeZero m.toNat] (a b c : AzZMod m) (s : ℕ) :
    toZMod (addMulShl a b c s) = toZMod a + toZMod b * toZMod c * 2 ^ s := by
  unfold addMulShl
  split_ifs
  · rw [toZMod_ofAzNat, AzNat.toNat_addMulShl]; push_cast; rfl
  · rw [toZMod_add, toZMod_shlMod, AzNat.toNat_mul]; push_cast; rfl

theorem toZMod_subMulShl [NeZero m.toNat] (a b c : AzZMod m) (s : ℕ) :
    toZMod (subMulShl a b c s) = toZMod a - toZMod b * toZMod c * 2 ^ s := by
  unfold subMulShl
  rw [toZMod_sub, toZMod_shlMod, AzNat.toNat_mul]; push_cast; rfl

/-- **`addMulShl` is `a + b * c * 2 ^ s`.** -/
theorem addMulShl_eq [NeZero m.toNat] (a b c : AzZMod m) (s : ℕ) :
    addMulShl a b c s = a + b * c * 2 ^ s := by
  apply toZMod_injective
  rw [toZMod_addMulShl, ← ringEquivZMod_apply, ← ringEquivZMod_apply, ← ringEquivZMod_apply,
    ← ringEquivZMod_apply]
  simp [map_add, map_mul, map_pow, map_ofNat]

/-- **`subMulShl` is `a - b * c * 2 ^ s`.** -/
theorem subMulShl_eq [NeZero m.toNat] (a b c : AzZMod m) (s : ℕ) :
    subMulShl a b c s = a - b * c * 2 ^ s := by
  apply toZMod_injective
  rw [toZMod_subMulShl, ← ringEquivZMod_apply, ← ringEquivZMod_apply, ← ringEquivZMod_apply,
    ← ringEquivZMod_apply]
  simp [map_sub, map_mul, map_pow, map_ofNat]

end Azurite.AzZMod
