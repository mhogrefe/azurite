/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.AddMul
public import Azurite.AzZModPow2.Equiv.RingEquiv

@[expose] public section

/-!
# Correctness of `AzZModPow2.addMul` and `AzZModPow2.subMul`

`toZMod_addMul`, `toZMod_subMul` in `ZMod (2^k)`; `addMul_eq`, `subMul_eq`; the same for
`addMulShl`, `subMulShl` (`toZMod_mulShl`: the low `k - s` bits of `b c`, shifted, are
`b c 2^s` modulo `2^k`).
-/

namespace Azurite.AzZModPow2

variable {k : ℕ}

theorem toZMod_addMul (a b c : AzZModPow2 k) :
    toZMod (addMul a b c) = toZMod a + toZMod b * toZMod c := by
  unfold addMul; rw [toZMod_add, toZMod_mul]

theorem toZMod_subMul (a b c : AzZModPow2 k) :
    toZMod (subMul a b c) = toZMod a - toZMod b * toZMod c := by
  unfold subMul; rw [toZMod_sub, toZMod_mul]

/-- **`addMul` is `a + b * c`.** -/
theorem addMul_eq (a b c : AzZModPow2 k) : addMul a b c = a + b * c := rfl

/-- **`subMul` is `a - b * c`.** -/
theorem subMul_eq (a b c : AzZModPow2 k) : subMul a b c = a - b * c := rfl

/-- `2^s = 0` in `ZMod (2^k)` for `s ≥ k`. -/
theorem two_pow_eq_zero {s : ℕ} (h : k ≤ s) : (2 : ZMod (2 ^ k)) ^ s = 0 := by
  rw [show s = k + (s - k) by omega, pow_add]
  have : ((2 : ZMod (2 ^ k)) ^ k) = ((2 ^ k : ℕ) : ZMod (2 ^ k)) := by push_cast; rfl
  rw [this, ZMod.natCast_self, zero_mul]

/-- `mulShl b c s` is `b c 2^s` in `ZMod (2^k)`. -/
theorem toZMod_mulShl (b c : AzZModPow2 k) (s : ℕ) :
    toZMod (mulShl b c s) = toZMod b * toZMod c * 2 ^ s := by
  unfold mulShl
  split_ifs with h
  · show ((((AzNat.mulDispatchModPow2 b.val c.val (k - s)) <<< s).toNat : ℕ) : ZMod (2 ^ k))
      = _
    rw [AzNat.toNat_hShiftLeft, AzNat.toNat_mulDispatchModPow2, Nat.shiftLeft_eq]
    set x := b.val.toNat * c.val.toNat
    have hx : x * 2 ^ s = x % 2 ^ (k - s) * 2 ^ s + 2 ^ k * (x / 2 ^ (k - s)) := by
      have h2 : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
      rw [h2]
      conv_lhs => rw [← Nat.mod_add_div x (2 ^ (k - s))]
      ring
    have hc : ((x * 2 ^ s : ℕ) : ZMod (2 ^ k))
        = ((x % 2 ^ (k - s) * 2 ^ s : ℕ) : ZMod (2 ^ k)) := by
      rw [hx, Nat.cast_add, Nat.cast_mul (2 ^ k), ZMod.natCast_self, zero_mul, add_zero]
    rw [← hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]; rfl
  · rw [two_pow_eq_zero (by omega), mul_zero, toZMod_zero]

theorem toZMod_addMulShl (a b c : AzZModPow2 k) (s : ℕ) :
    toZMod (addMulShl a b c s) = toZMod a + toZMod b * toZMod c * 2 ^ s := by
  unfold addMulShl
  split_ifs with h
  · rw [toZMod_add, toZMod_mulShl]
  · rw [two_pow_eq_zero (by omega), mul_zero, add_zero]

theorem toZMod_subMulShl (a b c : AzZModPow2 k) (s : ℕ) :
    toZMod (subMulShl a b c s) = toZMod a - toZMod b * toZMod c * 2 ^ s := by
  unfold subMulShl
  split_ifs with h
  · rw [toZMod_sub, toZMod_mulShl]
  · rw [two_pow_eq_zero (by omega), mul_zero, sub_zero]

/-- **`addMulShl` is `a + b * c * 2 ^ s`.** -/
theorem addMulShl_eq (a b c : AzZModPow2 k) (s : ℕ) :
    addMulShl a b c s = a + b * c * 2 ^ s := by
  apply toZMod_injective
  rw [toZMod_addMulShl, ← ringEquivZMod_apply, ← ringEquivZMod_apply, ← ringEquivZMod_apply,
    ← ringEquivZMod_apply]
  simp [map_add, map_mul, map_pow, map_ofNat]

/-- **`subMulShl` is `a - b * c * 2 ^ s`.** -/
theorem subMulShl_eq (a b c : AzZModPow2 k) (s : ℕ) :
    subMulShl a b c s = a - b * c * 2 ^ s := by
  apply toZMod_injective
  rw [toZMod_subMulShl, ← ringEquivZMod_apply, ← ringEquivZMod_apply, ← ringEquivZMod_apply,
    ← ringEquivZMod_apply]
  simp [map_sub, map_mul, map_pow, map_ofNat]

end Azurite.AzZModPow2
