/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.CeilingSqrt
public import Azurite.AzNat.Equiv.SqrtRem
public import Azurite.AzNat.Equiv.Add

/-!
# Correctness of `ceilingSqrt` and `checkedSqrt`
-/

@[expose] public section

namespace Azurite.AzNat

private theorem sqrtRem_snd_zero_iff (n : AzNat) :
    (sqrtRem n).2.limbs.size = 0 ↔ Nat.sqrt n.toNat * Nat.sqrt n.toNat = n.toNat := by
  rw [← toNat_eq_zero_iff, toNat_sqrtRem_snd]
  have := Nat.sqrt_le n.toNat
  constructor <;> intro h <;> omega

/-- `ceilingSqrt` through `Nat.sqrt`: `⌊√n⌋` if `n` is a square, `⌊√n⌋ + 1` otherwise. -/
theorem toNat_ceilingSqrt (n : AzNat) :
    (ceilingSqrt n).toNat =
      if Nat.sqrt n.toNat * Nat.sqrt n.toNat = n.toNat then Nat.sqrt n.toNat
      else Nat.sqrt n.toNat + 1 := by
  unfold ceilingSqrt
  simp only [sqrtRem_snd_zero_iff]
  split_ifs
  · exact toNat_sqrtRem_fst n
  · rw [toNat_addUInt64, toNat_sqrtRem_fst]; rfl

/-- **The ceiling square root is correct**: `ceilingSqrt n` is the least `c` with `n ≤ c²`. -/
theorem ceilingSqrt_spec (n : AzNat) :
    n.toNat ≤ (ceilingSqrt n).toNat ^ 2 ∧
      ∀ y : ℕ, n.toNat ≤ y ^ 2 → (ceilingSqrt n).toNat ≤ y := by
  rw [toNat_ceilingSqrt]
  set s := Nat.sqrt n.toNat
  have hle : s * s ≤ n.toNat := Nat.sqrt_le n.toNat
  have hlt : n.toNat < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n.toNat
  split_ifs with h
  · refine ⟨by rw [sq]; omega, fun y hy => ?_⟩
    by_contra hc
    have : y * y < s * s := Nat.mul_self_lt_mul_self (by omega)
    rw [sq] at hy; omega
  · refine ⟨by rw [sq]; omega, fun y hy => ?_⟩
    by_contra hc
    have : y * y ≤ s * s := Nat.mul_self_le_mul_self (by omega)
    rw [sq] at hy; omega

/-- **The checked square root is exact**: `some r` exactly when `r² = n`. -/
theorem checkedSqrt_eq_some_iff (n r : AzNat) :
    checkedSqrt n = some r ↔ r.toNat ^ 2 = n.toNat := by
  unfold checkedSqrt
  simp only [sqrtRem_snd_zero_iff]
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl; rw [toNat_sqrtRem_fst, sq]; exact h
    · intro hr
      apply toNat_injective
      rw [toNat_sqrtRem_fst, ← hr, sq, Nat.sqrt_eq]
  · simp only [reduceCtorEq, false_iff]
    intro hr
    apply h
    rw [← hr, ← sq, Nat.sqrt_eq', sq]

/-- `checkedSqrt` is `none` exactly when `n` is not a perfect square. -/
theorem checkedSqrt_eq_none_iff (n : AzNat) :
    checkedSqrt n = none ↔ ¬ ∃ y, y ^ 2 = n.toNat := by
  constructor
  · intro h ⟨y, hy⟩
    have : checkedSqrt n = some (ofNat y) := (checkedSqrt_eq_some_iff n _).mpr (by
      rw [toNat_ofNat, hy])
    rw [h] at this; cases this
  · intro h
    cases hc : checkedSqrt n with
    | none => rfl
    | some r => exact absurd ⟨r.toNat, (checkedSqrt_eq_some_iff n r).mp hc⟩ h

/-- `checkedSqrt` through `sqrtRem`: the root when the remainder is zero. -/
theorem checkedSqrt_eq_sqrtRem (n : AzNat) :
    checkedSqrt n = if (sqrtRem n).2.toNat = 0 then some (sqrtRem n).1 else none := by
  unfold checkedSqrt
  simp only [toNat_eq_zero_iff]

end Azurite.AzNat
