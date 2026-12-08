/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.ConversionChecked
public import Azurite.AzNat.Equiv.Conversion
public import Azurite.AzNat.Equiv.Size

@[expose] public section

/-!
# Equivalence: checked conversions to the primitive integer types

For every primitive integer type: `toT?_eq_some_iff` (`some x` exactly when `x` has the value
`n`) and `toT?_eq_none_iff` (`none` exactly when `n` is at least `2^w` for an unsigned type of
width `w`, `2^(w−1)` for a signed one).
-/

namespace Azurite.AzNat

theorem size_le_iff_lt_two_pow (n : AzNat) (b : ℕ) : n.size ≤ b ↔ n.toNat < 2 ^ b := by
  rw [← size_toNat]
  exact Nat.size_le

theorem toUInt64?_eq_some_iff (n : AzNat) (x : UInt64) :
    n.toUInt64? = some x ↔ n.toNat = x.toNat := by
  unfold toUInt64?
  by_cases h : n.size ≤ 64
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toUInt64).toNat = n.toNat := by
      rw [toUInt64_toNat, Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply UInt64.toNat_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := UInt64.toNat_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toUInt64?_eq_none_iff (n : AzNat) : n.toUInt64? = none ↔ 2 ^ (64) ≤ n.toNat := by
  unfold toUInt64?
  by_cases h : n.size ≤ 64
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toUInt32?_eq_some_iff (n : AzNat) (x : UInt32) :
    n.toUInt32? = some x ↔ n.toNat = x.toNat := by
  unfold toUInt32?
  by_cases h : n.size ≤ 32
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toUInt32).toNat = n.toNat := by
      rw [toUInt32_toNat, Nat.toUInt32_eq, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply UInt32.toNat_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := UInt32.toNat_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toUInt32?_eq_none_iff (n : AzNat) : n.toUInt32? = none ↔ 2 ^ (32) ≤ n.toNat := by
  unfold toUInt32?
  by_cases h : n.size ≤ 32
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toUInt16?_eq_some_iff (n : AzNat) (x : UInt16) :
    n.toUInt16? = some x ↔ n.toNat = x.toNat := by
  unfold toUInt16?
  by_cases h : n.size ≤ 16
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toUInt16).toNat = n.toNat := by
      rw [toUInt16_toNat, Nat.toUInt16_eq, UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply UInt16.toNat_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := UInt16.toNat_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toUInt16?_eq_none_iff (n : AzNat) : n.toUInt16? = none ↔ 2 ^ (16) ≤ n.toNat := by
  unfold toUInt16?
  by_cases h : n.size ≤ 16
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toUInt8?_eq_some_iff (n : AzNat) (x : UInt8) :
    n.toUInt8? = some x ↔ n.toNat = x.toNat := by
  unfold toUInt8?
  by_cases h : n.size ≤ 8
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toUInt8).toNat = n.toNat := by
      rw [toUInt8_toNat, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply UInt8.toNat_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := UInt8.toNat_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toUInt8?_eq_none_iff (n : AzNat) : n.toUInt8? = none ↔ 2 ^ (8) ≤ n.toNat := by
  unfold toUInt8?
  by_cases h : n.size ≤ 8
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toUSize?_eq_some_iff (n : AzNat) (x : USize) :
    n.toUSize? = some x ↔ n.toNat = x.toNat := by
  unfold toUSize?
  by_cases h : n.size ≤ System.Platform.numBits
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toUSize).toNat = n.toNat := by
      rw [toUSize_toNat, Nat.toUSize_eq, USize.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply USize.toNat_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := USize.toNat_lt_two_pow_numBits x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toUSize?_eq_none_iff (n : AzNat) :
    n.toUSize? = none ↔ 2 ^ (System.Platform.numBits) ≤ n.toNat := by
  unfold toUSize?
  by_cases h : n.size ≤ System.Platform.numBits
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toInt64?_eq_some_iff (n : AzNat) (x : Int64) :
    n.toInt64? = some x ↔ (n.toNat : ℤ) = x.toInt := by
  unfold toInt64?
  by_cases h : n.size ≤ 63
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toInt64).toInt = n.toNat := by
      rw [toInt64_toNat]
      simp only [Nat.toUInt64_eq, UInt64.toInt64_ofNat', Int64.toInt_ofNat']
      have hsz : Int64.size = 2 * 2 ^ 63 := rfl
      apply Int.bmod_eq_of_le_mul_two
      · omega
      · omega
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply Int64.toInt_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := Int64.toInt_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toInt64?_eq_none_iff (n : AzNat) : n.toInt64? = none ↔ 2 ^ (63) ≤ n.toNat := by
  unfold toInt64?
  by_cases h : n.size ≤ 63
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toInt32?_eq_some_iff (n : AzNat) (x : Int32) :
    n.toInt32? = some x ↔ (n.toNat : ℤ) = x.toInt := by
  unfold toInt32?
  by_cases h : n.size ≤ 31
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toInt32).toInt = n.toNat := by
      rw [toInt32_toNat]
      simp only [Nat.toUInt32_eq, UInt32.toInt32_ofNat', Int32.toInt_ofNat']
      have hsz : Int32.size = 2 * 2 ^ 31 := rfl
      apply Int.bmod_eq_of_le_mul_two
      · omega
      · omega
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply Int32.toInt_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := Int32.toInt_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toInt32?_eq_none_iff (n : AzNat) : n.toInt32? = none ↔ 2 ^ (31) ≤ n.toNat := by
  unfold toInt32?
  by_cases h : n.size ≤ 31
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toInt16?_eq_some_iff (n : AzNat) (x : Int16) :
    n.toInt16? = some x ↔ (n.toNat : ℤ) = x.toInt := by
  unfold toInt16?
  by_cases h : n.size ≤ 15
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toInt16).toInt = n.toNat := by
      rw [toInt16_toNat]
      simp only [Nat.toUInt16_eq, UInt16.toInt16_ofNat', Int16.toInt_ofNat']
      have hsz : Int16.size = 2 * 2 ^ 15 := rfl
      apply Int.bmod_eq_of_le_mul_two
      · omega
      · omega
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply Int16.toInt_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := Int16.toInt_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toInt16?_eq_none_iff (n : AzNat) : n.toInt16? = none ↔ 2 ^ (15) ≤ n.toNat := by
  unfold toInt16?
  by_cases h : n.size ≤ 15
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toInt8?_eq_some_iff (n : AzNat) (x : Int8) :
    n.toInt8? = some x ↔ (n.toNat : ℤ) = x.toInt := by
  unfold toInt8?
  by_cases h : n.size ≤ 7
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toInt8).toInt = n.toNat := by
      rw [toInt8_toNat]
      simp only [Nat.toUInt8_eq, UInt8.toInt8_ofNat', Int8.toInt_ofNat']
      have hsz : Int8.size = 2 * 2 ^ 7 := rfl
      apply Int.bmod_eq_of_le_mul_two
      · omega
      · omega
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply Int8.toInt_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := Int8.toInt_lt x
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toInt8?_eq_none_iff (n : AzNat) : n.toInt8? = none ↔ 2 ^ (7) ≤ n.toNat := by
  unfold toInt8?
  by_cases h : n.size ≤ 7
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem toISize?_eq_some_iff (n : AzNat) (x : ISize) :
    n.toISize? = some x ↔ (n.toNat : ℤ) = x.toInt := by
  unfold toISize?
  by_cases h : n.size ≤ System.Platform.numBits - 1
  · rw [ite_eq_left h, Option.some_inj]
    have hlt := (size_le_iff_lt_two_pow n _).mp h
    have hv : (n.toISize).toInt = n.toNat := by
      rw [toISize_toNat]
      simp only [Nat.toUSize_eq, USize.toISize_ofNat', ISize.toInt_ofNat']
      have hsz : ISize.size = 2 * 2 ^ (System.Platform.numBits - 1) := by
        rcases System.Platform.numBits_eq with h' | h' <;> rw [ISize.size, h'] <;> rfl
      apply Int.bmod_eq_of_le_mul_two
      · omega
      · omega
    constructor
    · intro h'
      rw [← h', hv]
    · intro h'
      apply ISize.toInt_inj.mp
      rw [hv, h']
  · rw [ite_eq_right h]
    have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    have hx := ISize.toInt_lt_two_pow_numBits x
    have hc : ((2 ^ (System.Platform.numBits - 1) : ℕ) : ℤ)
        = 2 ^ (System.Platform.numBits - 1) := by
      push_cast
      rfl
    constructor
    · intro h'; cases h'
    · intro h'; omega

theorem toISize?_eq_none_iff (n : AzNat) :
    n.toISize? = none ↔ 2 ^ (System.Platform.numBits - 1) ≤ n.toNat := by
  unfold toISize?
  by_cases h : n.size ≤ System.Platform.numBits - 1
  · rw [ite_eq_left h]
    have := (size_le_iff_lt_two_pow n _).mp h
    exact ⟨fun h' => (by cases h'), fun h' => by omega⟩
  · rw [ite_eq_right h]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-! ### Saturating, overflowing and convertibility tests -/

/-- The wrapping conversion to `UInt64` reduces modulo `2^(64)`. -/
theorem toNat_toUInt64_eq_mod (n : AzNat) : (n.toUInt64).toNat = n.toNat % 2 ^ (64) := by
  rw [toUInt64_toNat, Nat.toUInt64_eq, UInt64.toNat_ofNat']

theorem toUInt64Saturating_toNat (n : AzNat) :
    (n.toUInt64Saturating).toNat = min n.toNat (2 ^ (64) - 1) := by
  unfold toUInt64Saturating
  have hp := Nat.one_le_two_pow (n := 64)
  by_cases h : n.size ≤ 64
  · rw [ite_eq_left h, toNat_toUInt64_eq_mod,
      Nat.mod_eq_of_lt ((size_le_iff_lt_two_pow n _).mp h)]
    have := (size_le_iff_lt_two_pow n _).mp h
    omega
  · rw [ite_eq_right h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    omega

theorem toUInt64Overflowing_fst (n : AzNat) : (n.toUInt64Overflowing).1 = n.toUInt64 := rfl

theorem toUInt64Overflowing_snd (n : AzNat) :
    (n.toUInt64Overflowing).2 = true ↔ 2 ^ (64) ≤ n.toNat := by
  unfold toUInt64Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToUInt64_iff (n : AzNat) :
    n.convertibleToUInt64 = true ↔ n.toNat < 2 ^ (64) := by
  unfold convertibleToUInt64
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToUInt64_eq_isSome (n : AzNat) :
    n.convertibleToUInt64 = (n.toUInt64?).isSome := by
  unfold convertibleToUInt64 toUInt64?
  by_cases h : n.size ≤ 64
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `UInt32` reduces modulo `2^(32)`. -/
theorem toNat_toUInt32_eq_mod (n : AzNat) : (n.toUInt32).toNat = n.toNat % 2 ^ (32) := by
  rw [toUInt32_toNat, Nat.toUInt32_eq, UInt32.toNat_ofNat']

theorem toUInt32Saturating_toNat (n : AzNat) :
    (n.toUInt32Saturating).toNat = min n.toNat (2 ^ (32) - 1) := by
  unfold toUInt32Saturating
  have hp := Nat.one_le_two_pow (n := 32)
  by_cases h : n.size ≤ 32
  · rw [ite_eq_left h, toNat_toUInt32_eq_mod,
      Nat.mod_eq_of_lt ((size_le_iff_lt_two_pow n _).mp h)]
    have := (size_le_iff_lt_two_pow n _).mp h
    omega
  · rw [ite_eq_right h, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    omega

theorem toUInt32Overflowing_fst (n : AzNat) : (n.toUInt32Overflowing).1 = n.toUInt32 := rfl

theorem toUInt32Overflowing_snd (n : AzNat) :
    (n.toUInt32Overflowing).2 = true ↔ 2 ^ (32) ≤ n.toNat := by
  unfold toUInt32Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToUInt32_iff (n : AzNat) :
    n.convertibleToUInt32 = true ↔ n.toNat < 2 ^ (32) := by
  unfold convertibleToUInt32
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToUInt32_eq_isSome (n : AzNat) :
    n.convertibleToUInt32 = (n.toUInt32?).isSome := by
  unfold convertibleToUInt32 toUInt32?
  by_cases h : n.size ≤ 32
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `UInt16` reduces modulo `2^(16)`. -/
theorem toNat_toUInt16_eq_mod (n : AzNat) : (n.toUInt16).toNat = n.toNat % 2 ^ (16) := by
  rw [toUInt16_toNat, Nat.toUInt16_eq, UInt16.toNat_ofNat']

theorem toUInt16Saturating_toNat (n : AzNat) :
    (n.toUInt16Saturating).toNat = min n.toNat (2 ^ (16) - 1) := by
  unfold toUInt16Saturating
  have hp := Nat.one_le_two_pow (n := 16)
  by_cases h : n.size ≤ 16
  · rw [ite_eq_left h, toNat_toUInt16_eq_mod,
      Nat.mod_eq_of_lt ((size_le_iff_lt_two_pow n _).mp h)]
    have := (size_le_iff_lt_two_pow n _).mp h
    omega
  · rw [ite_eq_right h, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    omega

theorem toUInt16Overflowing_fst (n : AzNat) : (n.toUInt16Overflowing).1 = n.toUInt16 := rfl

theorem toUInt16Overflowing_snd (n : AzNat) :
    (n.toUInt16Overflowing).2 = true ↔ 2 ^ (16) ≤ n.toNat := by
  unfold toUInt16Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToUInt16_iff (n : AzNat) :
    n.convertibleToUInt16 = true ↔ n.toNat < 2 ^ (16) := by
  unfold convertibleToUInt16
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToUInt16_eq_isSome (n : AzNat) :
    n.convertibleToUInt16 = (n.toUInt16?).isSome := by
  unfold convertibleToUInt16 toUInt16?
  by_cases h : n.size ≤ 16
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `UInt8` reduces modulo `2^(8)`. -/
theorem toNat_toUInt8_eq_mod (n : AzNat) : (n.toUInt8).toNat = n.toNat % 2 ^ (8) := by
  rw [toUInt8_toNat, Nat.toUInt8_eq, UInt8.toNat_ofNat']

theorem toUInt8Saturating_toNat (n : AzNat) :
    (n.toUInt8Saturating).toNat = min n.toNat (2 ^ (8) - 1) := by
  unfold toUInt8Saturating
  have hp := Nat.one_le_two_pow (n := 8)
  by_cases h : n.size ≤ 8
  · rw [ite_eq_left h, toNat_toUInt8_eq_mod,
      Nat.mod_eq_of_lt ((size_le_iff_lt_two_pow n _).mp h)]
    have := (size_le_iff_lt_two_pow n _).mp h
    omega
  · rw [ite_eq_right h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    omega

theorem toUInt8Overflowing_fst (n : AzNat) : (n.toUInt8Overflowing).1 = n.toUInt8 := rfl

theorem toUInt8Overflowing_snd (n : AzNat) :
    (n.toUInt8Overflowing).2 = true ↔ 2 ^ (8) ≤ n.toNat := by
  unfold toUInt8Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToUInt8_iff (n : AzNat) :
    n.convertibleToUInt8 = true ↔ n.toNat < 2 ^ (8) := by
  unfold convertibleToUInt8
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToUInt8_eq_isSome (n : AzNat) : n.convertibleToUInt8 = (n.toUInt8?).isSome := by
  unfold convertibleToUInt8 toUInt8?
  by_cases h : n.size ≤ 8
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `USize` reduces modulo `2^(System.Platform.numBits)`. -/
theorem toNat_toUSize_eq_mod (n : AzNat) :
    (n.toUSize).toNat = n.toNat % 2 ^ (System.Platform.numBits) := by
  rw [toUSize_toNat, Nat.toUSize_eq, USize.toNat_ofNat']

theorem toUSizeSaturating_toNat (n : AzNat) :
    (n.toUSizeSaturating).toNat = min n.toNat (2 ^ (System.Platform.numBits) - 1) := by
  unfold toUSizeSaturating
  have hp := Nat.one_le_two_pow (n := System.Platform.numBits)
  by_cases h : n.size ≤ System.Platform.numBits
  · rw [ite_eq_left h, toNat_toUSize_eq_mod,
      Nat.mod_eq_of_lt ((size_le_iff_lt_two_pow n _).mp h)]
    have := (size_le_iff_lt_two_pow n _).mp h
    omega
  · rw [ite_eq_right h, USize.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have := mt (size_le_iff_lt_two_pow n _).mpr h
    omega

theorem toUSizeOverflowing_fst (n : AzNat) : (n.toUSizeOverflowing).1 = n.toUSize := rfl

theorem toUSizeOverflowing_snd (n : AzNat) :
    (n.toUSizeOverflowing).2 = true ↔ 2 ^ (System.Platform.numBits) ≤ n.toNat := by
  unfold toUSizeOverflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToUSize_iff (n : AzNat) :
    n.convertibleToUSize = true ↔ n.toNat < 2 ^ (System.Platform.numBits) := by
  unfold convertibleToUSize
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToUSize_eq_isSome (n : AzNat) : n.convertibleToUSize = (n.toUSize?).isSome := by
  unfold convertibleToUSize toUSize?
  by_cases h : n.size ≤ System.Platform.numBits
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `Int64` reduces symmetrically modulo `2^(w)`. -/
theorem toInt_toInt64_eq_bmod (n : AzNat) : (n.toInt64).toInt = (n.toNat : ℤ).bmod Int64.size := by
  rw [toInt64_toNat]
  simp only [Nat.toUInt64_eq, UInt64.toInt64_ofNat', Int64.toInt_ofNat']

theorem toInt_toInt64_of_toNat_lt (n : AzNat) (h : n.toNat < 2 ^ (63)) :
    (n.toInt64).toInt = n.toNat := by
  rw [toInt_toInt64_eq_bmod]
  have hsz : Int64.size = 2 * 2 ^ (63) := rfl
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt_Int64_ofNat_max : (Int64.ofNat (2 ^ (63) - 1)).toInt = ((2 ^ (63) - 1 : ℕ) : ℤ) := by
  rw [Int64.toInt_ofNat']
  have hsz : Int64.size = 2 * 2 ^ (63) := rfl
  have hp := Nat.one_le_two_pow (n := 63)
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt64Saturating_toInt (n : AzNat) :
    (n.toInt64Saturating).toInt = ((min n.toNat (2 ^ (63) - 1) : ℕ) : ℤ) := by
  unfold toInt64Saturating
  have hp := Nat.one_le_two_pow (n := 63)
  by_cases h : n.size ≤ 63
  · have hlt := (size_le_iff_lt_two_pow n _).mp h
    rw [ite_eq_left h, toInt_toInt64_of_toNat_lt n hlt, Nat.min_eq_left (by omega)]
  · have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    rw [ite_eq_right h, toInt_Int64_ofNat_max, Nat.min_eq_right (by omega)]

theorem toInt64Overflowing_fst (n : AzNat) : (n.toInt64Overflowing).1 = n.toInt64 := rfl

theorem toInt64Overflowing_snd (n : AzNat) :
    (n.toInt64Overflowing).2 = true ↔ 2 ^ (63) ≤ n.toNat := by
  unfold toInt64Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToInt64_iff (n : AzNat) :
    n.convertibleToInt64 = true ↔ n.toNat < 2 ^ (63) := by
  unfold convertibleToInt64
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToInt64_eq_isSome (n : AzNat) : n.convertibleToInt64 = (n.toInt64?).isSome := by
  unfold convertibleToInt64 toInt64?
  by_cases h : n.size ≤ 63
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `Int32` reduces symmetrically modulo `2^(w)`. -/
theorem toInt_toInt32_eq_bmod (n : AzNat) : (n.toInt32).toInt = (n.toNat : ℤ).bmod Int32.size := by
  rw [toInt32_toNat]
  simp only [Nat.toUInt32_eq, UInt32.toInt32_ofNat', Int32.toInt_ofNat']

theorem toInt_toInt32_of_toNat_lt (n : AzNat) (h : n.toNat < 2 ^ (31)) :
    (n.toInt32).toInt = n.toNat := by
  rw [toInt_toInt32_eq_bmod]
  have hsz : Int32.size = 2 * 2 ^ (31) := rfl
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt_Int32_ofNat_max : (Int32.ofNat (2 ^ (31) - 1)).toInt = ((2 ^ (31) - 1 : ℕ) : ℤ) := by
  rw [Int32.toInt_ofNat']
  have hsz : Int32.size = 2 * 2 ^ (31) := rfl
  have hp := Nat.one_le_two_pow (n := 31)
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt32Saturating_toInt (n : AzNat) :
    (n.toInt32Saturating).toInt = ((min n.toNat (2 ^ (31) - 1) : ℕ) : ℤ) := by
  unfold toInt32Saturating
  have hp := Nat.one_le_two_pow (n := 31)
  by_cases h : n.size ≤ 31
  · have hlt := (size_le_iff_lt_two_pow n _).mp h
    rw [ite_eq_left h, toInt_toInt32_of_toNat_lt n hlt, Nat.min_eq_left (by omega)]
  · have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    rw [ite_eq_right h, toInt_Int32_ofNat_max, Nat.min_eq_right (by omega)]

theorem toInt32Overflowing_fst (n : AzNat) : (n.toInt32Overflowing).1 = n.toInt32 := rfl

theorem toInt32Overflowing_snd (n : AzNat) :
    (n.toInt32Overflowing).2 = true ↔ 2 ^ (31) ≤ n.toNat := by
  unfold toInt32Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToInt32_iff (n : AzNat) :
    n.convertibleToInt32 = true ↔ n.toNat < 2 ^ (31) := by
  unfold convertibleToInt32
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToInt32_eq_isSome (n : AzNat) : n.convertibleToInt32 = (n.toInt32?).isSome := by
  unfold convertibleToInt32 toInt32?
  by_cases h : n.size ≤ 31
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `Int16` reduces symmetrically modulo `2^(w)`. -/
theorem toInt_toInt16_eq_bmod (n : AzNat) : (n.toInt16).toInt = (n.toNat : ℤ).bmod Int16.size := by
  rw [toInt16_toNat]
  simp only [Nat.toUInt16_eq, UInt16.toInt16_ofNat', Int16.toInt_ofNat']

theorem toInt_toInt16_of_toNat_lt (n : AzNat) (h : n.toNat < 2 ^ (15)) :
    (n.toInt16).toInt = n.toNat := by
  rw [toInt_toInt16_eq_bmod]
  have hsz : Int16.size = 2 * 2 ^ (15) := rfl
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt_Int16_ofNat_max : (Int16.ofNat (2 ^ (15) - 1)).toInt = ((2 ^ (15) - 1 : ℕ) : ℤ) := by
  rw [Int16.toInt_ofNat']
  have hsz : Int16.size = 2 * 2 ^ (15) := rfl
  have hp := Nat.one_le_two_pow (n := 15)
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt16Saturating_toInt (n : AzNat) :
    (n.toInt16Saturating).toInt = ((min n.toNat (2 ^ (15) - 1) : ℕ) : ℤ) := by
  unfold toInt16Saturating
  have hp := Nat.one_le_two_pow (n := 15)
  by_cases h : n.size ≤ 15
  · have hlt := (size_le_iff_lt_two_pow n _).mp h
    rw [ite_eq_left h, toInt_toInt16_of_toNat_lt n hlt, Nat.min_eq_left (by omega)]
  · have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    rw [ite_eq_right h, toInt_Int16_ofNat_max, Nat.min_eq_right (by omega)]

theorem toInt16Overflowing_fst (n : AzNat) : (n.toInt16Overflowing).1 = n.toInt16 := rfl

theorem toInt16Overflowing_snd (n : AzNat) :
    (n.toInt16Overflowing).2 = true ↔ 2 ^ (15) ≤ n.toNat := by
  unfold toInt16Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToInt16_iff (n : AzNat) :
    n.convertibleToInt16 = true ↔ n.toNat < 2 ^ (15) := by
  unfold convertibleToInt16
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToInt16_eq_isSome (n : AzNat) : n.convertibleToInt16 = (n.toInt16?).isSome := by
  unfold convertibleToInt16 toInt16?
  by_cases h : n.size ≤ 15
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `Int8` reduces symmetrically modulo `2^(w)`. -/
theorem toInt_toInt8_eq_bmod (n : AzNat) : (n.toInt8).toInt = (n.toNat : ℤ).bmod Int8.size := by
  rw [toInt8_toNat]
  simp only [Nat.toUInt8_eq, UInt8.toInt8_ofNat', Int8.toInt_ofNat']

theorem toInt_toInt8_of_toNat_lt (n : AzNat) (h : n.toNat < 2 ^ (7)) :
    (n.toInt8).toInt = n.toNat := by
  rw [toInt_toInt8_eq_bmod]
  have hsz : Int8.size = 2 * 2 ^ (7) := rfl
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt_Int8_ofNat_max : (Int8.ofNat (2 ^ (7) - 1)).toInt = ((2 ^ (7) - 1 : ℕ) : ℤ) := by
  rw [Int8.toInt_ofNat']
  have hsz : Int8.size = 2 * 2 ^ (7) := rfl
  have hp := Nat.one_le_two_pow (n := 7)
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt8Saturating_toInt (n : AzNat) :
    (n.toInt8Saturating).toInt = ((min n.toNat (2 ^ (7) - 1) : ℕ) : ℤ) := by
  unfold toInt8Saturating
  have hp := Nat.one_le_two_pow (n := 7)
  by_cases h : n.size ≤ 7
  · have hlt := (size_le_iff_lt_two_pow n _).mp h
    rw [ite_eq_left h, toInt_toInt8_of_toNat_lt n hlt, Nat.min_eq_left (by omega)]
  · have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    rw [ite_eq_right h, toInt_Int8_ofNat_max, Nat.min_eq_right (by omega)]

theorem toInt8Overflowing_fst (n : AzNat) : (n.toInt8Overflowing).1 = n.toInt8 := rfl

theorem toInt8Overflowing_snd (n : AzNat) :
    (n.toInt8Overflowing).2 = true ↔ 2 ^ (7) ≤ n.toNat := by
  unfold toInt8Overflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToInt8_iff (n : AzNat) :
    n.convertibleToInt8 = true ↔ n.toNat < 2 ^ (7) := by
  unfold convertibleToInt8
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToInt8_eq_isSome (n : AzNat) : n.convertibleToInt8 = (n.toInt8?).isSome := by
  unfold convertibleToInt8 toInt8?
  by_cases h : n.size ≤ 7
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- The wrapping conversion to `ISize` reduces symmetrically modulo `2^(w)`. -/
theorem toInt_toISize_eq_bmod (n : AzNat) : (n.toISize).toInt = (n.toNat : ℤ).bmod ISize.size := by
  rw [toISize_toNat]
  simp only [Nat.toUSize_eq, USize.toISize_ofNat', ISize.toInt_ofNat']

theorem toInt_toISize_of_toNat_lt (n : AzNat) (h : n.toNat < 2 ^ (System.Platform.numBits - 1)) :
    (n.toISize).toInt = n.toNat := by
  rw [toInt_toISize_eq_bmod]
  have hsz : ISize.size = 2 * 2 ^ (System.Platform.numBits - 1) := by
    rcases System.Platform.numBits_eq with h' | h' <;> rw [ISize.size, h'] <;> rfl
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toInt_ISize_ofNat_max :
    (ISize.ofNat (2 ^ (System.Platform.numBits - 1) - 1)).toInt
      = ((2 ^ (System.Platform.numBits - 1) - 1 : ℕ) : ℤ) := by
  rw [ISize.toInt_ofNat']
  have hsz : ISize.size = 2 * 2 ^ (System.Platform.numBits - 1) := by
    rcases System.Platform.numBits_eq with h' | h' <;> rw [ISize.size, h'] <;> rfl
  have hp := Nat.one_le_two_pow (n := System.Platform.numBits - 1)
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem toISizeSaturating_toInt (n : AzNat) :
    (n.toISizeSaturating).toInt
      = ((min n.toNat (2 ^ (System.Platform.numBits - 1) - 1) : ℕ) : ℤ) := by
  unfold toISizeSaturating
  have hp := Nat.one_le_two_pow (n := System.Platform.numBits - 1)
  by_cases h : n.size ≤ System.Platform.numBits - 1
  · have hlt := (size_le_iff_lt_two_pow n _).mp h
    rw [ite_eq_left h, toInt_toISize_of_toNat_lt n hlt, Nat.min_eq_left (by omega)]
  · have hge := mt (size_le_iff_lt_two_pow n _).mpr h
    rw [ite_eq_right h, toInt_ISize_ofNat_max, Nat.min_eq_right (by omega)]

theorem toISizeOverflowing_fst (n : AzNat) : (n.toISizeOverflowing).1 = n.toISize := rfl

theorem toISizeOverflowing_snd (n : AzNat) :
    (n.toISizeOverflowing).2 = true ↔ 2 ^ (System.Platform.numBits - 1) ≤ n.toNat := by
  unfold toISizeOverflowing
  rw [Bool.not_eq_true', decide_eq_false_iff_not, size_le_iff_lt_two_pow, Nat.not_lt]

theorem convertibleToISize_iff (n : AzNat) :
    n.convertibleToISize = true ↔ n.toNat < 2 ^ (System.Platform.numBits - 1) := by
  unfold convertibleToISize
  rw [decide_eq_true_iff, size_le_iff_lt_two_pow]

theorem convertibleToISize_eq_isSome (n : AzNat) : n.convertibleToISize = (n.toISize?).isSome := by
  unfold convertibleToISize toISize?
  by_cases h : n.size ≤ System.Platform.numBits - 1
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

end Azurite.AzNat

/-- `Bool.toAzNat` is `Bool.toNat`. -/
@[simp] theorem Bool.toNat_toAzNat (b : Bool) : Azurite.AzNat.toNat b.toAzNat = b.toNat := by
  cases b
  · exact Azurite.AzNat.toNat_zero
  · exact Azurite.AzNat.toNat_one
