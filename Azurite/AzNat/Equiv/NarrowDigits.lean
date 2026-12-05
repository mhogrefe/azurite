/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.NarrowDigits
public import Azurite.AzNat.Equiv.LimbDigits
public import Azurite.AzNat.Equiv.OfLimbDigits
public import Azurite.AzNat.Equiv.LimbDigitsPow2
public import Azurite.AzNat.Equiv.OfLimbDigitsPow2
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

/-!
# Correctness of the narrow-word digit conversions

Each function agrees with `Nat.digits` / `Nat.ofDigits`, and the two directions are inverse.
-/

namespace Azurite.AzNat

/-- Narrowing the entries of a `UInt64` array is exact when every entry is below the bound. -/
theorem map_narrow {α : Type} (A : Array UInt64) (f : UInt64 → α) (g : α → ℕ) (B : ℕ)
    (hfg : ∀ x : UInt64, x.toNat < B → g (f x) = x.toNat)
    (hA : ∀ y ∈ A.toList.map UInt64.toNat, y < B) :
    (A.map f).toList.map g = A.toList.map UInt64.toNat := by
  rw [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact hfg x (hA _ (List.mem_map_of_mem hx))

theorem two_pow_le_two_pow {k w : ℕ} (h : k ≤ w) : 2 ^ k ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by norm_num) h

theorem numBits_le_64 : System.Platform.numBits ≤ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> omega

/-! ### `UInt32` digits -/

private theorem narrow_UInt32 (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    x.toUInt32.toNat = x.toNat := by
  rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hx]

private theorem widen_map_UInt32 (ds : Array UInt32) :
    (ds.map UInt32.toUInt64).toList.map UInt64.toNat = ds.toList.map UInt32.toNat := by
  rw [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro x _
  exact UInt32.toNat_toUInt64 x

/-- **Correctness of `digitsUInt32`.** For `2 ≤ b`, the digits are `Nat.digits b n`. -/
theorem digitsUInt32_eq (b : UInt32) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (n.digitsUInt32 b).toList.map UInt32.toNat = Nat.digits b.toNat n.toNat := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [UInt32.toNat_toUInt64]
  have h := limbDigits_eq b.toUInt64 hb' n
  rw [UInt32.toNat_toUInt64] at h
  rw [digitsUInt32, map_narrow _ _ _ (2 ^ 32) narrow_UInt32, h]
  intro y hy
  rw [h] at hy
  exact lt_trans (Nat.digits_lt_base (by omega) hy) (UInt32.toNat_lt b)

/-- **Correctness of `ofDigitsUInt32`.** For `2 ≤ b` and every digit `< b`, the value is
`Nat.ofDigits b digits`. -/
theorem toNat_ofDigitsUInt32 (b : UInt32) (hb : 2 ≤ b.toNat) (digits : Array UInt32)
    (hd : ∀ x ∈ digits.toList.map UInt32.toNat, x < b.toNat) :
    (AzNat.ofDigitsUInt32 b digits).toNat =
      Nat.ofDigits b.toNat (digits.toList.map UInt32.toNat) := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [UInt32.toNat_toUInt64]
  have hd' : ∀ x ∈ (digits.map UInt32.toUInt64).toList.map UInt64.toNat,
      x < b.toUInt64.toNat := by
    rw [widen_map_UInt32, UInt32.toNat_toUInt64]; exact hd
  rw [ofDigitsUInt32, toNat_ofLimbDigits _ hb' _ hd', widen_map_UInt32, UInt32.toNat_toUInt64]

/-- **Round trip.** For `2 ≤ b`, rebuilding `n` from its `UInt32` digits gives `n`. -/
theorem ofDigitsUInt32_digitsUInt32 (b : UInt32) (hb : 2 ≤ b.toNat) (n : AzNat) :
    AzNat.ofDigitsUInt32 b (n.digitsUInt32 b) = n := by
  apply toNat_injective
  rw [toNat_ofDigitsUInt32 b hb, digitsUInt32_eq b hb, Nat.ofDigits_digits]
  intro x hx
  rw [digitsUInt32_eq b hb] at hx
  exact Nat.digits_lt_base (by omega) hx

/-- **Correctness of `digitsPow2UInt32`.** For `1 ≤ k ≤ 32`, the digits are
`Nat.digits (2^k) n`. -/
theorem digitsPow2UInt32_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 32)
    (n : AzNat) :
    (n.digitsPow2UInt32 k).toList.map UInt32.toNat = Nat.digits (2 ^ k) n.toNat := by
  have h := limbDigitsPow2_eq k hk (by omega) n
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [digitsPow2UInt32, ite_eq_left hkw, map_narrow _ _ _ (2 ^ 32) narrow_UInt32, h]
  intro y hy
  rw [h] at hy
  exact lt_of_lt_of_le (Nat.digits_lt_base h2k hy) (two_pow_le_two_pow hkw)

/-- **Correctness of `ofDigitsPow2UInt32`.** For `1 ≤ k ≤ 32` and every digit
`< 2^k`, the value is `Nat.ofDigits (2^k) digits`. -/
theorem toNat_ofDigitsPow2UInt32 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 32)
    (digits : Array UInt32) (hd : ∀ x ∈ digits.toList.map UInt32.toNat, x < 2 ^ k) :
    (AzNat.ofDigitsPow2UInt32 k digits).toNat =
      Nat.ofDigits (2 ^ k) (digits.toList.map UInt32.toNat) := by
  have hd' : ∀ x ∈ (digits.map UInt32.toUInt64).toList.map UInt64.toNat, x < 2 ^ k := by
    rw [widen_map_UInt32]; exact hd
  rw [ofDigitsPow2UInt32, ite_eq_left hkw, toNat_ofLimbDigitsPow2 k hk (by omega) _ hd',
    widen_map_UInt32]

/-- **Round trip.** For `1 ≤ k ≤ 32`, rebuilding `n` from its base-`2^k` `UInt32`
digits gives `n`. -/
theorem ofDigitsPow2UInt32_digitsPow2UInt32 (k : ℕ) (hk : 1 ≤ k)
    (hkw : k ≤ 32) (n : AzNat) :
    AzNat.ofDigitsPow2UInt32 k (n.digitsPow2UInt32 k) = n := by
  apply toNat_injective
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [toNat_ofDigitsPow2UInt32 k hk hkw, digitsPow2UInt32_eq k hk hkw, Nat.ofDigits_digits]
  intro x hx
  rw [digitsPow2UInt32_eq k hk hkw] at hx
  exact Nat.digits_lt_base h2k hx

/-! ### `UInt16` digits -/

private theorem narrow_UInt16 (x : UInt64) (hx : x.toNat < 2 ^ 16) :
    x.toUInt16.toNat = x.toNat := by
  rw [UInt64.toNat_toUInt16, Nat.mod_eq_of_lt hx]

private theorem widen_map_UInt16 (ds : Array UInt16) :
    (ds.map UInt16.toUInt64).toList.map UInt64.toNat = ds.toList.map UInt16.toNat := by
  rw [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro x _
  exact UInt16.toNat_toUInt64 x

/-- **Correctness of `digitsUInt16`.** For `2 ≤ b`, the digits are `Nat.digits b n`. -/
theorem digitsUInt16_eq (b : UInt16) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (n.digitsUInt16 b).toList.map UInt16.toNat = Nat.digits b.toNat n.toNat := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [UInt16.toNat_toUInt64]
  have h := limbDigits_eq b.toUInt64 hb' n
  rw [UInt16.toNat_toUInt64] at h
  rw [digitsUInt16, map_narrow _ _ _ (2 ^ 16) narrow_UInt16, h]
  intro y hy
  rw [h] at hy
  exact lt_trans (Nat.digits_lt_base (by omega) hy) (UInt16.toNat_lt b)

/-- **Correctness of `ofDigitsUInt16`.** For `2 ≤ b` and every digit `< b`, the value is
`Nat.ofDigits b digits`. -/
theorem toNat_ofDigitsUInt16 (b : UInt16) (hb : 2 ≤ b.toNat) (digits : Array UInt16)
    (hd : ∀ x ∈ digits.toList.map UInt16.toNat, x < b.toNat) :
    (AzNat.ofDigitsUInt16 b digits).toNat =
      Nat.ofDigits b.toNat (digits.toList.map UInt16.toNat) := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [UInt16.toNat_toUInt64]
  have hd' : ∀ x ∈ (digits.map UInt16.toUInt64).toList.map UInt64.toNat,
      x < b.toUInt64.toNat := by
    rw [widen_map_UInt16, UInt16.toNat_toUInt64]; exact hd
  rw [ofDigitsUInt16, toNat_ofLimbDigits _ hb' _ hd', widen_map_UInt16, UInt16.toNat_toUInt64]

/-- **Round trip.** For `2 ≤ b`, rebuilding `n` from its `UInt16` digits gives `n`. -/
theorem ofDigitsUInt16_digitsUInt16 (b : UInt16) (hb : 2 ≤ b.toNat) (n : AzNat) :
    AzNat.ofDigitsUInt16 b (n.digitsUInt16 b) = n := by
  apply toNat_injective
  rw [toNat_ofDigitsUInt16 b hb, digitsUInt16_eq b hb, Nat.ofDigits_digits]
  intro x hx
  rw [digitsUInt16_eq b hb] at hx
  exact Nat.digits_lt_base (by omega) hx

/-- **Correctness of `digitsPow2UInt16`.** For `1 ≤ k ≤ 16`, the digits are
`Nat.digits (2^k) n`. -/
theorem digitsPow2UInt16_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 16)
    (n : AzNat) :
    (n.digitsPow2UInt16 k).toList.map UInt16.toNat = Nat.digits (2 ^ k) n.toNat := by
  have h := limbDigitsPow2_eq k hk (by omega) n
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [digitsPow2UInt16, ite_eq_left hkw, map_narrow _ _ _ (2 ^ 16) narrow_UInt16, h]
  intro y hy
  rw [h] at hy
  exact lt_of_lt_of_le (Nat.digits_lt_base h2k hy) (two_pow_le_two_pow hkw)

/-- **Correctness of `ofDigitsPow2UInt16`.** For `1 ≤ k ≤ 16` and every digit
`< 2^k`, the value is `Nat.ofDigits (2^k) digits`. -/
theorem toNat_ofDigitsPow2UInt16 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 16)
    (digits : Array UInt16) (hd : ∀ x ∈ digits.toList.map UInt16.toNat, x < 2 ^ k) :
    (AzNat.ofDigitsPow2UInt16 k digits).toNat =
      Nat.ofDigits (2 ^ k) (digits.toList.map UInt16.toNat) := by
  have hd' : ∀ x ∈ (digits.map UInt16.toUInt64).toList.map UInt64.toNat, x < 2 ^ k := by
    rw [widen_map_UInt16]; exact hd
  rw [ofDigitsPow2UInt16, ite_eq_left hkw, toNat_ofLimbDigitsPow2 k hk (by omega) _ hd',
    widen_map_UInt16]

/-- **Round trip.** For `1 ≤ k ≤ 16`, rebuilding `n` from its base-`2^k` `UInt16`
digits gives `n`. -/
theorem ofDigitsPow2UInt16_digitsPow2UInt16 (k : ℕ) (hk : 1 ≤ k)
    (hkw : k ≤ 16) (n : AzNat) :
    AzNat.ofDigitsPow2UInt16 k (n.digitsPow2UInt16 k) = n := by
  apply toNat_injective
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [toNat_ofDigitsPow2UInt16 k hk hkw, digitsPow2UInt16_eq k hk hkw, Nat.ofDigits_digits]
  intro x hx
  rw [digitsPow2UInt16_eq k hk hkw] at hx
  exact Nat.digits_lt_base h2k hx

/-! ### `UInt8` digits -/

private theorem narrow_UInt8 (x : UInt64) (hx : x.toNat < 2 ^ 8) :
    x.toUInt8.toNat = x.toNat := by
  rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hx]

private theorem widen_map_UInt8 (ds : Array UInt8) :
    (ds.map UInt8.toUInt64).toList.map UInt64.toNat = ds.toList.map UInt8.toNat := by
  rw [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro x _
  exact UInt8.toNat_toUInt64 x

/-- **Correctness of `digitsUInt8`.** For `2 ≤ b`, the digits are `Nat.digits b n`. -/
theorem digitsUInt8_eq (b : UInt8) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (n.digitsUInt8 b).toList.map UInt8.toNat = Nat.digits b.toNat n.toNat := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [UInt8.toNat_toUInt64]
  have h := limbDigits_eq b.toUInt64 hb' n
  rw [UInt8.toNat_toUInt64] at h
  rw [digitsUInt8, map_narrow _ _ _ (2 ^ 8) narrow_UInt8, h]
  intro y hy
  rw [h] at hy
  exact lt_trans (Nat.digits_lt_base (by omega) hy) (UInt8.toNat_lt b)

/-- **Correctness of `ofDigitsUInt8`.** For `2 ≤ b` and every digit `< b`, the value is
`Nat.ofDigits b digits`. -/
theorem toNat_ofDigitsUInt8 (b : UInt8) (hb : 2 ≤ b.toNat) (digits : Array UInt8)
    (hd : ∀ x ∈ digits.toList.map UInt8.toNat, x < b.toNat) :
    (AzNat.ofDigitsUInt8 b digits).toNat =
      Nat.ofDigits b.toNat (digits.toList.map UInt8.toNat) := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [UInt8.toNat_toUInt64]
  have hd' : ∀ x ∈ (digits.map UInt8.toUInt64).toList.map UInt64.toNat,
      x < b.toUInt64.toNat := by
    rw [widen_map_UInt8, UInt8.toNat_toUInt64]; exact hd
  rw [ofDigitsUInt8, toNat_ofLimbDigits _ hb' _ hd', widen_map_UInt8, UInt8.toNat_toUInt64]

/-- **Round trip.** For `2 ≤ b`, rebuilding `n` from its `UInt8` digits gives `n`. -/
theorem ofDigitsUInt8_digitsUInt8 (b : UInt8) (hb : 2 ≤ b.toNat) (n : AzNat) :
    AzNat.ofDigitsUInt8 b (n.digitsUInt8 b) = n := by
  apply toNat_injective
  rw [toNat_ofDigitsUInt8 b hb, digitsUInt8_eq b hb, Nat.ofDigits_digits]
  intro x hx
  rw [digitsUInt8_eq b hb] at hx
  exact Nat.digits_lt_base (by omega) hx

/-- **Correctness of `digitsPow2UInt8`.** For `1 ≤ k ≤ 8`, the digits are
`Nat.digits (2^k) n`. -/
theorem digitsPow2UInt8_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 8)
    (n : AzNat) :
    (n.digitsPow2UInt8 k).toList.map UInt8.toNat = Nat.digits (2 ^ k) n.toNat := by
  have h := limbDigitsPow2_eq k hk (by omega) n
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [digitsPow2UInt8, ite_eq_left hkw, map_narrow _ _ _ (2 ^ 8) narrow_UInt8, h]
  intro y hy
  rw [h] at hy
  exact lt_of_lt_of_le (Nat.digits_lt_base h2k hy) (two_pow_le_two_pow hkw)

/-- **Correctness of `ofDigitsPow2UInt8`.** For `1 ≤ k ≤ 8` and every digit
`< 2^k`, the value is `Nat.ofDigits (2^k) digits`. -/
theorem toNat_ofDigitsPow2UInt8 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 8)
    (digits : Array UInt8) (hd : ∀ x ∈ digits.toList.map UInt8.toNat, x < 2 ^ k) :
    (AzNat.ofDigitsPow2UInt8 k digits).toNat =
      Nat.ofDigits (2 ^ k) (digits.toList.map UInt8.toNat) := by
  have hd' : ∀ x ∈ (digits.map UInt8.toUInt64).toList.map UInt64.toNat, x < 2 ^ k := by
    rw [widen_map_UInt8]; exact hd
  rw [ofDigitsPow2UInt8, ite_eq_left hkw, toNat_ofLimbDigitsPow2 k hk (by omega) _ hd',
    widen_map_UInt8]

/-- **Round trip.** For `1 ≤ k ≤ 8`, rebuilding `n` from its base-`2^k` `UInt8`
digits gives `n`. -/
theorem ofDigitsPow2UInt8_digitsPow2UInt8 (k : ℕ) (hk : 1 ≤ k)
    (hkw : k ≤ 8) (n : AzNat) :
    AzNat.ofDigitsPow2UInt8 k (n.digitsPow2UInt8 k) = n := by
  apply toNat_injective
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [toNat_ofDigitsPow2UInt8 k hk hkw, digitsPow2UInt8_eq k hk hkw, Nat.ofDigits_digits]
  intro x hx
  rw [digitsPow2UInt8_eq k hk hkw] at hx
  exact Nat.digits_lt_base h2k hx

/-! ### `USize` digits -/

private theorem narrow_USize (x : UInt64) (hx : x.toNat < 2 ^ System.Platform.numBits) :
    x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hx]

private theorem widen_map_USize (ds : Array USize) :
    (ds.map USize.toUInt64).toList.map UInt64.toNat = ds.toList.map USize.toNat := by
  rw [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro x _
  exact USize.toNat_toUInt64 x

/-- **Correctness of `digitsUSize`.** For `2 ≤ b`, the digits are `Nat.digits b n`. -/
theorem digitsUSize_eq (b : USize) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (n.digitsUSize b).toList.map USize.toNat = Nat.digits b.toNat n.toNat := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [USize.toNat_toUInt64]
  have h := limbDigits_eq b.toUInt64 hb' n
  rw [USize.toNat_toUInt64] at h
  rw [digitsUSize, map_narrow _ _ _ (2 ^ System.Platform.numBits) narrow_USize, h]
  intro y hy
  rw [h] at hy
  exact lt_trans (Nat.digits_lt_base (by omega) hy) (USize.toNat_lt_two_pow_numBits b)

/-- **Correctness of `ofDigitsUSize`.** For `2 ≤ b` and every digit `< b`, the value is
`Nat.ofDigits b digits`. -/
theorem toNat_ofDigitsUSize (b : USize) (hb : 2 ≤ b.toNat) (digits : Array USize)
    (hd : ∀ x ∈ digits.toList.map USize.toNat, x < b.toNat) :
    (AzNat.ofDigitsUSize b digits).toNat =
      Nat.ofDigits b.toNat (digits.toList.map USize.toNat) := by
  have hb' : 2 ≤ b.toUInt64.toNat := by rwa [USize.toNat_toUInt64]
  have hd' : ∀ x ∈ (digits.map USize.toUInt64).toList.map UInt64.toNat,
      x < b.toUInt64.toNat := by
    rw [widen_map_USize, USize.toNat_toUInt64]; exact hd
  rw [ofDigitsUSize, toNat_ofLimbDigits _ hb' _ hd', widen_map_USize, USize.toNat_toUInt64]

/-- **Round trip.** For `2 ≤ b`, rebuilding `n` from its `USize` digits gives `n`. -/
theorem ofDigitsUSize_digitsUSize (b : USize) (hb : 2 ≤ b.toNat) (n : AzNat) :
    AzNat.ofDigitsUSize b (n.digitsUSize b) = n := by
  apply toNat_injective
  rw [toNat_ofDigitsUSize b hb, digitsUSize_eq b hb, Nat.ofDigits_digits]
  intro x hx
  rw [digitsUSize_eq b hb] at hx
  exact Nat.digits_lt_base (by omega) hx

/-- **Correctness of `digitsPow2USize`.** For `1 ≤ k ≤ System.Platform.numBits`, the digits are
`Nat.digits (2^k) n`. -/
theorem digitsPow2USize_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ System.Platform.numBits)
    (n : AzNat) :
    (n.digitsPow2USize k).toList.map USize.toNat = Nat.digits (2 ^ k) n.toNat := by
  have h := limbDigitsPow2_eq k hk (hkw.trans numBits_le_64) n
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [digitsPow2USize, ite_eq_left hkw,
    map_narrow _ _ _ (2 ^ System.Platform.numBits) narrow_USize, h]
  intro y hy
  rw [h] at hy
  exact lt_of_lt_of_le (Nat.digits_lt_base h2k hy) (two_pow_le_two_pow hkw)

/-- **Correctness of `ofDigitsPow2USize`.** For `1 ≤ k ≤ System.Platform.numBits` and every
digit `< 2^k`, the value is `Nat.ofDigits (2^k) digits`. -/
theorem toNat_ofDigitsPow2USize (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ System.Platform.numBits)
    (digits : Array USize) (hd : ∀ x ∈ digits.toList.map USize.toNat, x < 2 ^ k) :
    (AzNat.ofDigitsPow2USize k digits).toNat =
      Nat.ofDigits (2 ^ k) (digits.toList.map USize.toNat) := by
  have hd' : ∀ x ∈ (digits.map USize.toUInt64).toList.map UInt64.toNat, x < 2 ^ k := by
    rw [widen_map_USize]; exact hd
  rw [ofDigitsPow2USize, ite_eq_left hkw,
    toNat_ofLimbDigitsPow2 k hk (hkw.trans numBits_le_64) _ hd', widen_map_USize]

/-- **Round trip.** For `1 ≤ k ≤ System.Platform.numBits`, rebuilding `n` from its base-`2^k`
`USize` digits gives `n`. -/
theorem ofDigitsPow2USize_digitsPow2USize (k : ℕ) (hk : 1 ≤ k)
    (hkw : k ≤ System.Platform.numBits) (n : AzNat) :
    AzNat.ofDigitsPow2USize k (n.digitsPow2USize k) = n := by
  apply toNat_injective
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  rw [toNat_ofDigitsPow2USize k hk hkw, digitsPow2USize_eq k hk hkw, Nat.ofDigits_digits]
  intro x hx
  rw [digitsPow2USize_eq k hk hkw] at hx
  exact Nat.digits_lt_base h2k hx

end Azurite.AzNat
