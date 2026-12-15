/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.DigitsDesc
public import Azurite.AzNat.Equiv.LimbDigits
public import Azurite.AzNat.Equiv.OfLimbDigits
public import Azurite.AzNat.Equiv.LimbDigitsPow2
public import Azurite.AzNat.Equiv.OfLimbDigitsPow2
public import Azurite.AzNat.Equiv.NarrowDigits
public import Azurite.AzNat.Equiv.ShiftRight

@[expose] public section

/-!
# Correctness of the descending and checked digit functions

For each width: `…Desc_eq` (the reversed `Nat.digits`), `…?_eq` (`Nat.ofDigits` of valid digits,
`none` otherwise), `…Desc?_eq`, and the round trips. `toNat_ofLimbsDesc`, `ofLimbsDesc_limbsDesc`.
-/

namespace Azurite.AzNat

/-! ### `UInt64` -/

theorem limbDigitsDesc_eq (b : UInt64) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (limbDigitsDesc b n).toList.map UInt64.toNat = (Nat.digits b.toNat n.toNat).reverse := by
  rw [limbDigitsDesc, Array.toList_reverse, List.map_reverse, limbDigits_eq b hb n]

theorem ofLimbDigits?_iff (b : UInt64) (ds : Array UInt64) :
    (2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true) ↔
      (2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat) := by
  rw [← Array.all_toList, List.all_eq_true, UInt64.le_iff_toNat_le]
  refine and_congr (by simp) (forall₂_congr fun d _ => ?_)
  rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt]

/-- **`ofLimbDigits?`**: `Nat.ofDigits` of valid digits, `none` otherwise. -/
theorem ofLimbDigits?_eq (b : UInt64) (ds : Array UInt64) :
    (ofLimbDigits? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.map UInt64.toNat))
      else none := by
  unfold ofLimbDigits?
  by_cases h : 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat
  · rw [ite_eq_left ((ofLimbDigits?_iff b ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofLimbDigits b h.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofLimbDigits?_iff b ds).mp h')), ite_eq_right h]; rfl

theorem ofLimbDigitsDesc?_eq (b : UInt64) (ds : Array UInt64) :
    (ofLimbDigitsDesc? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.reverse.map UInt64.toNat))
      else none := by
  rw [ofLimbDigitsDesc?, ofLimbDigits?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofLimbDigits?_limbDigits (b : UInt64) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofLimbDigits? b (n.limbDigits b) = some n := by
  unfold ofLimbDigits?
  have hall : ∀ d ∈ (n.limbDigits b).toList, d.toNat < b.toNat := fun d hd =>
    Nat.digits_lt_base (by omega) (by rw [← limbDigits_eq b hb n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofLimbDigits?_iff b _).mpr ⟨hb, hall⟩), ofLimbDigits_limbDigits b hb n]

theorem ofLimbDigitsDesc?_limbDigitsDesc (b : UInt64) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofLimbDigitsDesc? b (limbDigitsDesc b n) = some n := by
  rw [ofLimbDigitsDesc?, limbDigitsDesc, Array.reverse_reverse, ofLimbDigits?_limbDigits b hb n]

theorem limbDigitsPow2Desc_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 64) (n : AzNat) :
    (limbDigitsPow2Desc k n).toList.map UInt64.toNat = (Nat.digits (2 ^ k) n.toNat).reverse := by
  rw [limbDigitsPow2Desc, Array.toList_reverse, List.map_reverse, limbDigitsPow2_eq k hk hkw n]

theorem ofLimbDigitsPow2?_iff (k : ℕ) (ds : Array UInt64) :
    (1 ≤ k ∧ k ≤ 64 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true) ↔
      (1 ≤ k ∧ k ≤ 64 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k) := by
  rw [← Array.all_toList, List.all_eq_true]
  simp only [decide_eq_true_iff]

/-- **`ofLimbDigitsPow2?`**: `Nat.ofDigits (2^k)` of valid digits, `none` otherwise. -/
theorem ofLimbDigitsPow2?_eq (k : ℕ) (ds : Array UInt64) :
    (ofLimbDigitsPow2? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 64 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.map UInt64.toNat))
      else none := by
  unfold ofLimbDigitsPow2?
  by_cases h : 1 ≤ k ∧ k ≤ 64 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k
  · rw [ite_eq_left ((ofLimbDigitsPow2?_iff k ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofLimbDigitsPow2 k h.1 h.2.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofLimbDigitsPow2?_iff k ds).mp h')), ite_eq_right h]; rfl

theorem ofLimbDigitsPow2Desc?_eq (k : ℕ) (ds : Array UInt64) :
    (ofLimbDigitsPow2Desc? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 64 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.reverse.map UInt64.toNat))
      else none := by
  rw [ofLimbDigitsPow2Desc?, ofLimbDigitsPow2?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofLimbDigitsPow2?_limbDigitsPow2 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 64) (n : AzNat) :
    ofLimbDigitsPow2? k (n.limbDigitsPow2 k) = some n := by
  unfold ofLimbDigitsPow2?
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hall : ∀ d ∈ (n.limbDigitsPow2 k).toList, d.toNat < 2 ^ k := fun d hd =>
    Nat.digits_lt_base h2k (by rw [← limbDigitsPow2_eq k hk hkw n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofLimbDigitsPow2?_iff k _).mpr ⟨hk, hkw, hall⟩), ofLimbDigitsPow2_limbDigitsPow2 k hk hkw n]

theorem ofLimbDigitsPow2Desc?_limbDigitsPow2Desc (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 64) (n : AzNat) :
    ofLimbDigitsPow2Desc? k (limbDigitsPow2Desc k n) = some n := by
  rw [ofLimbDigitsPow2Desc?, limbDigitsPow2Desc, Array.reverse_reverse, ofLimbDigitsPow2?_limbDigitsPow2 k hk hkw n]

/-! ### `UInt32` -/

theorem digitsUInt32Desc_eq (b : UInt32) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (digitsUInt32Desc b n).toList.map UInt32.toNat = (Nat.digits b.toNat n.toNat).reverse := by
  rw [digitsUInt32Desc, Array.toList_reverse, List.map_reverse, digitsUInt32_eq b hb n]

theorem ofDigitsUInt32?_iff (b : UInt32) (ds : Array UInt32) :
    (2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true) ↔
      (2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat) := by
  rw [← Array.all_toList, List.all_eq_true, UInt32.le_iff_toNat_le]
  refine and_congr (by simp) (forall₂_congr fun d _ => ?_)
  rw [decide_eq_true_iff, UInt32.lt_iff_toNat_lt]

/-- **`ofDigitsUInt32?`**: `Nat.ofDigits` of valid digits, `none` otherwise. -/
theorem ofDigitsUInt32?_eq (b : UInt32) (ds : Array UInt32) :
    (ofDigitsUInt32? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.map UInt32.toNat))
      else none := by
  unfold ofDigitsUInt32?
  by_cases h : 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat
  · rw [ite_eq_left ((ofDigitsUInt32?_iff b ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsUInt32 b h.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsUInt32?_iff b ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsUInt32Desc?_eq (b : UInt32) (ds : Array UInt32) :
    (ofDigitsUInt32Desc? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.reverse.map UInt32.toNat))
      else none := by
  rw [ofDigitsUInt32Desc?, ofDigitsUInt32?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsUInt32?_digitsUInt32 (b : UInt32) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUInt32? b (n.digitsUInt32 b) = some n := by
  unfold ofDigitsUInt32?
  have hall : ∀ d ∈ (n.digitsUInt32 b).toList, d.toNat < b.toNat := fun d hd =>
    Nat.digits_lt_base (by omega) (by rw [← digitsUInt32_eq b hb n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsUInt32?_iff b _).mpr ⟨hb, hall⟩), ofDigitsUInt32_digitsUInt32 b hb n]

theorem ofDigitsUInt32Desc?_digitsUInt32Desc (b : UInt32) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUInt32Desc? b (digitsUInt32Desc b n) = some n := by
  rw [ofDigitsUInt32Desc?, digitsUInt32Desc, Array.reverse_reverse, ofDigitsUInt32?_digitsUInt32 b hb n]

theorem digitsPow2UInt32Desc_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 32) (n : AzNat) :
    (digitsPow2UInt32Desc k n).toList.map UInt32.toNat = (Nat.digits (2 ^ k) n.toNat).reverse := by
  rw [digitsPow2UInt32Desc, Array.toList_reverse, List.map_reverse, digitsPow2UInt32_eq k hk hkw n]

theorem ofDigitsPow2UInt32?_iff (k : ℕ) (ds : Array UInt32) :
    (1 ≤ k ∧ k ≤ 32 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true) ↔
      (1 ≤ k ∧ k ≤ 32 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k) := by
  rw [← Array.all_toList, List.all_eq_true]
  simp only [decide_eq_true_iff]

/-- **`ofDigitsPow2UInt32?`**: `Nat.ofDigits (2^k)` of valid digits, `none` otherwise. -/
theorem ofDigitsPow2UInt32?_eq (k : ℕ) (ds : Array UInt32) :
    (ofDigitsPow2UInt32? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 32 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.map UInt32.toNat))
      else none := by
  unfold ofDigitsPow2UInt32?
  by_cases h : 1 ≤ k ∧ k ≤ 32 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k
  · rw [ite_eq_left ((ofDigitsPow2UInt32?_iff k ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsPow2UInt32 k h.1 h.2.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsPow2UInt32?_iff k ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsPow2UInt32Desc?_eq (k : ℕ) (ds : Array UInt32) :
    (ofDigitsPow2UInt32Desc? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 32 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.reverse.map UInt32.toNat))
      else none := by
  rw [ofDigitsPow2UInt32Desc?, ofDigitsPow2UInt32?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsPow2UInt32?_digitsPow2UInt32 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 32) (n : AzNat) :
    ofDigitsPow2UInt32? k (n.digitsPow2UInt32 k) = some n := by
  unfold ofDigitsPow2UInt32?
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hall : ∀ d ∈ (n.digitsPow2UInt32 k).toList, d.toNat < 2 ^ k := fun d hd =>
    Nat.digits_lt_base h2k (by rw [← digitsPow2UInt32_eq k hk hkw n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsPow2UInt32?_iff k _).mpr ⟨hk, hkw, hall⟩), ofDigitsPow2UInt32_digitsPow2UInt32 k hk hkw n]

theorem ofDigitsPow2UInt32Desc?_digitsPow2UInt32Desc (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 32) (n : AzNat) :
    ofDigitsPow2UInt32Desc? k (digitsPow2UInt32Desc k n) = some n := by
  rw [ofDigitsPow2UInt32Desc?, digitsPow2UInt32Desc, Array.reverse_reverse, ofDigitsPow2UInt32?_digitsPow2UInt32 k hk hkw n]

/-! ### `UInt16` -/

theorem digitsUInt16Desc_eq (b : UInt16) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (digitsUInt16Desc b n).toList.map UInt16.toNat = (Nat.digits b.toNat n.toNat).reverse := by
  rw [digitsUInt16Desc, Array.toList_reverse, List.map_reverse, digitsUInt16_eq b hb n]

theorem ofDigitsUInt16?_iff (b : UInt16) (ds : Array UInt16) :
    (2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true) ↔
      (2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat) := by
  rw [← Array.all_toList, List.all_eq_true, UInt16.le_iff_toNat_le]
  refine and_congr (by simp) (forall₂_congr fun d _ => ?_)
  rw [decide_eq_true_iff, UInt16.lt_iff_toNat_lt]

/-- **`ofDigitsUInt16?`**: `Nat.ofDigits` of valid digits, `none` otherwise. -/
theorem ofDigitsUInt16?_eq (b : UInt16) (ds : Array UInt16) :
    (ofDigitsUInt16? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.map UInt16.toNat))
      else none := by
  unfold ofDigitsUInt16?
  by_cases h : 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat
  · rw [ite_eq_left ((ofDigitsUInt16?_iff b ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsUInt16 b h.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsUInt16?_iff b ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsUInt16Desc?_eq (b : UInt16) (ds : Array UInt16) :
    (ofDigitsUInt16Desc? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.reverse.map UInt16.toNat))
      else none := by
  rw [ofDigitsUInt16Desc?, ofDigitsUInt16?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsUInt16?_digitsUInt16 (b : UInt16) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUInt16? b (n.digitsUInt16 b) = some n := by
  unfold ofDigitsUInt16?
  have hall : ∀ d ∈ (n.digitsUInt16 b).toList, d.toNat < b.toNat := fun d hd =>
    Nat.digits_lt_base (by omega) (by rw [← digitsUInt16_eq b hb n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsUInt16?_iff b _).mpr ⟨hb, hall⟩), ofDigitsUInt16_digitsUInt16 b hb n]

theorem ofDigitsUInt16Desc?_digitsUInt16Desc (b : UInt16) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUInt16Desc? b (digitsUInt16Desc b n) = some n := by
  rw [ofDigitsUInt16Desc?, digitsUInt16Desc, Array.reverse_reverse, ofDigitsUInt16?_digitsUInt16 b hb n]

theorem digitsPow2UInt16Desc_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 16) (n : AzNat) :
    (digitsPow2UInt16Desc k n).toList.map UInt16.toNat = (Nat.digits (2 ^ k) n.toNat).reverse := by
  rw [digitsPow2UInt16Desc, Array.toList_reverse, List.map_reverse, digitsPow2UInt16_eq k hk hkw n]

theorem ofDigitsPow2UInt16?_iff (k : ℕ) (ds : Array UInt16) :
    (1 ≤ k ∧ k ≤ 16 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true) ↔
      (1 ≤ k ∧ k ≤ 16 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k) := by
  rw [← Array.all_toList, List.all_eq_true]
  simp only [decide_eq_true_iff]

/-- **`ofDigitsPow2UInt16?`**: `Nat.ofDigits (2^k)` of valid digits, `none` otherwise. -/
theorem ofDigitsPow2UInt16?_eq (k : ℕ) (ds : Array UInt16) :
    (ofDigitsPow2UInt16? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 16 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.map UInt16.toNat))
      else none := by
  unfold ofDigitsPow2UInt16?
  by_cases h : 1 ≤ k ∧ k ≤ 16 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k
  · rw [ite_eq_left ((ofDigitsPow2UInt16?_iff k ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsPow2UInt16 k h.1 h.2.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsPow2UInt16?_iff k ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsPow2UInt16Desc?_eq (k : ℕ) (ds : Array UInt16) :
    (ofDigitsPow2UInt16Desc? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 16 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.reverse.map UInt16.toNat))
      else none := by
  rw [ofDigitsPow2UInt16Desc?, ofDigitsPow2UInt16?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsPow2UInt16?_digitsPow2UInt16 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 16) (n : AzNat) :
    ofDigitsPow2UInt16? k (n.digitsPow2UInt16 k) = some n := by
  unfold ofDigitsPow2UInt16?
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hall : ∀ d ∈ (n.digitsPow2UInt16 k).toList, d.toNat < 2 ^ k := fun d hd =>
    Nat.digits_lt_base h2k (by rw [← digitsPow2UInt16_eq k hk hkw n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsPow2UInt16?_iff k _).mpr ⟨hk, hkw, hall⟩), ofDigitsPow2UInt16_digitsPow2UInt16 k hk hkw n]

theorem ofDigitsPow2UInt16Desc?_digitsPow2UInt16Desc (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 16) (n : AzNat) :
    ofDigitsPow2UInt16Desc? k (digitsPow2UInt16Desc k n) = some n := by
  rw [ofDigitsPow2UInt16Desc?, digitsPow2UInt16Desc, Array.reverse_reverse, ofDigitsPow2UInt16?_digitsPow2UInt16 k hk hkw n]

/-! ### `UInt8` -/

theorem digitsUInt8Desc_eq (b : UInt8) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (digitsUInt8Desc b n).toList.map UInt8.toNat = (Nat.digits b.toNat n.toNat).reverse := by
  rw [digitsUInt8Desc, Array.toList_reverse, List.map_reverse, digitsUInt8_eq b hb n]

theorem ofDigitsUInt8?_iff (b : UInt8) (ds : Array UInt8) :
    (2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true) ↔
      (2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat) := by
  rw [← Array.all_toList, List.all_eq_true, UInt8.le_iff_toNat_le]
  refine and_congr (by simp) (forall₂_congr fun d _ => ?_)
  rw [decide_eq_true_iff, UInt8.lt_iff_toNat_lt]

/-- **`ofDigitsUInt8?`**: `Nat.ofDigits` of valid digits, `none` otherwise. -/
theorem ofDigitsUInt8?_eq (b : UInt8) (ds : Array UInt8) :
    (ofDigitsUInt8? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.map UInt8.toNat))
      else none := by
  unfold ofDigitsUInt8?
  by_cases h : 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat
  · rw [ite_eq_left ((ofDigitsUInt8?_iff b ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsUInt8 b h.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsUInt8?_iff b ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsUInt8Desc?_eq (b : UInt8) (ds : Array UInt8) :
    (ofDigitsUInt8Desc? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.reverse.map UInt8.toNat))
      else none := by
  rw [ofDigitsUInt8Desc?, ofDigitsUInt8?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsUInt8?_digitsUInt8 (b : UInt8) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUInt8? b (n.digitsUInt8 b) = some n := by
  unfold ofDigitsUInt8?
  have hall : ∀ d ∈ (n.digitsUInt8 b).toList, d.toNat < b.toNat := fun d hd =>
    Nat.digits_lt_base (by omega) (by rw [← digitsUInt8_eq b hb n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsUInt8?_iff b _).mpr ⟨hb, hall⟩), ofDigitsUInt8_digitsUInt8 b hb n]

theorem ofDigitsUInt8Desc?_digitsUInt8Desc (b : UInt8) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUInt8Desc? b (digitsUInt8Desc b n) = some n := by
  rw [ofDigitsUInt8Desc?, digitsUInt8Desc, Array.reverse_reverse, ofDigitsUInt8?_digitsUInt8 b hb n]

theorem digitsPow2UInt8Desc_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 8) (n : AzNat) :
    (digitsPow2UInt8Desc k n).toList.map UInt8.toNat = (Nat.digits (2 ^ k) n.toNat).reverse := by
  rw [digitsPow2UInt8Desc, Array.toList_reverse, List.map_reverse, digitsPow2UInt8_eq k hk hkw n]

theorem ofDigitsPow2UInt8?_iff (k : ℕ) (ds : Array UInt8) :
    (1 ≤ k ∧ k ≤ 8 ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true) ↔
      (1 ≤ k ∧ k ≤ 8 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k) := by
  rw [← Array.all_toList, List.all_eq_true]
  simp only [decide_eq_true_iff]

/-- **`ofDigitsPow2UInt8?`**: `Nat.ofDigits (2^k)` of valid digits, `none` otherwise. -/
theorem ofDigitsPow2UInt8?_eq (k : ℕ) (ds : Array UInt8) :
    (ofDigitsPow2UInt8? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 8 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.map UInt8.toNat))
      else none := by
  unfold ofDigitsPow2UInt8?
  by_cases h : 1 ≤ k ∧ k ≤ 8 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k
  · rw [ite_eq_left ((ofDigitsPow2UInt8?_iff k ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsPow2UInt8 k h.1 h.2.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsPow2UInt8?_iff k ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsPow2UInt8Desc?_eq (k : ℕ) (ds : Array UInt8) :
    (ofDigitsPow2UInt8Desc? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ 8 ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.reverse.map UInt8.toNat))
      else none := by
  rw [ofDigitsPow2UInt8Desc?, ofDigitsPow2UInt8?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsPow2UInt8?_digitsPow2UInt8 (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 8) (n : AzNat) :
    ofDigitsPow2UInt8? k (n.digitsPow2UInt8 k) = some n := by
  unfold ofDigitsPow2UInt8?
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hall : ∀ d ∈ (n.digitsPow2UInt8 k).toList, d.toNat < 2 ^ k := fun d hd =>
    Nat.digits_lt_base h2k (by rw [← digitsPow2UInt8_eq k hk hkw n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsPow2UInt8?_iff k _).mpr ⟨hk, hkw, hall⟩), ofDigitsPow2UInt8_digitsPow2UInt8 k hk hkw n]

theorem ofDigitsPow2UInt8Desc?_digitsPow2UInt8Desc (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ 8) (n : AzNat) :
    ofDigitsPow2UInt8Desc? k (digitsPow2UInt8Desc k n) = some n := by
  rw [ofDigitsPow2UInt8Desc?, digitsPow2UInt8Desc, Array.reverse_reverse, ofDigitsPow2UInt8?_digitsPow2UInt8 k hk hkw n]

/-! ### `USize` -/

theorem digitsUSizeDesc_eq (b : USize) (hb : 2 ≤ b.toNat) (n : AzNat) :
    (digitsUSizeDesc b n).toList.map USize.toNat = (Nat.digits b.toNat n.toNat).reverse := by
  rw [digitsUSizeDesc, Array.toList_reverse, List.map_reverse, digitsUSize_eq b hb n]

theorem ofDigitsUSize?_iff (b : USize) (ds : Array USize) :
    (2 ≤ b ∧ ds.all (fun d => decide (d < b)) = true) ↔
      (2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat) := by
  rw [← Array.all_toList, List.all_eq_true, USize.le_iff_toNat_le]
  refine and_congr (by simp) (forall₂_congr fun d _ => ?_)
  rw [decide_eq_true_iff, USize.lt_iff_toNat_lt]

/-- **`ofDigitsUSize?`**: `Nat.ofDigits` of valid digits, `none` otherwise. -/
theorem ofDigitsUSize?_eq (b : USize) (ds : Array USize) :
    (ofDigitsUSize? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.map USize.toNat))
      else none := by
  unfold ofDigitsUSize?
  by_cases h : 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat
  · rw [ite_eq_left ((ofDigitsUSize?_iff b ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsUSize b h.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsUSize?_iff b ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsUSizeDesc?_eq (b : USize) (ds : Array USize) :
    (ofDigitsUSizeDesc? b ds).map toNat =
      if 2 ≤ b.toNat ∧ ∀ d ∈ ds.toList, d.toNat < b.toNat then
        some (Nat.ofDigits b.toNat (ds.toList.reverse.map USize.toNat))
      else none := by
  rw [ofDigitsUSizeDesc?, ofDigitsUSize?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsUSize?_digitsUSize (b : USize) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUSize? b (n.digitsUSize b) = some n := by
  unfold ofDigitsUSize?
  have hall : ∀ d ∈ (n.digitsUSize b).toList, d.toNat < b.toNat := fun d hd =>
    Nat.digits_lt_base (by omega) (by rw [← digitsUSize_eq b hb n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsUSize?_iff b _).mpr ⟨hb, hall⟩), ofDigitsUSize_digitsUSize b hb n]

theorem ofDigitsUSizeDesc?_digitsUSizeDesc (b : USize) (hb : 2 ≤ b.toNat) (n : AzNat) :
    ofDigitsUSizeDesc? b (digitsUSizeDesc b n) = some n := by
  rw [ofDigitsUSizeDesc?, digitsUSizeDesc, Array.reverse_reverse, ofDigitsUSize?_digitsUSize b hb n]

theorem digitsPow2USizeDesc_eq (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ System.Platform.numBits) (n : AzNat) :
    (digitsPow2USizeDesc k n).toList.map USize.toNat = (Nat.digits (2 ^ k) n.toNat).reverse := by
  rw [digitsPow2USizeDesc, Array.toList_reverse, List.map_reverse, digitsPow2USize_eq k hk hkw n]

theorem ofDigitsPow2USize?_iff (k : ℕ) (ds : Array USize) :
    (1 ≤ k ∧ k ≤ System.Platform.numBits ∧ ds.all (fun d => decide (d.toNat < 2 ^ k)) = true) ↔
      (1 ≤ k ∧ k ≤ System.Platform.numBits ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k) := by
  rw [← Array.all_toList, List.all_eq_true]
  simp only [decide_eq_true_iff]

/-- **`ofDigitsPow2USize?`**: `Nat.ofDigits (2^k)` of valid digits, `none` otherwise. -/
theorem ofDigitsPow2USize?_eq (k : ℕ) (ds : Array USize) :
    (ofDigitsPow2USize? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ System.Platform.numBits ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.map USize.toNat))
      else none := by
  unfold ofDigitsPow2USize?
  by_cases h : 1 ≤ k ∧ k ≤ System.Platform.numBits ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k
  · rw [ite_eq_left ((ofDigitsPow2USize?_iff k ds).mpr h), ite_eq_left h, Option.map_some,
      toNat_ofDigitsPow2USize k h.1 h.2.1 ds fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact h.2.2 d hd]
  · rw [ite_eq_right (fun h' => h ((ofDigitsPow2USize?_iff k ds).mp h')), ite_eq_right h]; rfl

theorem ofDigitsPow2USizeDesc?_eq (k : ℕ) (ds : Array USize) :
    (ofDigitsPow2USizeDesc? k ds).map toNat =
      if 1 ≤ k ∧ k ≤ System.Platform.numBits ∧ ∀ d ∈ ds.toList, d.toNat < 2 ^ k then
        some (Nat.ofDigits (2 ^ k) (ds.toList.reverse.map USize.toNat))
      else none := by
  rw [ofDigitsPow2USizeDesc?, ofDigitsPow2USize?_eq, Array.toList_reverse]
  simp only [List.mem_reverse]

theorem ofDigitsPow2USize?_digitsPow2USize (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ System.Platform.numBits) (n : AzNat) :
    ofDigitsPow2USize? k (n.digitsPow2USize k) = some n := by
  unfold ofDigitsPow2USize?
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hall : ∀ d ∈ (n.digitsPow2USize k).toList, d.toNat < 2 ^ k := fun d hd =>
    Nat.digits_lt_base h2k (by rw [← digitsPow2USize_eq k hk hkw n]; exact List.mem_map_of_mem hd)
  rw [ite_eq_left ((ofDigitsPow2USize?_iff k _).mpr ⟨hk, hkw, hall⟩), ofDigitsPow2USize_digitsPow2USize k hk hkw n]

theorem ofDigitsPow2USizeDesc?_digitsPow2USizeDesc (k : ℕ) (hk : 1 ≤ k) (hkw : k ≤ System.Platform.numBits) (n : AzNat) :
    ofDigitsPow2USizeDesc? k (digitsPow2USizeDesc k n) = some n := by
  rw [ofDigitsPow2USizeDesc?, digitsPow2USizeDesc, Array.reverse_reverse, ofDigitsPow2USize?_digitsPow2USize k hk hkw n]

/-! ### Limbs -/

theorem toNat_ofLimbsDesc (ls : Array UInt64) :
    (ofLimbsDesc ls).toNat = toNatLimbsList ls.toList.reverse := by
  rw [ofLimbsDesc, toNat_ofLimbs, Array.toList_reverse]

theorem ofLimbsDesc_limbsDesc (n : AzNat) : ofLimbsDesc (limbsDesc n) = n := by
  apply toNat_injective
  rw [toNat_ofLimbsDesc, limbsDesc, Array.toList_reverse, List.reverse_reverse]
  rfl

end Azurite.AzNat
