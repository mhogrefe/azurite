/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Digits
public import Azurite.AzNat.Equiv.LimbDigits
public import Azurite.AzNat.Equiv.OfLimbDigits
public import Azurite.AzNat.Equiv.LimbDigitsPow2
public import Azurite.AzNat.Equiv.OfLimbDigitsPow2
public import Azurite.AzNat.Equiv.ConversionChecked
public import Azurite.AzNat.Equiv.GetBits
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.ModPow2
public import Azurite.AzNat.Equiv.Pow2
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.Size
public import Azurite.AzNat.Equiv.Compare
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.MantissaExponent
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

/-!
# Correctness of the `AzNat`-base digit functions

* `toDigitsAsc_eq`: `toDigitsAsc b n` is `Nat.digits b n` (`2 ≤ b`); `toDigitsDesc_eq`.
* `ofDigitsAsc_eq`: `ofDigitsAsc b ds` is `Nat.ofDigits b ds` when every digit is below `b`, and
  `none` otherwise; `ofDigitsDesc_eq`; the round trips `ofDigitsAsc_toDigitsAsc`,
  `ofDigitsDesc_toDigitsDesc`.
* The same in base `2^k` (`1 ≤ k`): `toPowerOf2DigitsAsc_eq`, `ofPowerOf2DigitsAsc_eq`, ….
* `toNat_getDigitPow2`, `toNat_ofIntegerMantissaAndExponent`,
  `ofIntegerMantissaAndExponent_integerMantissaAndExponent`.
-/

namespace Azurite.AzNat

theorem compare_eq_lt_iff (a b : AzNat) : compare a b = .lt ↔ a.toNat < b.toNat := by
  rw [compare_eq_compare_toNat, Nat.compare_eq_lt]

theorem size_le_one_iff (b : AzNat) : b.size ≤ 1 ↔ b.toNat < 2 := by
  rw [size_le_iff_lt_two_pow]; norm_num

theorem eq_of_map_toNat {o : Option AzNat} {n : AzNat} (h : o.map toNat = some n.toNat) :
    o = some n := by
  obtain ⟨x, hx, hxn⟩ := Option.map_eq_some_iff.mp h
  rw [hx, toNat_injective hxn]

/-! ### Repeated division -/

theorem digitsByDivAux_eq (b : AzNat) (hb : 2 ≤ b.toNat) :
    ∀ (fuel : ℕ) (m : AzNat), m.toNat < 2 ^ fuel →
      (digitsByDivAux b fuel m).map toNat = Nat.digits b.toNat m.toNat
  | 0, m, hm => by
    have : m.toNat = 0 := by simpa using hm
    simp [digitsByDivAux, this]
  | fuel + 1, m, hm => by
    unfold digitsByDivAux
    by_cases h0 : m.limbs.size = 0
    · rw [ite_eq_left h0, (toNat_eq_zero_iff m).mpr h0]; simp
    · rw [ite_eq_right h0]
      have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h => h0 ((toNat_eq_zero_iff m).mp h)
      obtain ⟨h1, h2⟩ := divMod_toNat m b
      have hr := h2 (by omega)
      have hq : (divMod m b).1.toNat = m.toNat / b.toNat := by
        rw [← h1, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hrm : (divMod m b).2.toNat = m.toNat % b.toNat := by
        rw [← h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hqlt : (divMod m b).1.toNat < 2 ^ fuel := by
        rw [hq, Nat.div_lt_iff_lt_mul (by omega)]
        calc m.toNat < 2 ^ (fuel + 1) := hm
          _ = 2 ^ fuel * 2 := by ring
          _ ≤ 2 ^ fuel * b.toNat := Nat.mul_le_mul_left _ hb
      rw [List.map_cons, digitsByDivAux_eq b hb fuel _ hqlt, hrm, hq,
        Nat.digits_def' (by omega) hm0]

theorem toNat_lt_two_pow_size_succ (n : AzNat) : n.toNat < 2 ^ (n.size + 1) := by
  calc n.toNat < 2 ^ n.toNat.size := Nat.lt_size_self _
    _ = 2 ^ n.size := by rw [size_toNat]
    _ ≤ 2 ^ (n.size + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### `toDigitsAsc`, `toDigitsDesc` -/

theorem toDigitsAsc_of_lt (b n : AzNat) (hb : b.toNat < 2) : toDigitsAsc b n = [] := by
  unfold toDigitsAsc
  rw [ite_eq_left ((size_le_one_iff b).mpr hb)]

/-- **`toDigitsAsc` is `Nat.digits`.** -/
theorem toDigitsAsc_eq (b n : AzNat) (hb : 2 ≤ b.toNat) :
    (toDigitsAsc b n).map toNat = Nat.digits b.toNat n.toNat := by
  unfold toDigitsAsc
  rw [ite_eq_right (by rw [size_le_one_iff]; omega)]
  cases h : b.toUInt64? with
  | some b64 =>
    have hb64 := (toUInt64?_eq_some_iff b b64).mp h
    simp only []
    rw [Array.toList_map, List.map_map]
    have : (toNat ∘ UInt64.toAzNat) = UInt64.toNat := funext fun u => UInt64.toNat_toAzNat u
    rw [this, limbDigits_eq b64 (by omega) n, hb64]
  | none => exact digitsByDivAux_eq b hb _ n (toNat_lt_two_pow_size_succ n)

theorem toDigitsDesc_eq (b n : AzNat) (hb : 2 ≤ b.toNat) :
    (toDigitsDesc b n).map toNat = (Nat.digits b.toNat n.toNat).reverse := by
  rw [toDigitsDesc, List.map_reverse, toDigitsAsc_eq b n hb]

/-! ### `ofDigitsAsc`, `ofDigitsDesc` -/

theorem toNat_foldr_horner (b : AzNat) (ds : List AzNat) :
    (ds.foldr (fun d acc => acc * b + d) 0).toNat = Nat.ofDigits b.toNat (ds.map toNat) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldr_cons, toNat_add, toNat_mul, ih, List.map_cons, Nat.ofDigits_cons]
    ring

theorem all_compare_lt_iff (b : AzNat) (ds : List AzNat) :
    ds.all (fun d => compare d b = .lt) = true ↔ ∀ d ∈ ds, d.toNat < b.toNat := by
  rw [List.all_eq_true]
  exact forall₂_congr fun d _ => by rw [decide_eq_true_iff, compare_eq_lt_iff]

theorem map_toNat_toUInt64 (ds : List AzNat) (h : ∀ d ∈ ds, d.toNat < 2 ^ 64) :
    (ds.map toUInt64).map UInt64.toNat = ds.map toNat := by
  rw [List.map_map]
  refine List.map_congr_left fun d hd => ?_
  simp only [Function.comp_apply]
  rw [toNat_toUInt64_eq_mod, Nat.mod_eq_of_lt (h d hd)]

theorem ofDigitsAsc_of_lt (b : AzNat) (ds : List AzNat) (hb : b.toNat < 2) :
    ofDigitsAsc b ds = none := by
  unfold ofDigitsAsc
  rw [ite_eq_left ((size_le_one_iff b).mpr hb)]

/-- **`ofDigitsAsc` is `Nat.ofDigits`**, `none` exactly when a digit is not below the base. -/
theorem ofDigitsAsc_eq (b : AzNat) (ds : List AzNat) (hb : 2 ≤ b.toNat) :
    (ofDigitsAsc b ds).map toNat =
      if ∀ d ∈ ds, d.toNat < b.toNat then some (Nat.ofDigits b.toNat (ds.map toNat)) else none := by
  unfold ofDigitsAsc
  rw [ite_eq_right (by rw [size_le_one_iff]; omega)]
  by_cases hall : ∀ d ∈ ds, d.toNat < b.toNat
  · rw [ite_eq_left ((all_compare_lt_iff b ds).mpr hall), ite_eq_left hall]
    cases h : b.toUInt64? with
    | some b64 =>
      have hb64 := (toUInt64?_eq_some_iff b b64).mp h
      have hlt : ∀ d ∈ ds, d.toNat < 2 ^ 64 := fun d hd => by
        have := (hall d hd); have := UInt64.toNat_lt b64; omega
      have hmap := map_toNat_toUInt64 ds hlt
      rw [Option.map_some, toNat_ofLimbDigits b64 (by omega) _ (by
        rw [List.toList_toArray, hmap]; intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; rw [← hb64]; exact hall d hd),
        List.toList_toArray, hmap, hb64]
    | none => rw [Option.map_some, toNat_foldr_horner]
  · rw [ite_eq_right (fun h => hall ((all_compare_lt_iff b ds).mp h)), ite_eq_right hall]; rfl

theorem ofDigitsDesc_eq (b : AzNat) (ds : List AzNat) (hb : 2 ≤ b.toNat) :
    (ofDigitsDesc b ds).map toNat =
      if ∀ d ∈ ds, d.toNat < b.toNat then some (Nat.ofDigits b.toNat (ds.reverse.map toNat))
      else none := by
  rw [ofDigitsDesc, ofDigitsAsc_eq b _ hb]
  simp only [List.mem_reverse]

/-- **Round trip**: the digits of `n` give back `n`. -/
theorem ofDigitsAsc_toDigitsAsc (b n : AzNat) (hb : 2 ≤ b.toNat) :
    ofDigitsAsc b (toDigitsAsc b n) = some n := by
  apply eq_of_map_toNat
  have hd := toDigitsAsc_eq b n hb
  have hall : ∀ d ∈ toDigitsAsc b n, d.toNat < b.toNat := fun d hd' =>
    Nat.digits_lt_base (by omega) (by rw [← hd]; exact List.mem_map_of_mem hd')
  rw [ofDigitsAsc_eq b _ hb, ite_eq_left hall, hd, Nat.ofDigits_digits]

theorem ofDigitsDesc_toDigitsDesc (b n : AzNat) (hb : 2 ≤ b.toNat) :
    ofDigitsDesc b (toDigitsDesc b n) = some n := by
  rw [ofDigitsDesc, toDigitsDesc, List.reverse_reverse, ofDigitsAsc_toDigitsAsc b n hb]

/-! ### Base `2^k` -/

theorem pow2DigitsAux_eq (k : ℕ) (hk : 1 ≤ k) :
    ∀ (fuel : ℕ) (m : AzNat), m.toNat < 2 ^ fuel →
      (pow2DigitsAux k fuel m).map toNat = Nat.digits (2 ^ k) m.toNat
  | 0, m, hm => by
    have : m.toNat = 0 := by simpa using hm
    simp [pow2DigitsAux, this]
  | fuel + 1, m, hm => by
    unfold pow2DigitsAux
    by_cases h0 : m.limbs.size = 0
    · rw [ite_eq_left h0, (toNat_eq_zero_iff m).mpr h0]; simp
    · rw [ite_eq_right h0]
      have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h => h0 ((toNat_eq_zero_iff m).mp h)
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hqlt : (m >>> k).toNat < 2 ^ fuel := by
        show (shiftRight m k).toNat < _
        rw [toNat_shiftRight, Nat.div_lt_iff_lt_mul (by positivity)]
        calc m.toNat < 2 ^ (fuel + 1) := hm
          _ = 2 ^ fuel * 2 := by ring
          _ ≤ 2 ^ fuel * 2 ^ k := Nat.mul_le_mul_left _ h2k
      rw [List.map_cons, pow2DigitsAux_eq k hk fuel _ hqlt, toNat_modPow2,
        show (m >>> k).toNat = m.toNat / 2 ^ k from toNat_shiftRight m k,
        Nat.digits_def' (by omega) hm0]

theorem toPowerOf2DigitsAsc_zero (n : AzNat) : toPowerOf2DigitsAsc 0 n = [] := rfl

/-- **`toPowerOf2DigitsAsc` is `Nat.digits (2^k)`.** -/
theorem toPowerOf2DigitsAsc_eq (k : ℕ) (hk : 1 ≤ k) (n : AzNat) :
    (toPowerOf2DigitsAsc k n).map toNat = Nat.digits (2 ^ k) n.toNat := by
  unfold toPowerOf2DigitsAsc
  rw [ite_eq_right (by omega)]
  by_cases h64 : k ≤ 64
  · rw [ite_eq_left h64, Array.toList_map, List.map_map]
    have : (toNat ∘ UInt64.toAzNat) = UInt64.toNat := funext fun u => UInt64.toNat_toAzNat u
    rw [this, limbDigitsPow2_eq k hk h64 n]
  · rw [ite_eq_right h64]; exact pow2DigitsAux_eq k hk _ n (toNat_lt_two_pow_size_succ n)

theorem toPowerOf2DigitsDesc_eq (k : ℕ) (hk : 1 ≤ k) (n : AzNat) :
    (toPowerOf2DigitsDesc k n).map toNat = (Nat.digits (2 ^ k) n.toNat).reverse := by
  rw [toPowerOf2DigitsDesc, List.map_reverse, toPowerOf2DigitsAsc_eq k hk n]

theorem toNat_foldr_shift (k : ℕ) (ds : List AzNat) :
    ((ds.foldr (fun (d acc : AzNat) => (acc <<< k) + d) 0 : AzNat)).toNat =
      Nat.ofDigits (2 ^ k) (ds.map toNat) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldr_cons, toNat_add, show ((ds.foldr (fun (d acc : AzNat) => (acc <<< k) + d) 0 : AzNat)
      <<< k).toNat = (shiftLeft (ds.foldr (fun (d acc : AzNat) => (acc <<< k) + d) 0) k).toNat
      from rfl, toNat_shiftLeft, ih, List.map_cons, Nat.ofDigits_cons]
    ring

theorem ofPowerOf2DigitsAsc_zero (ds : List AzNat) : ofPowerOf2DigitsAsc 0 ds = none := rfl

/-- **`ofPowerOf2DigitsAsc` is `Nat.ofDigits (2^k)`**, `none` exactly when a digit is not below
`2^k`. -/
theorem ofPowerOf2DigitsAsc_eq (k : ℕ) (hk : 1 ≤ k) (ds : List AzNat) :
    (ofPowerOf2DigitsAsc k ds).map toNat =
      if ∀ d ∈ ds, d.toNat < 2 ^ k then some (Nat.ofDigits (2 ^ k) (ds.map toNat)) else none := by
  unfold ofPowerOf2DigitsAsc
  rw [ite_eq_right (by omega)]
  have hiff : ds.all (fun d => compare d (pow2 k) = .lt) = true ↔ ∀ d ∈ ds, d.toNat < 2 ^ k := by
    rw [all_compare_lt_iff, toNat_pow2]
  by_cases hall : ∀ d ∈ ds, d.toNat < 2 ^ k
  · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall]
    by_cases h64 : k ≤ 64
    · have hlt : ∀ d ∈ ds, d.toNat < 2 ^ 64 := fun d hd =>
        lt_of_lt_of_le (hall d hd) (Nat.pow_le_pow_right (by norm_num) h64)
      have hmap := map_toNat_toUInt64 ds hlt
      rw [ite_eq_left h64, Option.map_some, toNat_ofLimbDigitsPow2 k hk h64 _ (by
        rw [List.toList_toArray, hmap]; intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact hall d hd), List.toList_toArray, hmap]
    · rw [ite_eq_right h64, Option.map_some, toNat_foldr_shift]
  · rw [ite_eq_right (fun h => hall (hiff.mp h)), ite_eq_right hall]; rfl

theorem ofPowerOf2DigitsDesc_eq (k : ℕ) (hk : 1 ≤ k) (ds : List AzNat) :
    (ofPowerOf2DigitsDesc k ds).map toNat =
      if ∀ d ∈ ds, d.toNat < 2 ^ k then some (Nat.ofDigits (2 ^ k) (ds.reverse.map toNat))
      else none := by
  rw [ofPowerOf2DigitsDesc, ofPowerOf2DigitsAsc_eq k hk]
  simp only [List.mem_reverse]

theorem ofPowerOf2DigitsAsc_toPowerOf2DigitsAsc (k : ℕ) (hk : 1 ≤ k) (n : AzNat) :
    ofPowerOf2DigitsAsc k (toPowerOf2DigitsAsc k n) = some n := by
  apply eq_of_map_toNat
  have hd := toPowerOf2DigitsAsc_eq k hk n
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hall : ∀ d ∈ toPowerOf2DigitsAsc k n, d.toNat < 2 ^ k := fun d hd' =>
    Nat.digits_lt_base h2k (by rw [← hd]; exact List.mem_map_of_mem hd')
  rw [ofPowerOf2DigitsAsc_eq k hk, ite_eq_left hall, hd, Nat.ofDigits_digits]

theorem ofPowerOf2DigitsDesc_toPowerOf2DigitsDesc (k : ℕ) (hk : 1 ≤ k) (n : AzNat) :
    ofPowerOf2DigitsDesc k (toPowerOf2DigitsDesc k n) = some n := by
  rw [ofPowerOf2DigitsDesc, toPowerOf2DigitsDesc, List.reverse_reverse,
    ofPowerOf2DigitsAsc_toPowerOf2DigitsAsc k hk n]

/-! ### Single digits; the integer mantissa -/

/-- **`getDigitPow2 k i n = ⌊n / 2^(ik)⌋ mod 2^k`.** -/
theorem toNat_getDigitPow2 (k i : ℕ) (n : AzNat) :
    (getDigitPow2 k i n).toNat = n.toNat / 2 ^ (i * k) % 2 ^ k := by
  rw [getDigitPow2, toNat_getBits, show (i + 1) * k - i * k = k by rw [Nat.add_mul, one_mul]; omega]

/-- The `i`-th base-`2^k` digit is the `i`-th entry of the digit list (`0` past its end). -/
theorem getDigitPow2_eq_getD (k i : ℕ) (hk : 1 ≤ k) (n : AzNat) :
    (getDigitPow2 k i n).toNat = ((toPowerOf2DigitsAsc k n).map toNat).getD i 0 := by
  rw [toNat_getDigitPow2, toPowerOf2DigitsAsc_eq k hk]
  have h2k : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  induction i generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n.toNat with h | h
    · rw [h]; simp
    · rw [Nat.digits_def' h2k h]; simp
  | succ i ih =>
    have h := ih (n >>> k)
    rw [show (n >>> k).toNat = n.toNat / 2 ^ k from toNat_shiftRight n k, Nat.div_div_eq_div_mul,
      ← pow_add] at h
    rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
    · rw [h0]; simp
    · rw [Nat.digits_def' h2k h0, List.getD_cons_succ, ← h]
      congr 2; ring

theorem toNat_ofIntegerMantissaAndExponent (m : AzNat) (e : ℕ) :
    (ofIntegerMantissaAndExponent m e).toNat = m.toNat * 2 ^ e := toNat_shiftLeft m e

/-- **`ofIntegerMantissaAndExponent` inverts `integerMantissaAndExponent`.** -/
theorem ofIntegerMantissaAndExponent_integerMantissaAndExponent {n m : AzNat} {e : ℕ}
    (h : n.integerMantissaAndExponent = some (m, e)) : ofIntegerMantissaAndExponent m e = n := by
  apply toNat_injective
  rw [toNat_ofIntegerMantissaAndExponent]
  exact ((integerMantissaAndExponent_eq_some_iff n m e).mp h).2

end Azurite.AzNat
