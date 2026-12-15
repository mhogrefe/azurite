/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Equiv.ParseBase
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Strings in bases 2–62

* `charToDigitLarge_digitToCharLarge`, `charToDigit_digitToChar'`: the digit alphabets invert.
* `ofDigitChars_eq`: the value of a digit-character list is `Nat.ofDigits` of its digits.
* `fromStringBase_eq`: Malachite's `from_string_base` is `Nat.ofDigits` of the digits after one
  optional `'+'`; `fromStringBase_toStringBaseWith` (both cases, bases 2–62) and
  `parseBase_toStringBase_large` (bases 37–62) are the round trips.
-/

namespace Azurite.AzNat

theorem uint64_eq_ofNat_toNat (d : UInt64) : d = UInt64.ofNat d.toNat := by
  apply UInt64.toNat.inj
  show d.toNat = d.toNat % 2 ^ 64
  have := UInt64.toNat_lt d
  omega

/-- The alphabet for bases 37–62 inverts. -/
theorem charToDigitLarge_digitToCharLarge (d : UInt64) (hd : d.toNat < 62) :
    charToDigitLarge (digitToCharLarge d) = some d := by
  rw [uint64_eq_ofNat_toNat d]
  generalize d.toNat = k at hd
  interval_cases k <;> decide

/-- The alphabet up to base 36 inverts in either case. -/
theorem charToDigit_digitToChar' (d : UInt64) (hd : d.toNat < 36) (u : Bool) :
    charToDigit (digitToChar d u) = some d := by
  rw [uint64_eq_ofNat_toNat d]
  generalize d.toNat = k at hd
  cases u <;> interval_cases k <;> decide

theorem charToDigitIn_plus (b : UInt64) : charToDigitIn b '+' = none := by
  unfold charToDigitIn
  split_ifs <;> rfl

theorem charToDigitIn_eq_some (b : UInt64) (c : Char) (d : UInt64) (h : charToDigitIn b c = some d) :
    d.toNat < b.toNat := by
  unfold charToDigitIn at h
  split at h
  · split_ifs at h with hd
    · cases h; exact UInt64.lt_iff_toNat_lt.mp hd
  · cases h

/-- The digit character for `d` in base `b`. -/
def digitCharIn (b : UInt64) (u : Bool) (d : UInt64) : Char :=
  if b ≤ 36 then digitToChar d u else digitToCharLarge d

theorem charToDigitIn_digitCharIn (b : UInt64) (hb : b.toNat ≤ 62) (u : Bool) (d : UInt64)
    (hd : d.toNat < b.toNat) : charToDigitIn b (digitCharIn b u d) = some d := by
  unfold charToDigitIn digitCharIn
  have hdb : d < b := UInt64.lt_iff_toNat_lt.mpr hd
  by_cases h36 : b ≤ 36
  · have : d.toNat < 36 := by
      have := UInt64.le_iff_toNat_le.mp h36; simp at this; omega
    rw [ite_eq_left h36, ite_eq_left h36, charToDigit_digitToChar' d this u]
    simp [hdb]
  · rw [ite_eq_right h36, ite_eq_right h36, charToDigitLarge_digitToCharLarge d (by omega)]
    simp [hdb]

/-! ### Digit lists -/

theorem digitsOfChars_lt (b : UInt64) :
    ∀ (cs : List Char) (ds : List UInt64), digitsOfChars b cs = some ds →
      ∀ d ∈ ds, d.toNat < b.toNat
  | [], ds, h => by
    simp only [digitsOfChars, Option.some.injEq] at h; subst h; simp
  | c :: cs, ds, h => by
    unfold digitsOfChars at h
    split at h
    · rename_i d ds' hc hcs
      cases h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact charToDigitIn_eq_some b c x hc
      · exact digitsOfChars_lt b cs ds' hcs x hx
    · cases h

theorem digitsOfChars_map (b : UInt64) (f : UInt64 → Char)
    (hf : ∀ d, d.toNat < b.toNat → charToDigitIn b (f d) = some d) :
    ∀ ds : List UInt64, (∀ d ∈ ds, d.toNat < b.toNat) → digitsOfChars b (ds.map f) = some ds
  | [], _ => rfl
  | d :: ds, h => by
    rw [List.map_cons]
    unfold digitsOfChars
    rw [hf d (h d List.mem_cons_self),
      digitsOfChars_map b f hf ds fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **The value of a digit-character list** is `Nat.ofDigits` of its digits. -/
theorem ofDigitChars_eq (b : UInt64) (hb : 2 ≤ b.toNat) (cs : List Char) :
    (ofDigitChars b cs).map toNat =
      (digitsOfChars b cs).map fun ds => Nat.ofDigits b.toNat (ds.reverse.map UInt64.toNat) := by
  unfold ofDigitChars
  cases h : digitsOfChars b cs with
  | none => rfl
  | some ds =>
    have hlt := digitsOfChars_lt b cs ds h
    rw [Option.map_some, Option.map_some, toNat_ofLimbDigits b hb _ (by
      intro x hx
      rw [List.toList_toArray] at hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact hlt d (List.mem_reverse.mp hd)), List.toList_toArray]

theorem stripPlus_of_digitsOfChars (b : UInt64) (cs : List Char) (ds : List UInt64)
    (h : digitsOfChars b cs = some ds) : stripPlus cs = cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    show (if c = '+' then cs else c :: cs) = c :: cs
    rw [ite_eq_right]
    rintro rfl
    unfold digitsOfChars at h
    rw [charToDigitIn_plus] at h
    cases h

/-- **Malachite's `from_string_base`** is `Nat.ofDigits` of the digits after one optional `'+'`,
`none` for an empty digit string. -/
theorem fromStringBase_eq (b : UInt64) (hb : 2 ≤ b.toNat) (hb' : b.toNat ≤ 62) (s : String) :
    (fromStringBase b s).map toNat =
      if stripPlus s.toList = [] then none
      else (digitsOfChars b (stripPlus s.toList)).map
        fun ds => Nat.ofDigits b.toNat (ds.reverse.map UInt64.toNat) := by
  unfold fromStringBase
  have h : ¬ (b < 2 ∨ 62 < b) := by
    rw [not_or, UInt64.not_lt, UInt64.not_lt, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
    exact ⟨hb, hb'⟩
  rw [ite_eq_right h]
  dsimp only
  split_ifs
  · rfl
  · exact ofDigitChars_eq b hb _

/-! ### Round trips -/

theorem toNat_ofDigitChars_toString (b : UInt64) (hb : 2 ≤ b.toNat) (hb' : b.toNat ≤ 62)
    (u : Bool) (n : AzNat) :
    ofDigitChars b ((n.limbDigits b).toList.reverse.map (digitCharIn b u)) = some n := by
  have hd := limbDigits_eq b hb n
  have hall : ∀ d ∈ (n.limbDigits b).toList.reverse, d.toNat < b.toNat := fun d h =>
    Nat.digits_lt_base (by omega) (by
      rw [← hd]; exact List.mem_map_of_mem (List.mem_reverse.mp h))
  unfold ofDigitChars
  rw [digitsOfChars_map b _ (fun d h => charToDigitIn_digitCharIn b hb' u d h) _ hall]
  dsimp only
  rw [List.reverse_reverse, Array.toArray_toList, ofLimbDigits_limbDigits b hb n]

theorem limbDigits_toList_ne_nil (b : UInt64) (hb : 2 ≤ b.toNat) (n : AzNat)
    (h0 : n.limbs.size ≠ 0) : (n.limbDigits b).toList ≠ [] := by
  intro he
  have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun hz => h0 ((toNat_eq_zero_iff n).mp hz)
  have hd := limbDigits_eq b hb n
  rw [he] at hd
  exact Nat.digits_ne_nil_iff_ne_zero.mpr (by omega) hd.symm

theorem ofDigitChars_zero (b : UInt64) (hb : 2 ≤ b.toNat) : ofDigitChars b ['0'] = some 0 := by
  have h0 : charToDigitIn b '0' = some 0 := by
    unfold charToDigitIn
    have h1 : charToDigit '0' = some 0 := by decide
    have h2 : charToDigitLarge '0' = some 0 := by decide
    have h3 : (0 : UInt64) < b := UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
    split_ifs <;> simp [h1, h2, h3]
  unfold ofDigitChars digitsOfChars
  rw [h0]
  simp only [digitsOfChars, List.reverse_cons, List.reverse_nil, List.nil_append]
  congr 1
  apply toNat_injective
  rw [toNat_ofLimbDigits b hb _ (by simp; omega)]
  rfl

/-- The string of `n` in base `b`, as a digit-character list. -/
theorem toStringBaseWith_toList (b : UInt64) (hb : 2 ≤ b.toNat) (hb' : b.toNat ≤ 62) (u : Bool)
    (n : AzNat) :
    (n.toStringBaseWith b u false).toList =
      if n.limbs.size = 0 then ['0']
      else (n.limbDigits b).toList.reverse.map (digitCharIn b u) := by
  unfold toStringBaseWith
  by_cases h36 : b ≤ 36
  · have h : ¬ (b < 2 ∨ 36 < b) := by
      rw [not_or, UInt64.not_lt, UInt64.not_lt, UInt64.le_iff_toNat_le]
      exact ⟨hb, h36⟩
    have hf : digitCharIn b u = fun d => digitToChar d u := funext fun d => by
      simp [digitCharIn, h36]
    rw [ite_eq_right h, hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp
  · have h : b < 2 ∨ 36 < b := Or.inr (UInt64.not_le.mp h36)
    have h' : 2 ≤ b ∧ b ≤ 62 := by
      rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; exact ⟨hb, hb'⟩
    have hf : digitCharIn b u = digitToCharLarge := funext fun d => by
      simp [digitCharIn, h36]
    rw [ite_eq_left h, ite_eq_left h', hf]
    split_ifs <;> simp

/-- **Round trip with Malachite's `from_string_base`**, bases 2–62, either letter case. -/
theorem fromStringBase_toStringBaseWith (b : UInt64) (hb : 2 ≤ b.toNat) (hb' : b.toNat ≤ 62)
    (u : Bool) (n : AzNat) : fromStringBase b (n.toStringBaseWith b u false) = some n := by
  unfold fromStringBase
  have h : ¬ (b < 2 ∨ 62 < b) := by
    rw [not_or, UInt64.not_lt, UInt64.not_lt, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
    exact ⟨hb, hb'⟩
  rw [ite_eq_right h]
  dsimp only
  rw [toStringBaseWith_toList b hb hb' u n]
  by_cases h0 : n.limbs.size = 0
  · rw [ite_eq_left h0]
    have hn : n = 0 := toNat_injective (by rw [(toNat_eq_zero_iff n).mpr h0]; rfl)
    have hs : stripPlus ['0'] = ['0'] := by decide
    simp only [hs, reduceCtorEq, ↓reduceIte]
    rw [ofDigitChars_zero b hb, hn]
  · rw [ite_eq_right h0]
    have hne : (n.limbDigits b).toList.reverse.map (digitCharIn b u) ≠ [] := by
      simpa using limbDigits_toList_ne_nil b hb n h0
    have hdig := toNat_ofDigitChars_toString b hb hb' u n
    unfold ofDigitChars at hdig
    split at hdig
    · rename_i ds hds
      rw [stripPlus_of_digitsOfChars b _ ds hds, ite_eq_right hne, toNat_ofDigitChars_toString b hb hb' u n]
    · cases hdig

/-- **Round trip with `parseBase`** in bases 37–62. -/
theorem parseBase_toStringBase_large (b : UInt64) (hb : 37 ≤ b.toNat) (hb' : b.toNat ≤ 62)
    (n : AzNat) : parseBase b (n.toStringBase b) = some n := by
  have h : b < 2 ∨ 36 < b := Or.inr (UInt64.lt_iff_toNat_lt.mpr (by simp; omega))
  have h' : 2 ≤ b ∧ b ≤ 62 := by
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; exact ⟨by simp; omega, hb'⟩
  unfold parseBase
  rw [ite_eq_left h, ite_eq_left h']
  have hl := toStringBaseWith_toList b (by omega) hb' false n
  rw [toStringBase]
  have hne : (n.toStringBaseWith b false false).isEmpty = false := by
    rw [Bool.eq_false_iff, Ne, String.isEmpty_iff]
    intro he
    rw [he] at hl
    split_ifs at hl with h0
    · simp at hl
    · have := limbDigits_toList_ne_nil b (by omega) n h0
      simp_all
  rw [hne, ite_eq_right (by decide), hl]
  split_ifs with h0
  · have hn : n = 0 := toNat_injective (by rw [(toNat_eq_zero_iff n).mpr h0]; rfl)
    rw [ofDigitChars_zero b (by omega), hn]
  · exact toNat_ofDigitChars_toString b (by omega) hb' false n

end Azurite.AzNat
