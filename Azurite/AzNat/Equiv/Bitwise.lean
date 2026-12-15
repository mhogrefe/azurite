/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Bitwise
public import Azurite.AzNat.Equiv.ShiftRight
public import Azurite.AzNat.Equiv.TestBit
public import Azurite.AzInt.Equiv.Add

@[expose] public section

/-!
# Equivalence: bitwise AND, OR and XOR

`toNat_land`, `toNat_lor`, `toNat_xor`: the operations are `&&&`, `|||`, `^^^` on `ℕ`; also as
the instances (`toNat_and`, `toNat_or`, `toNat_xor'`).  Proved bit by bit: bit `j` of a limb
array is bit `j % 64` of limb `j / 64` (`testBit_toNatLimbsList_getD`).  `toInt_lnot`: the
complement is `~~~x = −x − 1` on `ℤ`.
-/

namespace Azurite.AzNat

/-- Bit `j` of the value of a limb array: bit `j % 64` of limb `j / 64` (`0` past the end). -/
theorem testBit_toNatLimbsList_getD (A : Array UInt64) (j : ℕ) :
    (toNatLimbsList A.toList).testBit j = (A.getD (j / 64) 0).toNat.testBit (j % 64) := by
  have h := testBit_toNatLimbsList_aux (j / 64) (j % 64) (Nat.mod_lt _ (by omega)) A.toList
  rw [show j % 64 + 64 * (j / 64) = j by omega] at h
  rw [h, Array.getD_eq_getD_getElem?]
  by_cases hq : j / 64 < A.size
  · have hq' : j / 64 < A.toList.length := by simpa using hq
    rw [dite_eq_left hq', Array.getElem?_eq_getElem hq, Option.getD_some, Array.getElem_toList]
  · have hq' : ¬ j / 64 < A.toList.length := by simpa using hq
    rw [dite_eq_right hq', Array.getElem?_eq_none (by omega), Option.getD_none]
    simp

theorem testBit_toNat (a : AzNat) (j : ℕ) :
    a.toNat.testBit j = (a.limbs.getD (j / 64) 0).toNat.testBit (j % 64) :=
  testBit_toNatLimbsList_getD a.limbs j

/-- A limb past the end reads as `0`. -/
theorem limbs_getD_of_le (a : AzNat) {i : ℕ} (h : a.limbs.size ≤ i) : a.limbs.getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]

theorem zipLimbs_getD (op : UInt64 → UInt64 → UInt64) (n : ℕ) (a b : AzNat) (i : ℕ) :
    (zipLimbs op n a b).getD i 0
      = if i < n then op (a.limbs.getD i 0) (b.limbs.getD i 0) else 0 := by
  unfold zipLimbs
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : i < n
  · rw [dite_eq_left h, ite_eq_left_of_eq_true _ _ (eq_true h), Option.getD_some]
  · rw [dite_eq_right h, ite_eq_right_of_eq_false _ _ (eq_false h), Option.getD_none]

/-- **Bitwise AND.** -/
theorem toNat_land (a b : AzNat) : (land a b).toNat = a.toNat &&& b.toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [land, toNat_ofLimbs, testBit_toNatLimbsList_getD, zipLimbs_getD, Nat.testBit_land,
    testBit_toNat a, testBit_toNat b]
  by_cases h : j / 64 < min a.limbs.size b.limbs.size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), UInt64.toNat_and, Nat.testBit_land]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    rcases Nat.le_total a.limbs.size b.limbs.size with hab | hab
    · rw [limbs_getD_of_le a (by omega)]; simp
    · rw [limbs_getD_of_le b (by omega)]; simp

/-- **Bitwise OR.** -/
theorem toNat_lor (a b : AzNat) : (lor a b).toNat = a.toNat ||| b.toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lor, toNat_ofLimbs, testBit_toNatLimbsList_getD, zipLimbs_getD, Nat.testBit_lor,
    testBit_toNat a, testBit_toNat b]
  by_cases h : j / 64 < max a.limbs.size b.limbs.size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), UInt64.toNat_or, Nat.testBit_lor]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), limbs_getD_of_le a (by omega),
      limbs_getD_of_le b (by omega)]
    simp

/-- **Bitwise XOR.** -/
theorem toNat_xor (a b : AzNat) : (xor a b).toNat = a.toNat ^^^ b.toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [xor, toNat_ofLimbs, testBit_toNatLimbsList_getD, zipLimbs_getD, Nat.testBit_xor,
    testBit_toNat a, testBit_toNat b]
  by_cases h : j / 64 < max a.limbs.size b.limbs.size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), UInt64.toNat_xor, Nat.testBit_xor]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), limbs_getD_of_le a (by omega),
      limbs_getD_of_le b (by omega)]
    simp

@[simp] theorem toNat_and (a b : AzNat) : (a &&& b).toNat = a.toNat &&& b.toNat := toNat_land a b
@[simp] theorem toNat_or (a b : AzNat) : (a ||| b).toNat = a.toNat ||| b.toNat := toNat_lor a b
@[simp] theorem toNat_xor' (a b : AzNat) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat := toNat_xor a b

/-- **Bitwise NOT**: `lnot x` is `~~~x = −x − 1` on `ℤ`. -/
theorem toInt_lnot (x : AzNat) : (lnot x).toInt = ~~~(x.toNat : ℤ) := by
  rw [lnot, AzInt.toInt_mkNorm_false _ (fun h => by
      have := congrArg toNat h
      rw [toNat_add, toNat_one, toNat_zero] at this
      omega),
    toNat_add, toNat_one, Int.not_eq_neg_sub_one]
  push_cast
  ring

/-- **Negation of a natural**: `neg x` is `−x` on `ℤ`. -/
theorem toInt_neg (x : AzNat) : (neg x).toInt = -(x.toNat : ℤ) := by
  by_cases h : x = 0
  · subst h; simp [neg, AzInt.mkNorm, AzInt.toInt]
  · rw [neg, AzInt.toInt_mkNorm_false _ h]

end Azurite.AzNat
