/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.AssignBits
public import Azurite.AzNat.Equiv.Bitwise
public import Azurite.AzNat.Equiv.GetBits
public import Azurite.AzNat.Equiv.ModPow2
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzNat.Equiv.ShiftRight

@[expose] public section

/-!
# Correctness of `assignBits`

* `testBit_toNat_assignBits`: bit `k` of the result is bit `k - i` of `bits` for `i ≤ k < j`
  and bit `k` of `n` otherwise;
* `toNat_assignBits`: the value is `n % 2^i + (bits % 2^(j-i)) * 2^i + n / 2^j * 2^j`;
* `getBits_assignBits`: reading the block back gives `bits` mod `2^(j-i)`;
* `assignBits_of_le`: nothing changes when `j ≤ i`.
-/

namespace Azurite.AzNat

theorem assignBits_of_le (n : AzNat) {i j : Nat} (h : j ≤ i) (bits : AzNat) :
    n.assignBits i j bits = n := by
  unfold assignBits
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem testBit_toNat_assignBits (n : AzNat) {i j : Nat} (h : i < j) (bits : AzNat) (k : Nat) :
    (n.assignBits i j bits).toNat.testBit k =
      if i ≤ k ∧ k < j then bits.toNat.testBit (k - i) else n.toNat.testBit k := by
  have hne : ¬ j ≤ i := by omega
  unfold assignBits
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  simp only [toNat_or, toNat_hShiftLeft, toNat_hShiftRight, toNat_modPow2, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hik : i ≤ k
  · by_cases hkj : k < j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hik, hkj⟩)]
      have : k - i < j - i := by omega
      simp [hik, this, Nat.not_le.mpr hkj, Nat.not_lt.mpr hik]
    · have hand : ¬ (i ≤ k ∧ k < j) := fun h' => hkj h'.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hand)]
      have hjk : j ≤ k := Nat.not_lt.mp hkj
      have : ¬ k - i < j - i := by omega
      simp [hik, hjk, this, Nat.not_lt.mpr hik, Nat.add_sub_cancel' hjk]
  · have hand : ¬ (i ≤ k ∧ k < j) := fun h' => hik h'.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hand)]
    have hki : k < i := Nat.not_le.mp hik
    have hjk : ¬ j ≤ k := by omega
    simp [hik, hki, hjk]

theorem getBits_assignBits (n : AzNat) {i j : Nat} (h : i < j) (bits : AzNat) :
    (n.assignBits i j bits).getBits i j = bits.modPow2 (j - i) := by
  apply toNat_injective
  rw [toNat_getBits, toNat_modPow2]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
    testBit_toNat_assignBits n h]
  by_cases hk : k < j - i
  · have hand : i ≤ k + i ∧ k + i < j := ⟨by omega, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hand), Nat.add_sub_cancel]
  · simp [hk]

theorem toNat_assignBits (n : AzNat) {i j : Nat} (h : i ≤ j) (bits : AzNat) :
    (n.assignBits i j bits).toNat =
      n.toNat % 2 ^ i + bits.toNat % 2 ^ (j - i) * 2 ^ i + n.toNat / 2 ^ j * 2 ^ j := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · rw [assignBits_of_le n le_rfl, Nat.sub_self, pow_zero, Nat.mod_one, Nat.zero_mul,
      Nat.add_zero, Nat.mod_add_div' n.toNat (2 ^ i)]
  set r := (n.assignBits i j bits).toNat with hr
  have hlow : r % 2 ^ i = n.toNat % 2 ^ i := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, hr, testBit_toNat_assignBits n hlt]
    by_cases hk : k < i
    · have hand : ¬ (i ≤ k ∧ k < j) := fun h' => by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hand)]
    · simp [hk]
  have hmid : r / 2 ^ i % 2 ^ (j - i) = bits.toNat % 2 ^ (j - i) := by
    have := congrArg AzNat.toNat (getBits_assignBits n hlt bits)
    rwa [toNat_getBits, toNat_modPow2] at this
  have hhigh : r / 2 ^ j = n.toNat / 2 ^ j := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, hr, testBit_toNat_assignBits n hlt]
    have hand : ¬ (i ≤ k + j ∧ k + j < j) := fun h' => by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hand)]
  have hsplit : r / 2 ^ i = r / 2 ^ i % 2 ^ (j - i) + r / 2 ^ j * 2 ^ (j - i) := by
    rw [show r / 2 ^ j = r / 2 ^ i / 2 ^ (j - i) by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' h]]
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div _ _).symm
  calc r = r % 2 ^ i + r / 2 ^ i * 2 ^ i := (Nat.mod_add_div' r (2 ^ i)).symm
    _ = _ := by
      rw [hsplit, hlow, hmid, hhigh, Nat.add_mul, Nat.mul_assoc, ← pow_add,
        Nat.sub_add_cancel h, Nat.add_assoc]

end Azurite.AzNat
