/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.CountOnes
public import Azurite.AzNat.Equiv.Basic
public import Mathlib.Data.Nat.Bits

@[expose] public section

/-!
# Correctness of `countOnes`

`countOnes_eq`: `countOnes n` is the number of `true`s in `Nat.bits n.toNat`. The key fact is
`count_bits_add_two_pow_mul`: the ones of `a + 2^k · b` with `a < 2^k` are those of `a` plus
those of `b`.
-/

namespace Azurite.AzNat

/-- The ones of `n` are its low bit plus the ones of `n / 2`. -/
lemma count_bits_eq (n : ℕ) : n.bits.count true = n % 2 + (n / 2).bits.count true := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.bit0_bits m hm.ne']
      simp
  · rw [Nat.bit1_bits, show (2 * m + 1) / 2 = m by omega]
    simp [Nat.add_comm]

lemma count_bits_add_two_pow_mul (k : ℕ) : ∀ a b : ℕ, a < 2 ^ k →
    (a + 2 ^ k * b).bits.count true = a.bits.count true + b.bits.count true := by
  induction k with
  | zero => intro a b ha; simp at ha; subst ha; simp
  | succ k ih =>
    intro a b ha
    rw [count_bits_eq, count_bits_eq a]
    have h1 : (a + 2 ^ (k + 1) * b) % 2 = a % 2 := by
      rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have h2 : (a + 2 ^ (k + 1) * b) / 2 = a / 2 + 2 ^ k * b := by
      rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [h1, h2, ih _ _ (by rw [pow_succ] at ha; omega)]
    ring

lemma onesTable_getElem! {b : ℕ} (hb : b < 256) : onesTable[b]! = b.bits.count true := by
  have hs : b < onesTable.size := by simp [onesTable, hb]
  rw [getElem!_pos onesTable b hs]
  simp [onesTable]

lemma countOnesLimbAux_eq (k : ℕ) : ∀ x : UInt64, k ≤ 8 →
    countOnesLimbAux x k = (x.toNat % 2 ^ (8 * k)).bits.count true := by
  induction k with
  | zero => intro x _; simp [countOnesLimbAux, Nat.mod_one]
  | succ k ih =>
    intro x hk
    have hand : (x &&& 0xff).toNat = x.toNat % 2 ^ 8 := by
      rw [UInt64.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
    have hshr : (x >>> 8).toNat = x.toNat / 2 ^ 8 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    have hlt : x.toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by norm_num)
    rw [countOnesLimbAux, hand, onesTable_getElem! hlt, ih _ (by omega), hshr,
      show 8 * (k + 1) = 8 + 8 * k by ring, pow_add, Nat.mod_mul,
      count_bits_add_two_pow_mul 8 _ _ (Nat.mod_lt _ (by norm_num))]

lemma countOnesLimb_eq (x : UInt64) : countOnesLimb x = x.toNat.bits.count true := by
  rw [countOnesLimb, countOnesLimbAux_eq 8 x le_rfl, Nat.mod_eq_of_lt x.toNat_lt]

lemma foldl_countOnesLimb (l : List UInt64) (a : ℕ) :
    l.foldl (fun acc x => acc + countOnesLimb x) a = a + (toNatLimbsList l).bits.count true := by
  induction l generalizing a with
  | nil => simp [toNatLimbsList]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, toNatLimbsList_cons, countOnesLimb_eq, Nat.add_comm _ x.toNat,
      Nat.mul_comm, count_bits_add_two_pow_mul 64 _ _ x.toNat_lt]
    ring

/-- `countOnes n` is the number of ones in the binary representation of `n`. -/
theorem countOnes_eq (n : AzNat) : n.countOnes = n.toNat.bits.count true := by
  rw [countOnes, ← Array.foldl_toList, foldl_countOnesLimb, Nat.zero_add]
  rfl

end Azurite.AzNat
