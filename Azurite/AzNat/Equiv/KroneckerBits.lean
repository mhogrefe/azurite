/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.KroneckerBits
public import Azurite.AzNat.Equiv.Kronecker
public import Azurite.AzNat.Equiv.GetBits
public import Azurite.AzNat.Equiv.ShiftLeft
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Size
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-!
# Kronecker substitution with blocks of bits: values

* `toNat_packBitsRange`, `packBits_toNat_eval`: `packBits b a` is `∑ aᵢ 2^(b i)`, the value at
  `2^b` of the polynomial with coefficients `a` (no bound on the entries is needed).
* `getBits_mul_toNat`: for entries at most `M₁`, `M₂` and `(len a + len c) M₁ M₂ < 2^b`, the
  `k`th block of `b` bits of the product of the packed numbers is the `k`th coefficient of the
  product of the polynomials.
* `toNat_lt_two_pow_maxSize`: every entry is below `2^(maxSize a)`.
-/

namespace Azurite.AzNat

open Polynomial

theorem toNat_packBitsRange (b : ℕ) (a : Array AzNat) (lo cnt : ℕ) :
    (packBitsRange b a lo cnt).toNat =
      ∑ i ∈ Finset.range cnt, ((a[lo + i]?).getD 0).toNat * 2 ^ (b * i) := by
  induction cnt using Nat.strong_induction_on generalizing lo with
  | _ cnt ih =>
  rw [packBitsRange]
  by_cases h0 : cnt = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0)]
    subst h0
    rfl
  rw [dite_eq_right_of_eq_false (eq_false h0)]
  by_cases h1 : cnt = 1
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    subst h1
    simp
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  dsimp only
  rw [toNat_add, toNat_hShiftLeft, Nat.shiftLeft_eq, ih _ (by omega), ih _ (by omega)]
  conv_rhs => rw [show cnt = cnt / 2 + (cnt - cnt / 2) by omega, Finset.sum_range_add]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc, mul_add, pow_add]
  ring

theorem toNat_packBits (b : ℕ) (a : Array AzNat) :
    (packBits b a).toNat = ∑ i ∈ Finset.range a.size, ((a[i]?).getD 0).toNat * 2 ^ (b * i) := by
  simp [packBits, toNat_packBitsRange]

/-- The packed number is the value at `2^b` of the polynomial with coefficients `a`. -/
theorem packBits_toNat_eval (b : ℕ) (a : Array AzNat) :
    (packBits b a).toNat = (natPoly (a.toList.map toNat)).eval (2 ^ b) := by
  have hdeg : Polynomial.natDegree (natPoly (a.toList.map toNat)) < a.size + 1 := by
    have : Polynomial.natDegree (natPoly (a.toList.map toNat)) ≤ a.size :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
        rw [natPoly_coeff, List.getD_eq_default]
        simp only [List.length_map, Array.length_toList]
        exact_mod_cast hN.le
    omega
  rw [toNat_packBits, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ]
  have hlast : (natPoly (a.toList.map toNat)).coeff a.size = 0 := by
    rw [natPoly_coeff, List.getD_eq_default]; simp
  rw [hlast, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [natPoly_coeff, ← pow_mul]
  congr 1
  simp [List.getD, hi]

/-- **The coefficients of a packed product.** -/
theorem getBits_mul_toNat (b : ℕ) (a c : Array AzNat) (M₁ M₂ : ℕ)
    (ha : ∀ x ∈ a, x.toNat ≤ M₁) (hc : ∀ x ∈ c, x.toNat ≤ M₂)
    (hB : (a.size + c.size) * (M₁ * M₂) < 2 ^ b) (x : AzNat)
    (hx : x.toNat = (packBits b a).toNat * (packBits b c).toNat) (k : ℕ) :
    (x.getBits (b * k) (b * k + b)).toNat =
      ∑ i ∈ Finset.range (k + 1),
        (a.toList.map toNat).getD i 0 * (c.toList.map toNat).getD (k - i) 0 := by
  have hLa : ∀ y ∈ a.toList.map toNat, y ≤ M₁ := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact ha d (by simpa using hd)
  have hLc : ∀ y ∈ c.toList.map toNat, y ≤ M₂ := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact hc d (by simpa using hd)
  rw [toNat_getBits, Nat.add_sub_cancel_left, hx, packBits_toNat_eval, packBits_toNat_eval,
    ← eval_mul, pow_mul,
    eval_div_pow_mod _ _ (a.size + c.size - 1)
      (fun i hi => natPoly_mul_coeff_eq_zero _ _ i (by simpa using hi))
      (fun i hi => lt_of_le_of_lt (natPoly_mul_coeff_le _ _ M₁ M₂ hLa hLc i)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB)),
    natPoly_mul_coeff]

theorem le_maxSize_foldl (L : List AzNat) (s : Nat) :
    s ≤ L.foldl (fun m c => max m c.size) s ∧
      ∀ c ∈ L, c.size ≤ L.foldl (fun m c => max m c.size) s := by
  induction L generalizing s with
  | nil => simp
  | cons d L ih =>
    obtain ⟨h1, h2⟩ := ih (max s d.size)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 c hc

theorem size_le_maxSize (a : Array AzNat) (c : AzNat) (hc : c ∈ a) : c.size ≤ maxSize a := by
  unfold maxSize
  rw [← Array.foldl_toList]
  exact (le_maxSize_foldl a.toList 0).2 c (by simpa using hc)

theorem toNat_lt_two_pow_maxSize (a : Array AzNat) (c : AzNat) (hc : c ∈ a) :
    c.toNat < 2 ^ maxSize a := by
  have h := Nat.lt_size_self c.toNat
  rw [size_toNat] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (size_le_maxSize a c hc))

end Azurite.AzNat
