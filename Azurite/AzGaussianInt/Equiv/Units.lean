/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Units
public import Azurite.AzGaussianInt.Equiv.Arith
public import Azurite.AzGaussianInt.Equiv.Unary
public import Azurite.AzInt.Equiv.Compare
public import Azurite.AzNat.Equiv.Compare

@[expose] public section

/-!
# Specifications of the unit operations and of the order

* `toGaussianInt_mulI`, `toGaussianInt_divI`, `toGaussianInt_mulIPow`: the products with `i`, `−i`, `i^k`.
* `IsCanonical z`: `z = 0`, or `0 < re` and `−re < im ≤ re`.  `canonicalizeUnit_isCanonical`, and
  `IsCanonical.eq_of_mulIPow`: a canonical form has no other canonical associate.
* `lexLe_iff`: the order in terms of integers.
-/

namespace Azurite.AzGaussianInt

/-- The parts as integers. -/
theorem ext_toInt {z w : AzGaussianInt} (h1 : z.re.toInt = w.re.toInt) (h2 : z.im.toInt = w.im.toInt) : z = w :=
  AzGaussianInt.ext (AzInt.toInt_injective h1) (AzInt.toInt_injective h2)

@[simp] theorem mulI_re (z : AzGaussianInt) : (mulI z).re.toInt = -z.im.toInt := AzInt.toInt_neg _
@[simp] theorem mulI_im (z : AzGaussianInt) : (mulI z).im.toInt = z.re.toInt := rfl
@[simp] theorem divI_re (z : AzGaussianInt) : (divI z).re.toInt = z.im.toInt := rfl
@[simp] theorem divI_im (z : AzGaussianInt) : (divI z).im.toInt = -z.re.toInt := AzInt.toInt_neg _
@[simp] theorem neg_re_toInt (z : AzGaussianInt) : (-z).re.toInt = -z.re.toInt := AzInt.toInt_neg _
@[simp] theorem neg_im_toInt (z : AzGaussianInt) : (-z).im.toInt = -z.im.toInt := AzInt.toInt_neg _

theorem toGaussianInt_mulI (z : AzGaussianInt) : (mulI z).toGaussianInt = ⟨0, 1⟩ * z.toGaussianInt := by
  ext <;> simp

theorem toGaussianInt_divI (z : AzGaussianInt) : (divI z).toGaussianInt = ⟨0, -1⟩ * z.toGaussianInt := by
  ext <;> simp

/-- The parts of `i^k z`. -/
theorem mulIPow_cases (z : AzGaussianInt) (k : ℕ) :
    (k % 4 = 0 ∧ mulIPow z k = z) ∨ (k % 4 = 1 ∧ mulIPow z k = mulI z) ∨ (k % 4 = 2 ∧ mulIPow z k = -z) ∨
      (k % 4 = 3 ∧ mulIPow z k = divI z) := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  unfold mulIPow
  rcases h with h | h | h | h <;> rw [h] <;> simp

theorem toGaussianInt_mulIPow (z : AzGaussianInt) (k : ℕ) :
    (mulIPow z k).toGaussianInt = (⟨0, 1⟩ : GaussianInt) ^ k * z.toGaussianInt := by
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
    ext <;> simp [pow_succ]
  have hk : (⟨0, 1⟩ : GaussianInt) ^ k = (⟨0, 1⟩ : GaussianInt) ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hi4, one_pow, one_mul]
  rw [hk]
  rcases mulIPow_cases z k with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h, e]
  · simp
  · rw [toGaussianInt_mulI, pow_one]
  · rw [toGaussianInt_neg]; ext <;> simp [pow_succ]
  · rw [toGaussianInt_divI]; ext <;> simp [pow_succ]

/-- **Canonical unit form**: `z = 0`, or a positive real part and an imaginary part in `(−re, re]`. -/
def IsCanonical (z : AzGaussianInt) : Prop :=
  z = 0 ∨ (0 < z.re.toInt ∧ -z.re.toInt < z.im.toInt ∧ z.im.toInt ≤ z.re.toInt)

theorem eq_zero_iff_toInt (z : AzGaussianInt) : z = 0 ↔ z.re.toInt = 0 ∧ z.im.toInt = 0 :=
  ⟨fun h => by rw [h]; exact ⟨AzInt.toInt_zero, AzInt.toInt_zero⟩,
    fun h => ext_toInt (h.1.trans AzInt.toInt_zero.symm) (h.2.trans AzInt.toInt_zero.symm)⟩

/-- The exponent in terms of integers. -/
theorem canonicalUnitIPow_eq (z : AzGaussianInt) : canonicalUnitIPow z =
    if z.re.toInt = z.im.toInt then (if z.re.toInt < 0 then 2 else 0)
    else if z.im.toInt < z.re.toInt then (if z.re.toInt.natAbs ≤ z.im.toInt.natAbs then 1 else 0)
    else (if z.re.toInt.natAbs ≤ z.im.toInt.natAbs then 3 else 2) := by
  have habs : (AzNat.compare z.re.abs z.im.abs != .gt) = decide (z.re.toInt.natAbs ≤ z.im.toInt.natAbs) := by
    rw [AzNat.compare_eq_compare_toNat, AzInt.toNat_abs, AzInt.toNat_abs]
    rcases lt_trichotomy z.re.abs.toNat z.im.abs.toNat with h | h | h
    · rw [compare_lt_iff_lt.mpr h]; simp [h.le]
    · rw [compare_eq_iff_eq.mpr h]; simp [h.le]
    · rw [compare_gt_iff_gt.mpr h]; simp [h]
  have hsign : z.re.sign = true ↔ 0 ≤ z.re.toInt := by
    unfold AzInt.toInt
    cases hs : z.re.sign
    · have : z.re.abs ≠ 0 := fun h => by have := z.re.zero_sign h; rw [hs] at this; exact absurd this (by simp)
      have : z.re.abs.toNat ≠ 0 := fun h => this ((AzNat.eq_zero_iff_toNat _).mpr h)
      simp; omega
    · simp
  unfold canonicalUnitIPow
  rw [AzInt.compare_eq_compare_toInt, habs]
  rcases lt_trichotomy z.re.toInt z.im.toInt with h | h | h
  · rw [compare_lt_iff_lt.mpr h]
    simp only [h.ne, ↓reduceIte, not_lt.mpr h.le]
    split_ifs <;> simp_all
  · rw [compare_eq_iff_eq.mpr h]
    simp only [h, ↓reduceIte]
    by_cases hs : z.re.sign = true
    · rw [ite_eq_left hs, ite_eq_right (by rw [← h]; exact not_lt.mpr (hsign.mp hs))]
    · rw [ite_eq_right hs, ite_eq_left (by rw [← h]; exact not_le.mp (fun h' => hs (hsign.mpr h')))]
  · rw [compare_gt_iff_gt.mpr h]
    simp only [h.ne', ↓reduceIte, h]
    split_ifs <;> simp_all

/-- The parts of the canonical associate. -/
theorem canonicalizeUnit_parts (z : AzGaussianInt) :
    (canonicalizeUnit z).re.toInt = (if z.re.toInt = z.im.toInt then (if z.re.toInt < 0 then -z.re.toInt else z.re.toInt)
      else if z.im.toInt < z.re.toInt then (if z.re.toInt.natAbs ≤ z.im.toInt.natAbs then -z.im.toInt else z.re.toInt)
      else (if z.re.toInt.natAbs ≤ z.im.toInt.natAbs then z.im.toInt else -z.re.toInt)) ∧
    (canonicalizeUnit z).im.toInt = (if z.re.toInt = z.im.toInt then (if z.re.toInt < 0 then -z.im.toInt else z.im.toInt)
      else if z.im.toInt < z.re.toInt then (if z.re.toInt.natAbs ≤ z.im.toInt.natAbs then z.re.toInt else z.im.toInt)
      else (if z.re.toInt.natAbs ≤ z.im.toInt.natAbs then -z.re.toInt else -z.im.toInt)) := by
  unfold canonicalizeUnit
  rw [canonicalUnitIPow_eq]
  split_ifs <;> simp [mulIPow]

/-- **The canonical associate is in canonical unit form.** -/
theorem canonicalizeUnit_isCanonical (z : AzGaussianInt) : IsCanonical (canonicalizeUnit z) := by
  obtain ⟨h1, h2⟩ := canonicalizeUnit_parts z
  unfold IsCanonical
  rw [eq_zero_iff_toInt, h1, h2]
  split_ifs <;> omega

/-- A canonical form is its own canonical associate. -/
theorem IsCanonical.canonicalizeUnit_eq {z : AzGaussianInt} (h : IsCanonical z) : canonicalizeUnit z = z := by
  obtain ⟨h1, h2⟩ := canonicalizeUnit_parts z
  rcases h with rfl | h
  · rfl
  · apply ext_toInt
    · rw [h1]; split_ifs <;> omega
    · rw [h2]; split_ifs <;> omega

/-- **Associates have the same canonical form.** -/
theorem canonicalizeUnit_mulIPow (z : AzGaussianInt) (k : ℕ) : canonicalizeUnit (mulIPow z k) = canonicalizeUnit z := by
  obtain ⟨h1, h2⟩ := canonicalizeUnit_parts z
  obtain ⟨h3, h4⟩ := canonicalizeUnit_parts (mulIPow z k)
  apply ext_toInt
  · rw [h1, h3]
    rcases mulIPow_cases z k with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      simp only [mulI_re, mulI_im, divI_re, divI_im, neg_re_toInt, neg_im_toInt] <;> split_ifs <;> omega
  · rw [h2, h4]
    rcases mulIPow_cases z k with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      simp only [mulI_re, mulI_im, divI_re, divI_im, neg_re_toInt, neg_im_toInt] <;> split_ifs <;> omega

/-- The order in terms of integers. -/
theorem lexLe_iff (z w : AzGaussianInt) : lexLe z w = true ↔
    z.re.toInt < w.re.toInt ∨ (z.re.toInt = w.re.toInt ∧ z.im.toInt ≤ w.im.toInt) := by
  unfold lexLe lexCompare
  rw [AzInt.compare_eq_compare_toInt, AzInt.compare_eq_compare_toInt]
  rcases lt_trichotomy z.re.toInt w.re.toInt with h | h | h
  · rw [compare_lt_iff_lt.mpr h]; simp [h]
  · rw [compare_eq_iff_eq.mpr h, Ordering.then]
    simp only [h, lt_self_iff_false, true_and, false_or, bne_iff_ne, ne_eq]
    exact compare_le_iff_le
  · rw [compare_gt_iff_gt.mpr h]; simp [Ordering.then]; omega

end Azurite.AzGaussianInt
