/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Conversion
public import Azurite.AzGaussianInt.Equiv.Basic

@[expose] public section

/-!
# The conversions between `AzGaussianInt`, `AzNat` and `AzInt` agree with Mathlib

* `toGaussianInt_toAzGaussianInt`: a natural or an integer goes to its cast in `GaussianInt`;
* `toAzInt?_eq_some_iff`: `toAzInt? z = some a` exactly when `z` is the integer `a`;
* `toAzNat?_eq_some_iff`: `toAzNat? z = some n` exactly when `z` is the natural number `n`;
* `toAzInt?_eq_none_iff`, `toAzNat?_eq_none_iff`: the failure conditions, `im ≠ 0` and
  (`im ≠ 0` or `re < 0`);
* the round trips `toAzInt?_toAzGaussianInt`, `toAzNat?_toAzGaussianInt`.
-/

namespace Azurite

theorem AzNat.toGaussianInt_toAzGaussianInt (n : AzNat) :
    n.toAzGaussianInt.toGaussianInt = (n.toNat : GaussianInt) := by
  ext
  · show (n.toNat : ℤ) = ((n.toNat : GaussianInt)).re
    simp
  · show (0 : AzInt).toInt = ((n.toNat : GaussianInt)).im
    simp

theorem AzInt.toGaussianInt_toAzGaussianInt (a : AzInt) :
    a.toAzGaussianInt.toGaussianInt = (a.toInt : GaussianInt) :=
  AzGaussianInt.toGaussianInt_ofAzInt a

namespace AzGaussianInt

theorem im_eq_zero_iff (z : AzGaussianInt) : z.im = 0 ↔ z.toGaussianInt.im = 0 := by
  rw [toGaussianInt_im]
  constructor
  · rintro h; rw [h]; exact AzInt.toInt_zero
  · intro h
    rw [← AzInt.ofInt_toInt z.im, h, AzInt.ofInt_zero]

theorem sign_eq_true_iff (a : AzInt) : a.sign = true ↔ 0 ≤ a.toInt := by
  unfold AzInt.toInt
  by_cases h : a.sign
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]
    have h0 : a.abs ≠ 0 := fun h0 => h (a.zero_sign h0)
    have h1 : a.abs.toNat ≠ 0 := fun h1 =>
      h0 (AzNat.toNat_injective (h1.trans AzNat.toNat_zero.symm))
    simp only [h, Bool.false_eq_true, false_iff, not_le, Left.neg_neg_iff]
    exact_mod_cast Nat.pos_of_ne_zero h1

theorem toInt_of_sign {a : AzInt} (h : a.sign = true) : a.toInt = (a.abs.toNat : ℤ) := by
  unfold AzInt.toInt; rw [ite_eq_left h]

/-- **`toAzInt?` succeeds exactly on the integers.** -/
theorem toAzInt?_eq_some_iff (z : AzGaussianInt) (a : AzInt) :
    z.toAzInt? = some a ↔ z.toGaussianInt = (a.toInt : GaussianInt) := by
  unfold toAzInt?
  constructor
  · intro h
    split_ifs at h with h0
    cases h
    ext
    · simp
    · simp [toGaussianInt_im, h0]
  · intro h
    have hre : z.re.toInt = a.toInt := by
      have := congrArg Zsqrtd.re h; simpa using this
    have him : z.toGaussianInt.im = 0 := by
      have := congrArg Zsqrtd.im h; simpa using this
    rw [ite_eq_left ((im_eq_zero_iff z).mpr him), ← AzInt.ofInt_toInt z.re, hre,
      AzInt.ofInt_toInt]

theorem toAzInt?_eq_none_iff (z : AzGaussianInt) : z.toAzInt? = none ↔ z.toGaussianInt.im ≠ 0 := by
  unfold toAzInt?
  rw [Ne, ← im_eq_zero_iff]
  split_ifs with h <;> simp [h]

/-- **`toAzNat?` succeeds exactly on the natural numbers.** -/
theorem toAzNat?_eq_some_iff (z : AzGaussianInt) (n : AzNat) :
    z.toAzNat? = some n ↔ z.toGaussianInt = (n.toNat : GaussianInt) := by
  unfold toAzNat?
  constructor
  · intro h
    split_ifs at h with h0
    cases h
    ext
    · simp [toInt_of_sign h0.2]
    · simp [h0.1]
  · intro h
    have hre : z.re.toInt = n.toNat := by
      have := congrArg Zsqrtd.re h; simpa using this
    have him : z.toGaussianInt.im = 0 := by
      have := congrArg Zsqrtd.im h; simpa using this
    have hs : z.re.sign = true := (sign_eq_true_iff z.re).mpr (by rw [hre]; positivity)
    rw [ite_eq_left ⟨(im_eq_zero_iff z).mpr him, hs⟩]
    congr 1
    apply AzNat.toNat_injective
    have := toInt_of_sign hs
    omega

theorem toAzNat?_eq_none_iff (z : AzGaussianInt) :
    z.toAzNat? = none ↔ z.toGaussianInt.im ≠ 0 ∨ z.toGaussianInt.re < 0 := by
  unfold toAzNat?
  rw [Ne, ← im_eq_zero_iff, toGaussianInt_re, ← not_le, ← sign_eq_true_iff, ← not_and_or]
  split_ifs with h <;> simp [h]

theorem toAzInt?_toAzGaussianInt (a : AzInt) : a.toAzGaussianInt.toAzInt? = some a := rfl

theorem toAzNat?_toAzGaussianInt (n : AzNat) : n.toAzGaussianInt.toAzNat? = some n := rfl

theorem isInteger_iff (z : AzGaussianInt) : z.isInteger = true ↔ z.toGaussianInt.im = 0 := by
  rw [isInteger, decide_eq_true_iff, im_eq_zero_iff]

theorem isNatural_iff (z : AzGaussianInt) :
    z.isNatural = true ↔ z.toGaussianInt.im = 0 ∧ 0 ≤ z.toGaussianInt.re := by
  rw [isNatural, Bool.and_eq_true, decide_eq_true_iff, im_eq_zero_iff, sign_eq_true_iff,
    toGaussianInt_re]

theorem isInteger_iff_toAzInt? (z : AzGaussianInt) : z.isInteger = true ↔ z.toAzInt?.isSome := by
  unfold isInteger toAzInt?
  split_ifs with h <;> simp [h]

theorem isNatural_iff_toAzNat? (z : AzGaussianInt) : z.isNatural = true ↔ z.toAzNat?.isSome := by
  unfold isNatural toAzNat?
  split_ifs with h
  · simp [h.1, h.2]
  · simp only [Option.isSome_none, Bool.false_eq_true, iff_false, Bool.and_eq_true,
      decide_eq_true_eq]
    exact h

end AzGaussianInt

end Azurite
