/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Conversion
public import Azurite.AzGaussianRat.Equiv.Parts

@[expose] public section

/-!
# The conversions of `AzGaussianRat` agree with Mathlib

* the embeddings land on `n + 0ω`, `a + 0ω`, `x + 0ω` and `a + bω` in `ℚ(i)`
  (`toGaussianRat_toAzGaussianRat` for each source type);
* each fallible conversion succeeds exactly on the image of the matching embedding
  (`toAzGaussianInt?_eq_some_iff'`, `toAzRat?_eq_some_iff'`, `toAzInt?_eq_some_iff'`,
  `toAzNat?_eq_some_iff'`), stated in `ℚ(i)` by the unprimed `_eq_some_iff` versions;
* so the round trips `toAzRat? q.toAzGaussianRat = some q` etc. hold;
* `toAzRat?_eq_none_iff`: `toAzRat?` fails exactly when the imaginary part is nonzero;
* the `Bool` tests are the `isSome` of the conversions.
-/

namespace Azurite

open AzGaussianRat

@[simp] theorem AzNat.toGaussianRat_toAzGaussianRat (n : AzNat) :
    n.toAzGaussianRat.toGaussianRat = ⟨(n.toNat : ℚ), 0⟩ := by
  ext <;> simp [AzNat.toAzGaussianRat, AzNat.toAzGaussianInt, toInt_toAzInt]

@[simp] theorem AzInt.toGaussianRat_toAzGaussianRat (a : AzInt) :
    a.toAzGaussianRat.toGaussianRat = ⟨(a.toInt : ℚ), 0⟩ := by
  ext <;> simp [AzInt.toAzGaussianRat, AzInt.toAzGaussianInt, AzGaussianInt.ofAzInt]

@[simp] theorem AzGaussianInt.toGaussianRat_toAzGaussianRat (n : AzGaussianInt) :
    n.toAzGaussianRat.toGaussianRat = ⟨(n.re.toInt : ℚ), (n.im.toInt : ℚ)⟩ :=
  toGaussianRat_ofAzGaussianInt n

@[simp] theorem AzRat.toGaussianRat_toAzGaussianRat (q : AzRat) :
    q.toAzGaussianRat.toGaussianRat = ⟨q.toRat, 0⟩ := by
  ext
  · rw [toGaussianRat_re, AzRat.toRat_eq_numInt_div]
    rfl
  · rw [toGaussianRat_im]
    show ((0 : AzInt).toInt : ℚ) / _ = 0
    simp

namespace AzGaussianRat

theorem toAzGaussianInt?_eq_some_iff' (z : AzGaussianRat) (n : AzGaussianInt) :
    z.toAzGaussianInt? = some n ↔ z = n.toAzGaussianRat := by
  unfold toAzGaussianInt?
  constructor
  · intro h
    split_ifs at h with hd
    cases h
    exact ext rfl hd
  · rintro rfl
    rfl

theorem toAzRat?_eq_some_iff' (z : AzGaussianRat) (q : AzRat) :
    z.toAzRat? = some q ↔ z = q.toAzGaussianRat := by
  unfold toAzRat?
  constructor
  · intro h
    split at h
    · rename_i him
      cases h
      exact ext (AzGaussianInt.ext rfl him) rfl
    · cases h
  · rintro rfl
    split
    · exact congrArg some (AzRat.ext rfl rfl rfl)
    · rename_i h; exact absurd rfl h

theorem toAzInt?_eq_some_iff' (z : AzGaussianRat) (a : AzInt) :
    z.toAzInt? = some a ↔ z = a.toAzGaussianRat := by
  unfold toAzInt?
  constructor
  · intro h
    split_ifs at h with hc
    cases h
    exact ext (AzGaussianInt.ext rfl hc.2) hc.1
  · rintro rfl
    rw [ite_eq_left ⟨rfl, rfl⟩]
    rfl

theorem toAzNat?_eq_some_iff' (z : AzGaussianRat) (n : AzNat) :
    z.toAzNat? = some n ↔ z = n.toAzGaussianRat := by
  unfold toAzNat?
  constructor
  · intro h
    split_ifs at h with hc
    cases h
    obtain ⟨hd, him, hs⟩ := hc
    refine ext (AzGaussianInt.ext ?_ him) hd
    show z.num.re = ⟨true, z.num.re.abs, fun _ => rfl⟩
    have key : ∀ r : AzInt, r.sign = true → r = ⟨true, r.abs, fun _ => rfl⟩ := by
      rintro ⟨s, a, h0⟩ (hs : s = true)
      subst hs
      rfl
    exact key _ hs
  · rintro rfl
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
    rfl

/-- **`toAzGaussianInt?` succeeds exactly on the Gaussian integers.** -/
theorem toAzGaussianInt?_eq_some_iff (z : AzGaussianRat) (n : AzGaussianInt) :
    z.toAzGaussianInt? = some n
      ↔ z.toGaussianRat = ⟨(n.re.toInt : ℚ), (n.im.toInt : ℚ)⟩ := by
  rw [toAzGaussianInt?_eq_some_iff', ← toGaussianRat_inj,
    AzGaussianInt.toGaussianRat_toAzGaussianRat]

/-- **`toAzRat?` succeeds exactly on the rationals.** -/
theorem toAzRat?_eq_some_iff (z : AzGaussianRat) (q : AzRat) :
    z.toAzRat? = some q ↔ z.toGaussianRat = ⟨q.toRat, 0⟩ := by
  rw [toAzRat?_eq_some_iff', ← toGaussianRat_inj, AzRat.toGaussianRat_toAzGaussianRat]

/-- **`toAzInt?` succeeds exactly on the integers.** -/
theorem toAzInt?_eq_some_iff (z : AzGaussianRat) (a : AzInt) :
    z.toAzInt? = some a ↔ z.toGaussianRat = ⟨(a.toInt : ℚ), 0⟩ := by
  rw [toAzInt?_eq_some_iff', ← toGaussianRat_inj, AzInt.toGaussianRat_toAzGaussianRat]

/-- **`toAzNat?` succeeds exactly on the natural numbers.** -/
theorem toAzNat?_eq_some_iff (z : AzGaussianRat) (n : AzNat) :
    z.toAzNat? = some n ↔ z.toGaussianRat = ⟨(n.toNat : ℚ), 0⟩ := by
  rw [toAzNat?_eq_some_iff', ← toGaussianRat_inj, AzNat.toGaussianRat_toAzGaussianRat]

@[simp] theorem toAzGaussianInt?_toAzGaussianRat (n : AzGaussianInt) :
    n.toAzGaussianRat.toAzGaussianInt? = some n :=
  (toAzGaussianInt?_eq_some_iff' _ _).mpr rfl

@[simp] theorem toAzRat?_toAzGaussianRat (q : AzRat) : q.toAzGaussianRat.toAzRat? = some q :=
  (toAzRat?_eq_some_iff' _ _).mpr rfl

@[simp] theorem toAzInt?_toAzGaussianRat (a : AzInt) : a.toAzGaussianRat.toAzInt? = some a :=
  (toAzInt?_eq_some_iff' _ _).mpr rfl

@[simp] theorem toAzNat?_toAzGaussianRat (n : AzNat) : n.toAzGaussianRat.toAzNat? = some n :=
  (toAzNat?_eq_some_iff' _ _).mpr rfl

/-- The imaginary part is `0` exactly when the numerator's is. -/
theorem num_im_eq_zero_iff (z : AzGaussianRat) : z.num.im = 0 ↔ z.toGaussianRat.im = 0 := by
  have hd : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast z.den_toNat_ne_zero
  rw [toGaussianRat_im, div_eq_zero_iff, or_iff_left hd, Int.cast_eq_zero]
  constructor
  · rintro h; rw [h]; rfl
  · intro h
    rw [← AzInt.ofInt_toInt z.num.im, h, AzInt.ofInt_zero]

/-- **`toAzRat?` fails exactly when the imaginary part is nonzero.** -/
theorem toAzRat?_eq_none_iff (z : AzGaussianRat) : z.toAzRat? = none ↔ z.toGaussianRat.im ≠ 0 := by
  rw [Ne, ← num_im_eq_zero_iff]
  unfold toAzRat?
  split <;> simp_all

theorem isGaussianInteger_iff (z : AzGaussianRat) :
    z.isGaussianInteger = true ↔ z.toAzGaussianInt?.isSome := by
  unfold isGaussianInteger toAzGaussianInt?
  split_ifs with h <;> simp [h]

theorem isRational_iff (z : AzGaussianRat) : z.isRational = true ↔ z.toAzRat?.isSome := by
  unfold isRational toAzRat?
  split <;> simp_all

theorem isRational_iff_im (z : AzGaussianRat) : z.isRational = true ↔ z.toGaussianRat.im = 0 := by
  rw [isRational, decide_eq_true_iff, num_im_eq_zero_iff]

theorem isInteger_iff (z : AzGaussianRat) : z.isInteger = true ↔ z.toAzInt?.isSome := by
  unfold isInteger toAzInt?
  split_ifs with h
  · simp [h.1, h.2]
  · simp only [Option.isSome_none, Bool.false_eq_true, iff_false, Bool.and_eq_true,
      decide_eq_true_eq]
    exact h

theorem isNatural_iff (z : AzGaussianRat) : z.isNatural = true ↔ z.toAzNat?.isSome := by
  unfold isNatural toAzNat?
  split_ifs with h
  · simp [h.1, h.2.1, h.2.2]
  · simp only [Option.isSome_none, Bool.false_eq_true, iff_false, Bool.and_eq_true,
      decide_eq_true_eq]
    tauto

end AzGaussianRat

end Azurite
