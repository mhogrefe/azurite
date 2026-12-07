/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Basic
public import Azurite.AzInt.Equiv.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

/-!
# `AzGaussianInt ≃ GaussianInt`

The bridge to Mathlib's Gaussian integers `GaussianInt = ℤ√−1`: `toGaussianInt` maps each
component with `AzInt.toInt`, `ofGaussianInt` with `AzInt.ofInt`, and `equivGaussianInt`
packages the two as a bijection. The ring-isomorphism upgrade will follow once the arithmetic is
in place.
-/

namespace Azurite.AzGaussianInt

/-- The Gaussian integer that `z` represents. -/
noncomputable def toGaussianInt (z : AzGaussianInt) : GaussianInt := ⟨z.re.toInt, z.im.toInt⟩

/-- The `AzGaussianInt` representing a Mathlib Gaussian integer. -/
noncomputable def ofGaussianInt (z : GaussianInt) : AzGaussianInt :=
  ⟨AzInt.ofInt z.re, AzInt.ofInt z.im⟩

@[simp] theorem toGaussianInt_re (z : AzGaussianInt) : z.toGaussianInt.re = z.re.toInt := rfl

@[simp] theorem toGaussianInt_im (z : AzGaussianInt) : z.toGaussianInt.im = z.im.toInt := rfl

@[simp] theorem ofGaussianInt_re (z : GaussianInt) : (ofGaussianInt z).re = AzInt.ofInt z.re :=
  rfl

@[simp] theorem ofGaussianInt_im (z : GaussianInt) : (ofGaussianInt z).im = AzInt.ofInt z.im :=
  rfl

theorem toGaussianInt_ofGaussianInt (z : GaussianInt) : toGaussianInt (ofGaussianInt z) = z := by
  ext
  · exact AzInt.toInt_ofInt z.re
  · exact AzInt.toInt_ofInt z.im

theorem ofGaussianInt_toGaussianInt (z : AzGaussianInt) : ofGaussianInt (toGaussianInt z) = z := by
  ext
  · exact AzInt.ofInt_toInt z.re
  · exact AzInt.ofInt_toInt z.im

/-- **`AzGaussianInt` is equivalent to Mathlib's `GaussianInt`.** -/
noncomputable def equivGaussianInt : AzGaussianInt ≃ GaussianInt where
  toFun := toGaussianInt
  invFun := ofGaussianInt
  left_inv := ofGaussianInt_toGaussianInt
  right_inv := toGaussianInt_ofGaussianInt

@[simp] theorem equivGaussianInt_apply (z : AzGaussianInt) :
    equivGaussianInt z = toGaussianInt z := rfl

@[simp] theorem equivGaussianInt_symm_apply (z : GaussianInt) :
    equivGaussianInt.symm z = ofGaussianInt z := rfl

theorem toGaussianInt_injective : Function.Injective toGaussianInt :=
  equivGaussianInt.injective

theorem toGaussianInt_inj {z w : AzGaussianInt} : toGaussianInt z = toGaussianInt w ↔ z = w :=
  toGaussianInt_injective.eq_iff

@[simp] theorem toGaussianInt_zero : toGaussianInt 0 = 0 := by
  ext <;> exact AzInt.toInt_zero

@[simp] theorem toGaussianInt_one : toGaussianInt 1 = 1 := by
  ext
  · exact AzInt.toInt_one
  · exact AzInt.toInt_zero

@[simp] theorem toGaussianInt_i : toGaussianInt i = ⟨0, 1⟩ := by
  ext
  · exact AzInt.toInt_zero
  · exact AzInt.toInt_one

@[simp] theorem toGaussianInt_ofAzInt (a : AzInt) : toGaussianInt (ofAzInt a) = (a.toInt : ℤ) := by
  ext
  · show a.toInt = ((a.toInt : ℤ) : GaussianInt).re
    simp
  · show (0 : AzInt).toInt = ((a.toInt : ℤ) : GaussianInt).im
    simp

end Azurite.AzGaussianInt
