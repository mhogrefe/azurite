/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Equiv.Pow
public import Mathlib.Algebra.Ring.Equiv

@[expose] public section

/-!
# `AzGaussianInt` is a commutative ring, isomorphic to `GaussianInt`

The `CommRing` structure is pulled back along the injection `toGaussianInt`, and
`ringEquivGaussianInt : AzGaussianInt ≃+* GaussianInt` bundles the bijection `equivGaussianInt`
with `toGaussianInt_add` and `toGaussianInt_mul`, so Mathlib's `map_*` lemmas apply.

`n • z` and `k • z` are one cast and one multiplication, and `z ^ n` is `pow z n`, sliding-window
exponentiation (`O(log n)` squarings and multiplications).
-/

namespace Azurite.AzGaussianInt

instance : CommRing AzGaussianInt where
  add_assoc a b c := toGaussianInt_injective (by simp [add_assoc])
  zero_add a := toGaussianInt_injective (by simp)
  add_zero a := toGaussianInt_injective (by simp)
  add_comm a b := toGaussianInt_injective (by simp [add_comm])
  mul_assoc a b c := toGaussianInt_injective (by simp [mul_assoc])
  one_mul a := toGaussianInt_injective (by simp)
  mul_one a := toGaussianInt_injective (by simp)
  left_distrib a b c := toGaussianInt_injective (by simp [mul_add])
  right_distrib a b c := toGaussianInt_injective (by simp [add_mul])
  zero_mul a := toGaussianInt_injective (by simp)
  mul_zero a := toGaussianInt_injective (by simp)
  mul_comm a b := toGaussianInt_injective (by simp [mul_comm])
  neg_add_cancel a := toGaussianInt_injective (by simp)
  sub_eq_add_neg a b := toGaussianInt_injective (by simp [sub_eq_add_neg])
  natCast_zero := toGaussianInt_injective (by simp)
  natCast_succ n := toGaussianInt_injective (by simp)
  intCast_ofNat n := toGaussianInt_injective (by simp)
  intCast_negSucc n := toGaussianInt_injective (by simp [Int.negSucc_eq])
  -- `n • z` / `k • z` are one cast plus one multiplication (the default
  -- `nsmulRec`/`zsmulRec` would be `n` additions).
  nsmul n z := (n : AzGaussianInt) * z
  nsmul_zero z := toGaussianInt_injective (by
    show (((0 : ℕ) : AzGaussianInt) * z).toGaussianInt = _
    simp)
  nsmul_succ n z := toGaussianInt_injective (by
    show (((n + 1 : ℕ) : AzGaussianInt) * z).toGaussianInt
      = (((n : ℕ) : AzGaussianInt) * z + z).toGaussianInt
    simp [add_mul])
  zsmul k z := (k : AzGaussianInt) * z
  zsmul_zero' z := toGaussianInt_injective (by
    show (((0 : ℤ) : AzGaussianInt) * z).toGaussianInt = _
    simp)
  zsmul_succ' n z := toGaussianInt_injective (by
    show ((((n + 1 : ℕ) : ℤ) : AzGaussianInt) * z).toGaussianInt
      = ((((n : ℕ) : ℤ) : AzGaussianInt) * z + z).toGaussianInt
    simp [add_mul])
  zsmul_neg' n z := toGaussianInt_injective (by
    show (((Int.negSucc n) : AzGaussianInt) * z).toGaussianInt
      = (-((((n + 1 : ℕ) : ℤ) : AzGaussianInt) * z)).toGaussianInt
    simp [Int.negSucc_eq, add_mul])
  -- `z ^ n` is sliding-window exponentiation; `z.pow n = z ^ n` by `rfl`.
  npow n z := z.pow n
  npow_zero z := pow_zero' z
  npow_succ n z := pow_succ' z n

/-- `toGaussianInt` bundled as a ring equivalence `AzGaussianInt ≃+* GaussianInt`. -/
noncomputable def ringEquivGaussianInt : AzGaussianInt ≃+* GaussianInt :=
  { equivGaussianInt with
    map_add' := toGaussianInt_add
    map_mul' := toGaussianInt_mul }

theorem pow_eq (z : AzGaussianInt) (n : ℕ) : z.pow n = z ^ n := rfl

@[simp] theorem toGaussianInt_pow' (z : AzGaussianInt) (n : ℕ) :
    (z ^ n).toGaussianInt = z.toGaussianInt ^ n :=
  toGaussianInt_pow z n

@[simp] theorem ringEquivGaussianInt_apply (z : AzGaussianInt) :
    ringEquivGaussianInt z = toGaussianInt z := rfl

@[simp] theorem ringEquivGaussianInt_symm_apply (z : GaussianInt) :
    ringEquivGaussianInt.symm z = ofGaussianInt z := rfl

/-- `toGaussianInt` bundled as a ring homomorphism `AzGaussianInt →+* GaussianInt`. -/
noncomputable def toGaussianIntRingHom : AzGaussianInt →+* GaussianInt :=
  ringEquivGaussianInt.toRingHom

@[simp] theorem toGaussianIntRingHom_apply (z : AzGaussianInt) :
    toGaussianIntRingHom z = toGaussianInt z := rfl

instance : Nontrivial AzGaussianInt := ringEquivGaussianInt.toEquiv.nontrivial

instance : IsDomain AzGaussianInt := ringEquivGaussianInt.toMulEquiv.isDomain_iff.mpr inferInstance

end Azurite.AzGaussianInt
