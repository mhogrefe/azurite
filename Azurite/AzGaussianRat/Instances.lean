/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Equiv.Pow
public import Azurite.AzGaussianRat.Equiv.Conversion
public import Mathlib.Algebra.Ring.Equiv

@[expose] public section

/-!
# `AzGaussianRat` is a field, isomorphic to `ℚ(i)`

The natural and integer casts embed through `AzNat` and `AzInt` (denominator `1`). The `Field`
structure is pulled back along the injection `toGaussianRat`, and
`ringEquivGaussianRat : AzGaussianRat ≃+* GaussianRat` bundles the bijection `equivGaussianRat`
with `toGaussianRat_add` and `toGaussianRat_mul`, so Mathlib's `map_*` lemmas apply (including
`map_inv₀` and `map_div₀`).

The rational casts go through `AzRat.ofRat` (no gcd: `ℚ` is already reduced). `n • z`, `k • z`
and `q • z` are one cast and one multiplication. `z ^ (k : ℕ)` is `pow` and `z ^ (k : ℤ)` is
`zpow` (`AzGaussianRat/Pow.lean`): the power of the numerator and of the denominator, reduced
once, and for `k < 0` the formula `(conj n)ᵏ·dᵏ/(|n|²)ᵏ`.
-/

namespace Azurite.AzGaussianRat

/-- The natural number `n` as a Gaussian rational. -/
instance : NatCast AzGaussianRat := ⟨fun n => (AzNat.ofNat n).toAzGaussianRat⟩

/-- The integer `k` as a Gaussian rational. -/
instance : IntCast AzGaussianRat := ⟨fun k => (AzInt.ofInt k).toAzGaussianRat⟩

@[simp] theorem toGaussianRat_natCast (n : ℕ) : (n : AzGaussianRat).toGaussianRat = n := by
  show (AzNat.ofNat n).toAzGaussianRat.toGaussianRat = _
  rw [AzNat.toGaussianRat_toAzGaussianRat, AzNat.toNat_ofNat]
  ext
  · rw [QuadraticAlgebra.re_natCast]
  · rw [QuadraticAlgebra.im_natCast]

@[simp] theorem toGaussianRat_intCast (k : ℤ) : (k : AzGaussianRat).toGaussianRat = k := by
  show (AzInt.ofInt k).toAzGaussianRat.toGaussianRat = _
  rw [AzInt.toGaussianRat_toAzGaussianRat, AzInt.toInt_ofInt]
  ext
  · rw [QuadraticAlgebra.re_intCast]
  · rw [QuadraticAlgebra.im_intCast]

instance instField : Field AzGaussianRat where
  add_assoc a b c := toGaussianRat_injective (by simp [add_assoc])
  zero_add a := toGaussianRat_injective (by simp)
  add_zero a := toGaussianRat_injective (by simp)
  add_comm a b := toGaussianRat_injective (by simp [add_comm])
  mul_assoc a b c := toGaussianRat_injective (by simp [mul_assoc])
  one_mul a := toGaussianRat_injective (by simp)
  mul_one a := toGaussianRat_injective (by simp)
  left_distrib a b c := toGaussianRat_injective (by simp [mul_add])
  right_distrib a b c := toGaussianRat_injective (by simp [add_mul])
  zero_mul a := toGaussianRat_injective (by simp)
  mul_zero a := toGaussianRat_injective (by simp)
  mul_comm a b := toGaussianRat_injective (by simp [mul_comm])
  neg_add_cancel a := toGaussianRat_injective (by simp)
  sub_eq_add_neg a b := toGaussianRat_injective (by simp [sub_eq_add_neg])
  natCast_zero := toGaussianRat_injective (by simp)
  natCast_succ n := toGaussianRat_injective (by simp)
  intCast_ofNat n := toGaussianRat_injective (by simp)
  intCast_negSucc n := toGaussianRat_injective (by simp [Int.negSucc_eq])
  nsmul n z := (n : AzGaussianRat) * z
  nsmul_zero z := toGaussianRat_injective (by
    show (((0 : ℕ) : AzGaussianRat) * z).toGaussianRat = _
    simp)
  nsmul_succ n z := toGaussianRat_injective (by
    show (((n + 1 : ℕ) : AzGaussianRat) * z).toGaussianRat
      = (((n : ℕ) : AzGaussianRat) * z + z).toGaussianRat
    simp [add_mul])
  zsmul k z := (k : AzGaussianRat) * z
  zsmul_zero' z := toGaussianRat_injective (by
    show (((0 : ℤ) : AzGaussianRat) * z).toGaussianRat = _
    simp)
  zsmul_succ' n z := toGaussianRat_injective (by
    show ((((n + 1 : ℕ) : ℤ) : AzGaussianRat) * z).toGaussianRat
      = ((((n : ℕ) : ℤ) : AzGaussianRat) * z + z).toGaussianRat
    simp [add_mul])
  zsmul_neg' n z := toGaussianRat_injective (by
    show (((Int.negSucc n) : AzGaussianRat) * z).toGaussianRat
      = (-((((n + 1 : ℕ) : ℤ) : AzGaussianRat) * z)).toGaussianRat
    simp [Int.negSucc_eq, add_mul])
  npow n z := z.pow n
  npow_zero z := toGaussianRat_injective (by
    show (z.pow 0).toGaussianRat = _
    rw [toGaussianRat_pow, pow_zero, toGaussianRat_one])
  npow_succ n z := toGaussianRat_injective (by
    show (z.pow (n + 1)).toGaussianRat = (z.pow n * z).toGaussianRat
    rw [toGaussianRat_pow, toGaussianRat_mul, toGaussianRat_pow, pow_succ])
  zpow k z := z.zpow k
  zpow_zero' z := toGaussianRat_injective (by
    show (z.zpow 0).toGaussianRat = _
    rw [toGaussianRat_zpow, zpow_zero, toGaussianRat_one])
  zpow_succ' n z := toGaussianRat_injective (by
    show (z.zpow (n.succ : ℤ)).toGaussianRat = (z.zpow (n : ℤ) * z).toGaussianRat
    rw [toGaussianRat_mul, toGaussianRat_zpow, toGaussianRat_zpow, zpow_natCast, zpow_natCast,
      pow_succ])
  zpow_neg' n z := toGaussianRat_injective (by
    show (z.zpow (Int.negSucc n)).toGaussianRat = (z.zpow (n.succ : ℤ))⁻¹.toGaussianRat
    rw [toGaussianRat_inv, toGaussianRat_zpow, toGaussianRat_zpow, zpow_negSucc, zpow_natCast])
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg toGaussianRat h
    rw [toGaussianRat_zero, toGaussianRat_one] at this
    exact zero_ne_one this⟩
  inv_zero := toGaussianRat_injective (by simp)
  mul_inv_cancel a ha := toGaussianRat_injective (by
    rw [toGaussianRat_mul, toGaussianRat_inv, toGaussianRat_one]
    refine mul_inv_cancel₀ fun h => ha (toGaussianRat_injective ?_)
    rw [h, toGaussianRat_zero])
  div_eq_mul_inv a b := toGaussianRat_injective (by simp [div_eq_mul_inv])
  nnratCast q := (AzRat.ofRat (q : ℚ)).toAzGaussianRat
  ratCast q := (AzRat.ofRat q).toAzGaussianRat
  nnratCast_def q := toGaussianRat_injective (by
    show (AzRat.ofRat (q : ℚ)).toAzGaussianRat.toGaussianRat = _
    rw [AzRat.toGaussianRat_toAzGaussianRat, AzRat.toRat_ofRat, toGaussianRat_div,
      toGaussianRat_natCast, toGaussianRat_natCast, ← NNRat.cast_def]
    ext
    · exact (QuadraticAlgebra.re_nnratCast q).symm
    · exact (QuadraticAlgebra.im_nnratCast q).symm)
  ratCast_def q := toGaussianRat_injective (by
    show (AzRat.ofRat q).toAzGaussianRat.toGaussianRat = _
    rw [AzRat.toGaussianRat_toAzGaussianRat, AzRat.toRat_ofRat, toGaussianRat_div,
      toGaussianRat_intCast, toGaussianRat_natCast, ← Rat.cast_def]
    ext
    · exact (QuadraticAlgebra.re_ratCast q).symm
    · exact (QuadraticAlgebra.im_ratCast q).symm)
  nnqsmul q z := (AzRat.ofRat (q : ℚ)).toAzGaussianRat * z
  qsmul q z := (AzRat.ofRat q).toAzGaussianRat * z

theorem pow_eq (z : AzGaussianRat) (n : ℕ) : z.pow n = z ^ n := rfl

theorem zpow_eq (z : AzGaussianRat) (k : ℤ) : z.zpow k = z ^ k := rfl

@[simp] theorem toGaussianRat_zpow' (z : AzGaussianRat) (k : ℤ) :
    (z ^ k).toGaussianRat = z.toGaussianRat ^ k :=
  toGaussianRat_zpow z k

@[simp] theorem toGaussianRat_pow' (z : AzGaussianRat) (n : ℕ) :
    (z ^ n).toGaussianRat = z.toGaussianRat ^ n :=
  toGaussianRat_pow z n

/-- `toGaussianRat` bundled as a ring equivalence `AzGaussianRat ≃+* ℚ(i)`. -/
def ringEquivGaussianRat : AzGaussianRat ≃+* GaussianRat :=
  { equivGaussianRat with
    map_add' := toGaussianRat_add
    map_mul' := toGaussianRat_mul }

@[simp] theorem ringEquivGaussianRat_apply (z : AzGaussianRat) :
    ringEquivGaussianRat z = toGaussianRat z := rfl

@[simp] theorem ringEquivGaussianRat_symm_apply (q : GaussianRat) :
    ringEquivGaussianRat.symm q = ofGaussianRat q := rfl

end Azurite.AzGaussianRat
