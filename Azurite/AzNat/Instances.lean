/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.Square.Dispatch
public import Azurite.Algorithm.SlidingWindowPow
public import Azurite.Algorithm.AbsSquared
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

namespace Azurite.AzNat

/-- Route `Square.square` to AzNat's dedicated three-way `square` (schoolbook / Karatsuba /
Toom-Cook 3), so exponentiation squares in subquadratic time rather than via a general
multiplication. Overrides the low-priority default `Square` instance. -/
instance instSquareAzNat : Azurite.Square AzNat where
  square := AzNat.square
  square_eq a := toNat_injective (by rw [toNat_square, toNat_mul, pow_two])

/-- `|n|² = n²`, by the dedicated `square`. -/
instance : AbsSquared AzNat AzNat := ⟨AzNat.square⟩

/-- `absSquared` is squaring on `AzNat`. -/
theorem absSquared_eq_square (n : AzNat) : AbsSquared.absSquared n = Square.square n := rfl

/-- `|n|²` has value `n²`. -/
@[simp] theorem toNat_absSquared (n : AzNat) : (AbsSquared.absSquared n).toNat = n.toNat ^ 2 :=
  toNat_square n

instance : CommSemiring AzNat where
  add_assoc a b c := toNat_injective (by simp [toNat_add, Nat.add_assoc])
  zero_add a := toNat_injective (by simp [toNat_add])
  add_zero a := toNat_injective (by simp [toNat_add])
  add_comm a b := toNat_injective (by simp [toNat_add, Nat.add_comm])
  mul_assoc a b c := toNat_injective (by simp [toNat_mul, Nat.mul_assoc])
  one_mul a := toNat_injective (by simp [toNat_mul])
  mul_one a := toNat_injective (by simp [toNat_mul])
  left_distrib a b c := toNat_injective (by simp [toNat_add, toNat_mul, Nat.mul_add])
  right_distrib a b c := toNat_injective (by simp [toNat_add, toNat_mul, Nat.add_mul])
  zero_mul a := toNat_injective (by simp [toNat_mul])
  mul_zero a := toNat_injective (by simp [toNat_mul])
  mul_comm a b := toNat_injective (by simp [toNat_mul, Nat.mul_comm])
  -- The cast `(n : ℕ) : AzNat` is the limb-level `AzNat.ofNat` (the default
  -- `Nat.unaryCast` would be `n` additions of `1`), and `n • a` is one cast
  -- plus one multiplication (the default `nsmulRec` would be `n` additions).
  natCast n := AzNat.ofNat n
  natCast_zero := toNat_injective (by rw [toNat_ofNat, toNat_zero])
  natCast_succ n := toNat_injective (by
    rw [toNat_add, toNat_ofNat, toNat_ofNat, toNat_one])
  nsmul n a := AzNat.ofNat n * a
  nsmul_zero a := toNat_injective (by
    show (AzNat.ofNat 0 * a).toNat = _
    rw [toNat_mul, toNat_ofNat, toNat_zero, Nat.zero_mul])
  nsmul_succ n a := toNat_injective (by
    show (AzNat.ofNat (n + 1) * a).toNat = (AzNat.ofNat n * a + a).toNat
    rw [toNat_add, toNat_mul, toNat_mul, toNat_ofNat, toNat_ofNat, Nat.succ_mul])
  -- Exponentiation `a ^ n` runs the generic sliding-window algorithm (the same one behind
  -- `AzNat.pow`), so it is `O(log n)` multiplications rather than the default `O(n)`, and
  -- `a.pow n = a ^ n` definitionally. The `npow_succ` obligation is discharged by the generic
  -- transport `map_slidingWindowPow` under `toNat`, which needs only `Mul`/`One`/`Square`
  -- (all in scope here), so it goes through while the `Monoid` is still being built.
  npow n a := Azurite.slidingWindowPow a n
  npow_zero _ := rfl
  npow_succ n a := toNat_injective (by
    show (Azurite.slidingWindowPow a (n + 1)).toNat
      = (Azurite.slidingWindowPow a n * a).toNat
    rw [toNat_mul, map_slidingWindowPow AzNat.toNat toNat_one toNat_mul a (n + 1),
        map_slidingWindowPow AzNat.toNat toNat_one toNat_mul a n, pow_succ])

instance : Nontrivial AzNat := ⟨0, 1, fun h => by
  have : (0 : Nat) = 1 := by rw [← toNat_zero, ← toNat_one, h]
  exact absurd this (by decide)⟩

end Azurite.AzNat
