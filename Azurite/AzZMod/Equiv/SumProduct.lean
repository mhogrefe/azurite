/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.SumProduct
public import Azurite.AzZMod.Equiv.RingEquiv
public import Azurite.AzNat.Equiv.SumProduct

@[expose] public section

/-!
# Correctness of `AzZMod.sum` and `AzZMod.product`

`toZMod_sum`, `toZMod_product`: the images in `ZMod m` are the sum and the product of the
images; `sum_eq`, `product_eq`: in the ring `AzZMod m` they are `List.sum` and
`List.prod`.  The Montgomery path (`toZMod_productMont`): the fold of residues read as
Montgomery forms, started from the form of `Rⁿ`, represents `Rⁿ ∏ (xᵢ R⁻¹) = ∏ xᵢ`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

theorem toZMod_foldl_add [NeZero m.toNat] (l : List (AzZMod m)) (a : AzZMod m) :
    toZMod (l.foldl (· + ·) a) = toZMod a + (l.map toZMod).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, toZMod_add, List.map_cons, List.sum_cons, add_assoc]

/-- **The sum is the sum of the residues.** -/
theorem toZMod_sum [NeZero m.toNat] (l : List (AzZMod m)) :
    toZMod (sum l) = (l.map toZMod).sum := by
  unfold sum
  split_ifs
  · rw [toZMod_ofAzNat, AzNat.toNat_sum, Nat.cast_list_sum, List.map_map, List.map_map]
    rfl
  · rw [toZMod_foldl_add, toZMod_zero, zero_add]

theorem toZMod_foldl_mul [NeZero m.toNat] (l : List (AzZMod m)) (a : AzZMod m) :
    toZMod (l.foldl (· * ·) a) = toZMod a * (l.map toZMod).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, toZMod_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- The Montgomery fold: `Mont.toZMod` of the fold is that of the start times the residues,
each divided by `R`. -/
theorem Mont.toZMod_foldl [d : MontData m] (l : List (AzZMod m)) (a : Mont m) :
    Mont.toZMod (l.foldl (fun acc x => acc * (⟨x.val, x.isLt⟩ : Mont m)) a)
      = Mont.toZMod a * (l.map fun x => AzZMod.toZMod x
          * ((2 ^ (64 * (AzNat.MontCtx.make m).ne) : ℕ) : ZMod m.toNat)⁻¹).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Mont.toZMod_mul, List.map_cons, List.prod_cons, mul_assoc]
    rfl

theorem toZMod_productMont (hm : Odd m.toNat) (l : List (AzZMod m)) :
    toZMod (productMont hm l) = (l.map toZMod).prod := by
  have := Mont.neZero_of_odd hm
  let d : MontData m := ⟨AzNat.MontCtx.make m, rfl, hm⟩
  unfold productMont
  simp only []
  rw [toZMod_ofMont, Mont.toZMod_foldl, Azurite.map_slidingWindowPow Mont.toZMod
    Mont.toZMod_one Mont.toZMod_mul, Mont.toZMod_toMont]
  set R := ((2 ^ (64 * (AzNat.MontCtx.make m).ne) : ℕ) : ZMod m.toNat)
  have hr : toZMod (⟨(1 : Mont m).val, (1 : Mont m).isLt⟩ : AzZMod m) = R := by
    show (((AzNat.MontCtx.make m).one.toNat : ℕ) : ZMod m.toNat) = R
    exact (AzNat.MontCtx.one_spec m 0 hm).2
  rw [hr, List.prod_map_mul, List.map_const', List.prod_replicate, ← mul_assoc,
    mul_right_comm, ← mul_pow, AzNat.MontCtx.pow_mul_inv m 0 hm, one_pow, one_mul]

/-- **The product is the product of the residues.** -/
theorem toZMod_product [NeZero m.toNat] (l : List (AzZMod m)) :
    toZMod (product l) = (l.map toZMod).prod := by
  unfold product
  split_ifs with hz h
  · obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp hz
    have : toZMod x = 0 := by
      have : x.val.toNat = 0 := (AzNat.toNat_eq_zero_iff _).mpr (by simpa using hx0)
      show ((x.val.toNat : ℕ) : ZMod m.toNat) = 0
      rw [this, Nat.cast_zero]
    rw [toZMod_zero, eq_comm]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, this⟩)
  · exact toZMod_productMont _ l
  · rcases l with _ | ⟨x, xs⟩
    · simp
    · simp only []
      rw [toZMod_foldl_mul, List.map_cons, List.prod_cons]

/-- `sum` is the ring's `List.sum`. -/
theorem sum_eq [NeZero m.toNat] (l : List (AzZMod m)) : sum l = l.sum := by
  apply toZMod_injective
  rw [toZMod_sum, ← ringEquivZMod_apply, map_list_sum]
  rfl

/-- `product` is the ring's `List.prod`. -/
theorem product_eq [NeZero m.toNat] (l : List (AzZMod m)) : product l = l.prod := by
  apply toZMod_injective
  rw [toZMod_product, ← ringEquivZMod_apply, map_list_prod]
  rfl

theorem sumArray_eq [NeZero m.toNat] (a : Array (AzZMod m)) : sumArray a = a.toList.sum :=
  sum_eq _

theorem productArray_eq [NeZero m.toNat] (a : Array (AzZMod m)) :
    productArray a = a.toList.prod :=
  product_eq _

end Azurite.AzZMod
