/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.SumProduct
public import Azurite.AzZModPow2.Equiv.RingEquiv
public import Azurite.AzNat.Equiv.SumProduct

@[expose] public section

/-!
# Correctness of `AzZModPow2.sum` and `AzZModPow2.product`

`toZMod_sum`, `toZMod_product`: the images in `ZMod (2^k)` are the sum and the product of
the images; `sum_eq`, `product_eq`: in the ring they are `List.sum` and `List.prod`.
-/

namespace Azurite.AzZModPow2

variable {k : ℕ}

/-- **The sum is the sum of the residues.** -/
theorem toZMod_sum (l : List (AzZModPow2 k)) : toZMod (sum l) = (l.map toZMod).sum := by
  unfold sum
  rw [toZMod_ofAzNat, AzNat.toNat_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  rfl

theorem toZMod_foldl_mul (l : List (AzZModPow2 k)) (a : AzZModPow2 k) :
    toZMod (l.foldl (· * ·) a) = toZMod a * (l.map toZMod).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, toZMod_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- **The product is the product of the residues.** -/
theorem toZMod_product (l : List (AzZModPow2 k)) :
    toZMod (product l) = (l.map toZMod).prod := by
  unfold product
  split_ifs with hz
  · obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp hz
    have : toZMod x = 0 := by
      have : x.val.toNat = 0 := (AzNat.toNat_eq_zero_iff _).mpr (by simpa using hx0)
      show ((x.val.toNat : ℕ) : ZMod (2 ^ k)) = 0
      rw [this, Nat.cast_zero]
    rw [toZMod_zero, eq_comm]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, this⟩)
  · rcases l with _ | ⟨x, xs⟩
    · simp
    · simp only []
      rw [toZMod_foldl_mul, List.map_cons, List.prod_cons]

/-- `sum` is the ring's `List.sum`. -/
theorem sum_eq (l : List (AzZModPow2 k)) : sum l = l.sum := by
  apply toZMod_injective
  rw [toZMod_sum, ← ringEquivZMod_apply, map_list_sum]
  rfl

/-- `product` is the ring's `List.prod`. -/
theorem product_eq (l : List (AzZModPow2 k)) : product l = l.prod := by
  apply toZMod_injective
  rw [toZMod_product, ← ringEquivZMod_apply, map_list_prod]
  rfl

theorem sumArray_eq (a : Array (AzZModPow2 k)) : sumArray a = a.toList.sum := sum_eq _

theorem productArray_eq (a : Array (AzZModPow2 k)) : productArray a = a.toList.prod :=
  product_eq _

end Azurite.AzZModPow2
