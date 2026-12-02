/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.DivVariants
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Sub
public import Azurite.AzNat.Equiv.Add

@[expose] public section

/-!
# Correctness of `checkedDiv` and `ceilingDivNegMod`

`checkedDiv_map_toNat`: `none` for a zero divisor, else `x / y`.
`toNat_ceilingDivNegMod`: the pair is `((x + y − 1) / y, y ⌈x/y⌉ − x)` in `Nat` for every `y`
(`(0, 0)` for `y = 0`), and `ceilingDivNegMod_spec`: `x = q y − r` with `r < y` for `y ≠ 0`.
-/

namespace Azurite.AzNat

/-- `checkedDiv` is `none` exactly for a zero divisor. -/
theorem checkedDiv_eq_none_iff (x y : AzNat) : checkedDiv x y = none ↔ y.toNat = 0 := by
  unfold checkedDiv
  rw [toNat_eq_zero_iff]
  split_ifs with h <;> simp [h]

/-- On values, `checkedDiv` is `x / y` when `y ≠ 0`. -/
theorem checkedDiv_map_toNat (x y : AzNat) :
    (checkedDiv x y).map toNat = if y.toNat = 0 then none else some (x.toNat / y.toNat) := by
  unfold checkedDiv
  by_cases h : y.limbs.size = 0
  · simp [h, (toNat_eq_zero_iff y).mpr h]
  · have h' : y.toNat ≠ 0 := fun h0 => h ((toNat_eq_zero_iff y).mp h0)
    simp [h, h', toNat_div]

/-- **`ceilingDivNegMod` on values**: `(⌈x / y⌉, y ⌈x / y⌉ − x)`, with `⌈x / y⌉ = (x + y − 1) / y`
(both `0` for `y = 0`). -/
theorem toNat_ceilingDivNegMod (x y : AzNat) :
    ((ceilingDivNegMod x y).1.toNat, (ceilingDivNegMod x y).2.toNat)
      = ((x.toNat + y.toNat - 1) / y.toNat,
          y.toNat * ((x.toNat + y.toNat - 1) / y.toNat) - x.toNat) := by
  unfold ceilingDivNegMod
  by_cases hy : y.limbs.size = 0
  · have : y.toNat = 0 := (toNat_eq_zero_iff y).mpr hy
    simp [hy, this]
  · have hy0 : y.toNat ≠ 0 := fun h => hy ((toNat_eq_zero_iff y).mp h)
    have hyp : 0 < y.toNat := Nat.pos_of_ne_zero hy0
    obtain ⟨hdm, hlt⟩ := divMod_toNat x y
    have hlt := hlt hy0
    simp only [hy, ↓reduceIte]
    generalize hq : (x.divMod y).1 = q at hdm hlt ⊢
    generalize hr : (x.divMod y).2 = r at hdm hlt ⊢
    by_cases hr0 : r.limbs.size = 0
    · have hr0' : r.toNat = 0 := (toNat_eq_zero_iff r).mpr hr0
      simp only [hr0, ↓reduceIte, toNat_zero]
      have hdiv : (x.toNat + y.toNat - 1) / y.toNat = q.toNat :=
        Nat.div_eq_of_lt_le (by rw [← hdm, hr0']; omega)
          (by rw [← hdm, hr0', Nat.add_mul, Nat.one_mul]; omega)
      rw [hdiv, ← hdm, hr0']
      simp [Nat.mul_comm]
    · have hr0' : r.toNat ≠ 0 := fun h => hr0 ((toNat_eq_zero_iff r).mp h)
      simp only [hr0, ↓reduceIte]
      have hdiv : (x.toNat + y.toNat - 1) / y.toNat = q.toNat + 1 :=
        Nat.div_eq_of_lt_le (by rw [← hdm, Nat.add_mul, Nat.one_mul]; omega)
          (by rw [← hdm, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega)
      rw [hdiv, toNat_addUInt64, toNat_sub, ← hdm]
      simp only [UInt64.toNat_one]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm y.toNat]
      congr 1; omega

/-- `x = q y − r` with `0 ≤ r < y`, for `y ≠ 0` (Malachite's specification). -/
theorem ceilingDivNegMod_spec (x y : AzNat) (hy : y.toNat ≠ 0) :
    x.toNat = (ceilingDivNegMod x y).1.toNat * y.toNat - (ceilingDivNegMod x y).2.toNat ∧
      (ceilingDivNegMod x y).2.toNat < y.toNat := by
  have h := toNat_ceilingDivNegMod x y
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2]
  have hyp : 0 < y.toNat := Nat.pos_of_ne_zero hy
  have h1 := Nat.div_mul_le_self (x.toNat + y.toNat - 1) y.toNat
  have h2 := Nat.lt_div_mul_add (a := x.toNat + y.toNat - 1) hyp
  constructor
  · rw [Nat.mul_comm y.toNat]; omega
  · rw [Nat.mul_comm y.toNat]; omega

/-- `negMod` on values: `0` when `y ∣ x` (or `y = 0`), else `y − x mod y`. -/
theorem toNat_negMod (x y : AzNat) :
    (negMod x y).toNat = if x.toNat % y.toNat = 0 then 0 else y.toNat - x.toNat % y.toNat := by
  unfold negMod
  by_cases hy : y.limbs.size = 0
  · have : y.toNat = 0 := (toNat_eq_zero_iff y).mpr hy
    simp [hy, this]
  · simp only [hy, ↓reduceIte]
    by_cases hr : (x % y).limbs.size = 0
    · have : (x % y).toNat = 0 := (toNat_eq_zero_iff _).mpr hr
      rw [toNat_mod] at this
      simp [hr, this]
    · have : (x % y).toNat ≠ 0 := fun h => hr ((toNat_eq_zero_iff _).mp h)
      rw [toNat_mod] at this
      simp [hr, this, toNat_sub, toNat_mod]

/-- `negMod` is the second component of `ceilingDivNegMod`. -/
theorem negMod_eq (x y : AzNat) : negMod x y = (ceilingDivNegMod x y).2 := by
  apply toNat_injective
  have h := congrArg Prod.snd (toNat_ceilingDivNegMod x y)
  simp only at h
  rw [toNat_negMod, h]
  by_cases hy : y.toNat = 0
  · simp [hy]
  · have hyp : 0 < y.toNat := Nat.pos_of_ne_zero hy
    have hdm := Nat.div_add_mod x.toNat y.toNat
    have hlt := Nat.mod_lt x.toNat hyp
    set q := x.toNat / y.toNat
    set r := x.toNat % y.toNat
    split_ifs with hr
    · have hdiv : (x.toNat + y.toNat - 1) / y.toNat = q :=
        Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
          (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
      rw [hdiv]; omega
    · have hdiv : (x.toNat + y.toNat - 1) / y.toNat = q + 1 :=
        Nat.div_eq_of_lt_le (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
          (by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
      rw [hdiv, Nat.mul_add, Nat.mul_one]; omega

end Azurite.AzNat
