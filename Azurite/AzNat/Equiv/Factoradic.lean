/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factoradic
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.Conversion
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.Size
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Equivalence: factoradic digits

The value of digits from index `i` on is `factoradicVal ds i`, the nested form
`d_0 + (i + 2) (d_1 + (i + 3) (d_2 + ⋯))`; `sum_factorial_mul_eq` turns it into
`Σ_j (i + j + 1)! d_j = (i + 1)! · factoradicVal ds i`.  `factoradicNat x i` is the ℕ reference
for the digits.

* `toFactoradicDigitsAsc_eq_iff`: the digits of `x` are the unique list `ds` with
  `d_j ≤ j + 1`, no trailing zero, and `Σ_j (j + 1)! d_j = x`.
* `fromFactoradicDigitsAsc_eq_none_iff` (`none` iff a digit `d_j > j + 1`),
  `fromFactoradicDigitsAsc_map_toNat` (otherwise `Σ_j (j + 1)! d_j`),
  `fromFactoradicDigitsAsc_toFactoradicDigitsAsc` (round trip).
* The descending forms are the reversed lists (`toFactoradicDigitsDesc_eq`,
  `fromFactoradicDigitsDesc_eq`).
-/

namespace Azurite.AzNat

open Nat Finset

/-! ### The value of a digit list -/

/-- The value of the digits from index `i` on: `d_0 + (i + 2) (d_1 + (i + 3) (⋯))`. -/
def factoradicVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, i => d + (i + 2) * factoradicVal ds (i + 1)

/-- **The sum form**: `Σ_j (i + j + 1)! d_j = (i + 1)! · factoradicVal ds i`. -/
theorem sum_factorial_mul_eq (ds : List ℕ) (i : ℕ) :
    ∑ j ∈ range ds.length, (i + j + 1)! * ds.getD j 0 = (i + 1)! * factoradicVal ds i := by
  induction ds generalizing i with
  | nil => simp [factoradicVal]
  | cons d ds ih =>
    rw [List.length_cons, sum_range_succ', factoradicVal]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have h := ih (i + 1)
    have h' : ∑ j ∈ range ds.length, (i + (j + 1) + 1)! * ds.getD j 0
        = ∑ j ∈ range ds.length, (i + 1 + j + 1)! * ds.getD j 0 :=
      sum_congr rfl fun j _ => by rw [show i + (j + 1) + 1 = i + 1 + j + 1 by omega]
    rw [h', h, show i + 1 + 1 = i + 2 by omega, Nat.factorial_succ (i + 1)]
    ring

/-- The digits of `x` from index `i` on (ℕ reference). -/
def factoradicNat (x i : ℕ) : List ℕ :=
  if x = 0 then [] else (x % (i + 2)) :: factoradicNat (x / (i + 2)) (i + 1)
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem factoradicNat_zero (i : ℕ) : factoradicNat 0 i = [] := by
  rw [factoradicNat, ite_eq_left rfl]

theorem factoradicNat_pos {x : ℕ} (i : ℕ) (hx : x ≠ 0) :
    factoradicNat x i = (x % (i + 2)) :: factoradicNat (x / (i + 2)) (i + 1) := by
  rw [factoradicNat, ite_eq_right hx]

theorem factoradicVal_factoradicNat (x i : ℕ) : factoradicVal (factoradicNat x i) i = x := by
  induction x using Nat.strong_induction_on generalizing i with
  | _ x ih =>
    by_cases hx : x = 0
    · rw [hx, factoradicNat_zero]; rfl
    · rw [factoradicNat_pos i hx, factoradicVal,
        ih (x / (i + 2)) (Nat.div_lt_self (by omega) (by omega)), Nat.mod_add_div]

theorem factoradicNat_le (x i : ℕ) :
    ∀ j < (factoradicNat x i).length, (factoradicNat x i).getD j 0 ≤ i + j + 1 := by
  induction x using Nat.strong_induction_on generalizing i with
  | _ x ih =>
    by_cases hx : x = 0
    · rw [hx, factoradicNat_zero]; intro j hj; simp at hj
    · rw [factoradicNat_pos i hx]
      intro j hj
      rcases j with _ | j
      · simp only [List.getD_cons_zero]
        have := Nat.mod_lt x (show 0 < i + 2 by omega)
        omega
      · simp only [List.getD_cons_succ, List.length_cons] at hj ⊢
        have := ih (x / (i + 2)) (Nat.div_lt_self (by omega) (by omega)) (i + 1) j (by omega)
        omega

theorem factoradicNat_getLast (x i : ℕ) : (factoradicNat x i).getLast? ≠ some 0 := by
  induction x using Nat.strong_induction_on generalizing i with
  | _ x ih =>
    by_cases hx : x = 0
    · rw [hx, factoradicNat_zero]; simp
    · rw [factoradicNat_pos i hx]
      by_cases hq : x / (i + 2) = 0
      · rw [hq, factoradicNat_zero, List.getLast?_singleton]
        intro h
        have h1 := Option.some_inj.mp h
        have := Nat.mod_add_div x (i + 2)
        rw [hq] at this
        omega
      · rw [List.getLast?_cons, factoradicNat_pos (i + 1) hq]
        have := ih (x / (i + 2)) (Nat.div_lt_self (by omega) (by omega)) (i + 1)
        rw [factoradicNat_pos (i + 1) hq] at this
        simpa [List.getLast?_cons] using this

/-- A digit list with no trailing zero has a positive value unless it is empty. -/
theorem factoradicVal_pos (ds : List ℕ) (i : ℕ) (hne : ds ≠ []) (hl : ds.getLast? ≠ some 0) :
    0 < factoradicVal ds i := by
  induction ds generalizing i with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
    rw [factoradicVal]
    by_cases hds : ds = []
    · subst hds
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hl
      omega
    · obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hds
      have := ih (i + 1) (by simp) (by rwa [List.getLast?_cons_cons] at hl)
      have : 0 < (i + 2) * factoradicVal (e :: es) (i + 1) := Nat.mul_pos (by omega) this
      omega

/-- **Uniqueness**: digits within their bounds and without trailing zero are the digits of their
value. -/
theorem eq_factoradicNat (ds : List ℕ) (i : ℕ)
    (hb : ∀ j < ds.length, ds.getD j 0 ≤ i + j + 1) (hl : ds.getLast? ≠ some 0) :
    ds = factoradicNat (factoradicVal ds i) i := by
  induction ds generalizing i with
  | nil => rw [factoradicVal, factoradicNat_zero]
  | cons d ds ih =>
    have hd : d ≤ i + 1 := by simpa using hb 0 (by simp)
    have hpos := factoradicVal_pos (d :: ds) i (by simp) hl
    rw [factoradicNat_pos i (by omega)]
    have hmod : factoradicVal (d :: ds) i % (i + 2) = d := by
      rw [factoradicVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : factoradicVal (d :: ds) i / (i + 2) = factoradicVal ds (i + 1) := by
      rw [factoradicVal, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
        zero_add]
    rw [hmod, hdiv]
    congr 1
    apply ih
    · intro j hj
      have := hb (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      omega
    · by_cases hds : ds = []
      · subst hds; simp
      · obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hds
        rwa [List.getLast?_cons_cons] at hl

/-! ### The `AzNat` functions -/

theorem toFactoradicDigitsAscGo_eq :
    ∀ (fuel : ℕ) (x : AzNat) (i : ℕ) (acc : List ℕ), x.toNat < 2 ^ fuel →
      toFactoradicDigitsAscGo x i fuel acc = acc.reverse ++ factoradicNat x.toNat i := by
  intro fuel
  induction fuel with
  | zero =>
    intro x i acc hx
    rw [show x.toNat = 0 by simpa using hx, factoradicNat_zero, List.append_nil]
    rfl
  | succ fuel ih =>
    intro x i acc hx
    unfold toFactoradicDigitsAscGo
    by_cases h0 : x = 0
    · rw [ite_eq_left h0, h0, toNat_zero, factoradicNat_zero, List.append_nil]
    · rw [ite_eq_right h0]
      have hx0 : x.toNat ≠ 0 := fun h => h0 ((eq_zero_iff_toNat x).mpr h)
      have hq : (x / ofNat (i + 2)).toNat = x.toNat / (i + 2) := by
        rw [toNat_div, toNat_ofNat]
      rw [ih _ _ _ (by
          rw [hq, Nat.div_lt_iff_lt_mul (by omega)]
          rw [pow_succ] at hx
          have : 2 ^ fuel * 2 ≤ 2 ^ fuel * (i + 2) := Nat.mul_le_mul_left _ (by omega)
          omega),
        hq, toNat_mod, toNat_ofNat, factoradicNat_pos i hx0, List.reverse_cons,
        List.append_assoc, List.singleton_append]

/-- The digits are the ℕ reference's. -/
theorem toFactoradicDigitsAsc_eq_factoradicNat (x : AzNat) :
    x.toFactoradicDigitsAsc = factoradicNat x.toNat 0 := by
  rw [toFactoradicDigitsAsc, toFactoradicDigitsAscGo_eq _ _ _ _ (by
    rw [← size_toNat]
    exact lt_of_lt_of_le (Nat.lt_size_self _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  rfl

theorem factoradicDigitsValid_iff (ds : List ℕ) (i : ℕ) :
    factoradicDigitsValid ds i = true ↔ ∀ j < ds.length, ds.getD j 0 ≤ i + j + 1 := by
  induction ds generalizing i with
  | nil => simp [factoradicDigitsValid]
  | cons d ds ih =>
    rw [factoradicDigitsValid, Bool.and_eq_true, decide_eq_true_iff, ih]
    constructor
    · rintro ⟨hd, h⟩ j hj
      rcases j with _ | j
      · simpa using hd
      · simp only [List.getD_cons_succ]
        have := h j (by simp at hj; omega)
        omega
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
      have := h (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      omega

theorem toNat_fromFactoradicDigitsAscGo (ds : List ℕ) :
    ∀ (i : ℕ) (f acc : AzNat), (fromFactoradicDigitsAscGo ds i f acc).toNat
      = acc.toNat + f.toNat * factoradicVal ds i := by
  induction ds with
  | nil => intro i f acc; simp [fromFactoradicDigitsAscGo, factoradicVal]
  | cons d ds ih =>
    intro i f acc
    rw [fromFactoradicDigitsAscGo, ih, toNat_mul, toNat_ofNat, factoradicVal]
    by_cases hd : d = 0
    · rw [ite_eq_left hd, hd]; ring
    · rw [ite_eq_right hd, toNat_add, toNat_mul, toNat_ofNat]; ring

/-- The sum form from index `0`. -/
theorem sum_factorial_mul_eq_factoradicVal (ds : List ℕ) :
    ∑ j ∈ range ds.length, (j + 1)! * ds.getD j 0 = factoradicVal ds 0 := by
  have h := sum_factorial_mul_eq ds 0
  simp only [Nat.zero_add, factorial_one, one_mul] at h
  exact h

/-- **The factoradic digits of `x`** are the unique list with `d_j ≤ j + 1`, no trailing zero,
and `Σ_j (j + 1)! d_j = x`. -/
theorem toFactoradicDigitsAsc_eq_iff (x : AzNat) (ds : List ℕ) :
    x.toFactoradicDigitsAsc = ds ↔ (∀ j < ds.length, ds.getD j 0 ≤ j + 1) ∧
      ds.getLast? ≠ some 0 ∧ ∑ j ∈ range ds.length, (j + 1)! * ds.getD j 0 = x.toNat := by
  rw [toFactoradicDigitsAsc_eq_factoradicNat]
  constructor
  · rintro rfl
    refine ⟨fun j hj => ?_, factoradicNat_getLast _ _, ?_⟩
    · have := factoradicNat_le x.toNat 0 j hj
      omega
    · rw [sum_factorial_mul_eq_factoradicVal, factoradicVal_factoradicNat]
  · rintro ⟨hb, hl, hs⟩
    rw [sum_factorial_mul_eq_factoradicVal] at hs
    rw [← hs]
    exact (eq_factoradicNat ds 0 (fun j hj => by have := hb j hj; omega) hl).symm

theorem toFactoradicDigitsDesc_eq (x : AzNat) :
    x.toFactoradicDigitsDesc = x.toFactoradicDigitsAsc.reverse := rfl

/-- **`none` exactly when a digit is too large.** -/
theorem fromFactoradicDigitsAsc_eq_none_iff (ds : List ℕ) :
    fromFactoradicDigitsAsc ds = none ↔ ∃ j < ds.length, j + 1 < ds.getD j 0 := by
  unfold fromFactoradicDigitsAsc
  by_cases h : factoradicDigitsValid ds 0 = true
  · rw [ite_eq_left h]
    have := (factoradicDigitsValid_iff ds 0).mp h
    constructor
    · intro h'; cases h'
    · rintro ⟨j, hj, hlt⟩
      have := this j hj
      omega
  · rw [ite_eq_right h]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    by_contra hc
    push Not at hc
    exact h ((factoradicDigitsValid_iff ds 0).mpr fun j hj => by have := hc j hj; omega)

/-- **The value of valid digits**: `Σ_j (j + 1)! d_j`. -/
theorem fromFactoradicDigitsAsc_map_toNat (ds : List ℕ)
    (h : ∀ j < ds.length, ds.getD j 0 ≤ j + 1) :
    (fromFactoradicDigitsAsc ds).map toNat
      = some (∑ j ∈ range ds.length, (j + 1)! * ds.getD j 0) := by
  unfold fromFactoradicDigitsAsc
  rw [ite_eq_left ((factoradicDigitsValid_iff ds 0).mpr fun j hj => by have := h j hj; omega),
    Option.map_some, toNat_fromFactoradicDigitsAscGo, toNat_zero, toNat_ofNat, zero_add,
    one_mul, sum_factorial_mul_eq_factoradicVal]

/-- **Round trip.** -/
theorem fromFactoradicDigitsAsc_toFactoradicDigitsAsc (x : AzNat) :
    fromFactoradicDigitsAsc x.toFactoradicDigitsAsc = some x := by
  obtain ⟨hb, -, hs⟩ := (toFactoradicDigitsAsc_eq_iff x _).mp rfl
  have hm := fromFactoradicDigitsAsc_map_toNat _ hb
  rw [hs] at hm
  cases hf : fromFactoradicDigitsAsc x.toFactoradicDigitsAsc with
  | none => rw [hf] at hm; cases hm
  | some y =>
    rw [hf, Option.map_some, Option.some_inj] at hm
    rw [toNat_injective hm]

theorem fromFactoradicDigitsDesc_eq (ds : List ℕ) :
    fromFactoradicDigitsDesc ds = fromFactoradicDigitsAsc ds.reverse := rfl

end Azurite.AzNat
