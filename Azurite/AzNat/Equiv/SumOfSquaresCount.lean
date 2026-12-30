/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.SumOfSquaresCount
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.Add
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-!
# Correctness of `sumOfSquaresCount`

`sqCount k t` is the number of `x ∈ ℤ^k` with `Σ xᵢ² = t`, as a `Finset` card (`|xᵢ| ≤ |t|`).

* `natCard_eq_sqCount`: it is the cardinality of the solution set.
* `sqCount_succ`: `r_{k+1}(t) = Σ_{|j| ≤ |t|} r_k(t − j²)` (split off `x₀`), and
  `sqCount_succ_nat`: `r_{k+1}(m) = r_k(m) + 2 Σ_{1 ≤ j ≤ √m} r_k(m − j²)`.
* **`toNat_sumOfSquaresCount`**: `sumOfSquaresCount n k` is the number of `x ∈ ℤ^k` with
  `x₁² + ⋯ + x_k² = n`.
-/

namespace Azurite.AzNat

open Finset

/-- The solutions of `Σ xᵢ² = t` in `ℤ^k`, as a `Finset`. -/
def sqSet (k : ℕ) (t : ℤ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => Icc (-|t|) |t|).filter fun x => ∑ i, x i ^ 2 = t

/-- `r_k(t)`. -/
def sqCount (k : ℕ) (t : ℤ) : ℕ := (sqSet k t).card

theorem abs_le_sq (a : ℤ) : |a| ≤ a ^ 2 := by
  rcases (abs_nonneg a).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [← sq_abs]; nlinarith

theorem mem_sqSet {k : ℕ} {t : ℤ} {x : Fin k → ℤ} : x ∈ sqSet k t ↔ ∑ i, x i ^ 2 = t := by
  unfold sqSet
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have h1 : x i ^ 2 ≤ t := by
      rw [← h]
      exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg (x j)) (mem_univ i)
    have h2 := abs_le_sq (x i)
    have h3 : t = |t| := (abs_of_nonneg (le_trans (sq_nonneg _) h1)).symm
    rw [mem_Icc]
    constructor <;> [linarith [neg_abs_le (x i)]; linarith [le_abs_self (x i)]]

/-- **`r_k(t)` is the number of solutions.** -/
theorem natCard_eq_sqCount (k : ℕ) (t : ℤ) :
    Nat.card {x : Fin k → ℤ // ∑ i, x i ^ 2 = t} = sqCount k t := by
  rw [sqCount, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_sqSet.symm)

theorem sqCount_zero (t : ℤ) : sqCount 0 t = if t = 0 then 1 else 0 := by
  unfold sqCount
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext x
    rw [mem_sqSet, mem_singleton]
    simp [h, Subsingleton.elim x Fin.elim0]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_sqSet] at hx
    simp at hx
    exact h hx.symm

theorem sqCount_neg {k : ℕ} {t : ℤ} (ht : t < 0) : sqCount k t = 0 := by
  unfold sqCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_sqSet] at hx
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  omega

/-- Split off `x₀`: `r_{k+1}(t) = Σ_{|j| ≤ |t|} r_k(t − j²)`. -/
theorem sqCount_succ (k : ℕ) (t : ℤ) :
    sqCount (k + 1) t = ∑ j ∈ Icc (-|t|) |t|, sqCount k (t - j ^ 2) := by
  unfold sqCount
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Icc (-|t|) |t|)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons j y) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, mem_filter, mem_sqSet] at hx
      rw [Finset.mem_coe, mem_sqSet]
      rw [Fin.sum_univ_succ, hx.2] at hx
      unfold Fin.tail
      linarith [hx.1]
    · intro y hy
      rw [Finset.mem_coe, mem_sqSet] at hy
      rw [Finset.mem_coe, mem_filter, mem_sqSet, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hy, and_true]
      ring
    · intro x hx
      rw [Finset.mem_coe, mem_filter] at hx
      simp only
      rw [← hx.2]
      exact Fin.cons_self_tail x
    · intro y _
      exact Fin.tail_cons (α := fun _ => ℤ) j y
  · intro x hx
    exact (Fintype.mem_piFinset.mp (mem_filter.mp (Finset.mem_coe.mp hx)).1) 0

/-- Fold the signs: `Σ_{|j| ≤ a} G(j) = G(0) + 2 Σ_{i < a} G(i + 1)` for even `G`. -/
theorem sum_Icc_even (G : ℤ → ℕ) (hG : ∀ j, G (-j) = G j) : ∀ a : ℕ,
    ∑ j ∈ Icc (-(a : ℤ)) a, G j = G 0 + 2 * ∑ i ∈ range a, G (i + 1)
  | 0 => by simp
  | a + 1 => by
    have hset : Icc (-((a + 1 : ℕ) : ℤ)) ((a + 1 : ℕ) : ℤ) =
        insert (-((a : ℤ) + 1)) (insert ((a : ℤ) + 1) (Icc (-(a : ℤ)) a)) := by
      ext j; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hset, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), sum_Icc_even G hG a, sum_range_succ, hG]
    ring_nf

/-- `r_{k+1}(m) = r_k(m) + 2 Σ_{1 ≤ j ≤ √m} r_k(m − j²)`. -/
theorem sqCount_succ_nat (k m : ℕ) :
    sqCount (k + 1) m = sqCount k m + 2 * ∑ i ∈ range (Nat.sqrt m),
      sqCount k ((m - (i + 1) * (i + 1) : ℕ) : ℤ) := by
  rw [sqCount_succ, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
  rw [sum_Icc_even (fun j => sqCount k ((m : ℤ) - j ^ 2)) (fun j => by simp) m]
  simp only [zero_pow (two_ne_zero), sub_zero]
  congr 2
  rw [← Finset.sum_subset (range_subset_range.mpr (Nat.sqrt_le_self m))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ Nat.sqrt m := mem_range.mp hi
    have hsq : (i + 1) * (i + 1) ≤ m := Nat.le_sqrt.mp hi'
    congr 1
    push_cast [hsq]
    ring
  · intro i _ hi
    have : Nat.sqrt m < i + 1 := by rw [mem_range] at hi; omega
    have hlt : m < (i + 1) * (i + 1) := Nat.sqrt_lt.mp this
    refine sqCount_neg ?_
    have : ((m : ℕ) : ℤ) < ((i : ℤ) + 1) ^ 2 := by
      have := Int.ofNat_lt.mpr hlt; push_cast at this; nlinarith
    linarith

/-! ### The table -/

theorem toNat_sumRange (f : ℕ → AzNat) : ∀ (r : ℕ) (acc : AzNat),
    (sumRange f r acc).toNat = acc.toNat + ∑ i ∈ range r, (f i).toNat
  | 0, acc => by simp [sumRange]
  | r + 1, acc => by
    rw [sumRange, toNat_sumRange f r, toNat_add, sum_range_succ]
    ring

theorem sosTable_spec (n : ℕ) : ∀ k : ℕ, (sosTable n k).size = n + 1 ∧
    ∀ m, m ≤ n → ((sosTable n k)[m]?.getD 0).toNat = sqCount k m
  | 0 => by
    refine ⟨by simp [sosTable], fun m hm => ?_⟩
    rw [sosTable, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some, sqCount_zero]
    by_cases h : m = 0
    · subst h; simp [toNat_one]
    · simp [h, toNat_zero]
  | k + 1 => by
    obtain ⟨hsize, hval⟩ := sosTable_spec n k
    refine ⟨by simp [sosTable, sosStep], fun m hm => ?_⟩
    rw [sosTable, sosStep, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
    simp only
    rw [toNat_add, toNat_add, toNat_sumRange, hval m hm, sqCount_succ_nat]
    have : ∀ i ∈ range (Nat.sqrt m),
        ((sosTable n k)[m - (i + 1) * (i + 1)]?.getD 0).toNat =
          sqCount k ((m - (i + 1) * (i + 1) : ℕ) : ℤ) := fun i _ => hval _ (by omega)
    rw [Finset.sum_congr rfl this, toNat_zero]
    ring

/-- **`sumOfSquaresCount n k` is `r_k(n)`**: the number of `x ∈ ℤ^k` with
`x₁² + ⋯ + x_k² = n`. -/
theorem toNat_sumOfSquaresCount (n : AzNat) (k : ℕ) :
    (sumOfSquaresCount n k).toNat = Nat.card {x : Fin k → ℤ // ∑ i, x i ^ 2 = (n.toNat : ℤ)} := by
  rw [natCard_eq_sqCount, sumOfSquaresCount, (sosTable_spec n.toNat k).2 n.toNat le_rfl]

end Azurite.AzNat
