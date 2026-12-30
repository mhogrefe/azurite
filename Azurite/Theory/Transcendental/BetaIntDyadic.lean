/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# When is `B(N/D, n)` a dyadic rational?

For an integer `n ≥ 1` and `a = N/D` in lowest terms,

  `B(a, n) = (n − 1)! Dⁿ / (N (N + D) ⋯ (N + (n − 1) D))`.

`beta_int_dyadic_cases`: if `n ≥ 2` and this is `± M 2^j`, then

* `D = 1` and `N = 1` (for `N > 0`), or
* `D = 2`, `N = −1`, `n = 2` (`B(−1/2, 2) = −4`), or
* `D ≥ 3` is odd, `n ≤ 6`, `Dⁿ` divides `M`, and `|N| ≤ 120 + 5 D`.

So a dyadic value has a short `a`, or more bits than `Dⁿ` has.  The proof:

* All the factors `N + i D` are coprime to `D`, so their odd parts divide `(n − 1)!`.
* If `D` is even the factors are odd, and their product exceeds `(n − 1)!`
  (`factorial_lt_stepProd_two`), except for `n = 2`.
* If `D` is odd, the powers of `2` in all the factors but one divide the distances to that one,
  so the product of the others divides `(n − 1)!` (`exists_erase_prod_dvd_factorial`); for
  `D ≥ 3` it exceeds `(n − 1)!` when `n ≥ 7` (`factorial_lt_stepProd_three`).
* If `D = 1`, `n C(N + n − 1, n)` would be a power of `2`, but a prime power dividing `C(m, k)`
  is at most `m`, which is less than `C(m, k)` for `2 ≤ k ≤ m − 2`.
-/

namespace Azurite.BetaInt

open Finset

/-! ### Products with a step -/

/-- `1 (1 + D) (1 + 2 D) ⋯ (1 + (r − 1) D)`. -/
def stepProd (D r : ℕ) : ℕ := ∏ j ∈ range r, (1 + j * D)

theorem stepProd_zero (D : ℕ) : stepProd D 0 = 1 := rfl

theorem stepProd_succ (D r : ℕ) : stepProd D (r + 1) = stepProd D r * (1 + r * D) :=
  prod_range_succ _ _

theorem stepProd_pos (D r : ℕ) : 0 < stepProd D r := prod_pos fun _ _ => by positivity

theorem stepProd_mono {D D' : ℕ} (h : D ≤ D') (r : ℕ) : stepProd D r ≤ stepProd D' r :=
  prod_le_prod fun _ _ => by gcongr

theorem factorial_lt_stepProd_two_aux (k : ℕ) : ∀ r s : ℕ, s ≤ r → r + s = k + 3 →
    (k + 2).factorial < stepProd 2 r * stepProd 2 s := by
  induction k with
  | zero =>
    intro r s hsr h
    have : (r = 3 ∧ s = 0) ∨ (r = 2 ∧ s = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | succ k ih =>
    intro r s hsr h
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hprev : (k + 2).factorial < stepProd 2 r * stepProd 2 s := by
      by_cases h' : s ≤ r
      · exact ih r s h' (by omega)
      · rw [mul_comm]
        exact ih s r (by omega) (by omega)
    rw [stepProd_succ, show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ]
    calc (k + 2 + 1) * (k + 2).factorial < (k + 2 + 1) * (stepProd 2 r * stepProd 2 s) := by
          gcongr
      _ ≤ (1 + r * 2) * (stepProd 2 r * stepProd 2 s) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- With step `2`, the product exceeds the factorial of the number of factors less one. -/
theorem factorial_lt_stepProd_two {r s : ℕ} (h : 3 ≤ r + s) :
    (r + s - 1).factorial < stepProd 2 r * stepProd 2 s := by
  obtain ⟨k, hk⟩ : ∃ k, r + s = k + 3 := ⟨r + s - 3, by omega⟩
  rw [hk, show k + 3 - 1 = k + 2 by omega]
  rcases le_total s r with h' | h'
  · exact factorial_lt_stepProd_two_aux k r s h' hk
  · rw [mul_comm]
    exact factorial_lt_stepProd_two_aux k s r h' (by omega)

theorem factorial_lt_stepProd_three_aux (k : ℕ) : ∀ r s : ℕ, s ≤ r → r + s = k + 6 →
    (k + 6).factorial < stepProd 3 r * stepProd 3 s := by
  induction k with
  | zero =>
    intro r s hsr h
    have : (r = 6 ∧ s = 0) ∨ (r = 5 ∧ s = 1) ∨ (r = 4 ∧ s = 2) ∨ (r = 3 ∧ s = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | succ k ih =>
    intro r s hsr h
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hprev : (k + 6).factorial < stepProd 3 r * stepProd 3 s := by
      by_cases h' : s ≤ r
      · exact ih r s h' (by omega)
      · rw [mul_comm]
        exact ih s r (by omega) (by omega)
    rw [stepProd_succ, show k + 1 + 6 = (k + 6) + 1 by omega, Nat.factorial_succ]
    calc (k + 6 + 1) * (k + 6).factorial < (k + 6 + 1) * (stepProd 3 r * stepProd 3 s) := by
          gcongr
      _ ≤ (1 + r * 3) * (stepProd 3 r * stepProd 3 s) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- With step `3` and at least six factors, the product exceeds the factorial of their
number. -/
theorem factorial_lt_stepProd_three {r s : ℕ} (h : 6 ≤ r + s) :
    (r + s).factorial < stepProd 3 r * stepProd 3 s := by
  obtain ⟨k, hk⟩ : ∃ k, r + s = k + 6 := ⟨r + s - 6, by omega⟩
  rw [hk]
  rcases le_total s r with h' | h'
  · exact factorial_lt_stepProd_three_aux k r s h' hk
  · rw [mul_comm]
    exact factorial_lt_stepProd_three_aux k s r h' (by omega)

/-! ### The factors `N + i D` from below -/

/-- The lower bound of `|N + i D|` when the first `t` factors are the negative ones. -/
def low (D t i : ℕ) : ℕ := if i < t then 1 + (t - 1 - i) * D else 1 + (i - t) * D

theorem exists_low_le {N : ℤ} {D n : ℕ} (h0 : ∀ i < n, N + i * D ≠ 0) :
    ∃ t ≤ n, ∀ i < n, low D t i ≤ (N + i * D).natAbs := by
  classical
  have hex : ∃ t, n ≤ t ∨ 0 < N + t * D := ⟨n, Or.inl le_rfl⟩
  have htn : Nat.find hex ≤ n := Nat.find_min' hex (Or.inl le_rfl)
  have hmin : ∀ j < Nat.find hex, ¬ (n ≤ j ∨ 0 < N + j * D) := fun j hj => Nat.find_min hex hj
  have hspec := Nat.find_spec hex
  generalize Nat.find hex = t at htn hmin hspec
  refine ⟨t, htn, fun i hi => ?_⟩
  unfold low
  split_ifs with hit
  · have h1 := hmin (t - 1) (by omega)
    push Not at h1
    have h2 := h0 (t - 1) h1.1
    obtain ⟨d, hd⟩ : ∃ d, t - 1 = i + d := ⟨t - 1 - i, by omega⟩
    rw [hd] at h1 h2
    rw [hd, Nat.add_sub_cancel_left]
    have h3 : N + i * D + d * D ≤ -1 := by
      have := h1.2
      push_cast at this h2
      have e : N + (i + d) * D = N + i * D + d * D := by ring
      rw [e] at this h2
      omega
    have h4 : ((d * D : ℕ) : ℤ) = d * D := by push_cast; rfl
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, i = t + d := ⟨i - t, by omega⟩
    rcases hspec with h1 | h1
    · omega
    · rw [Nat.add_sub_cancel_left]
      have h4 : ((d * D : ℕ) : ℤ) = d * D := by push_cast; rfl
      have e : N + ((t + d : ℕ) : ℤ) * D = N + t * D + d * D := by push_cast; ring
      rw [e]
      omega

theorem prod_low {D t n : ℕ} (h : t ≤ n) :
    ∏ i ∈ range n, low D t i = stepProd D t * stepProd D (n - t) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = t + s := ⟨n - t, by omega⟩
  rw [prod_range_add, Nat.add_sub_cancel_left]
  congr 1
  · unfold stepProd
    rw [← prod_range_reflect (fun j => 1 + j * D)]
    exact prod_congr rfl fun i hi => by rw [low, ite_eq_left (mem_range.mp hi)]
  · unfold stepProd
    exact prod_congr rfl fun i _ => by
      rw [low, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Without one of the factors, the product is at least the one with the largest factor of a
side left out. -/
theorem exists_stepProd_le_prod_erase {D t n i₀ : ℕ} (h : t ≤ n) (hi : i₀ < n) :
    ∃ r s, r + s + 1 = n ∧ stepProd D r * stepProd D s ≤ ∏ i ∈ (range n).erase i₀, low D t i := by
  have hprod := mul_prod_erase (range n) (low D t) (mem_range.mpr hi)
  rw [prod_low h] at hprod
  by_cases hit : i₀ < t
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    refine ⟨t, n - (t + 1), by omega, ?_⟩
    have hle : low D (t + 1) i₀ ≤ 1 + t * D := by
      rw [low, ite_eq_left hit]
      gcongr
      omega
    rw [stepProd_succ] at hprod
    refine le_of_mul_le_mul_left (a := 1 + t * D) ?_ (Nat.add_pos_left one_pos _)
    calc (1 + t * D) * (stepProd D t * stepProd D (n - (t + 1)))
        = low D (t + 1) i₀ * ∏ i ∈ (range n).erase i₀, low D (t + 1) i := by rw [hprod]; ring
      _ ≤ _ := by gcongr
  · obtain ⟨s, hs⟩ : ∃ s, n - t = s + 1 := ⟨n - t - 1, by omega⟩
    refine ⟨t, s, by omega, ?_⟩
    have hle : low D t i₀ ≤ 1 + s * D := by
      rw [low, ite_eq_right hit]
      gcongr
      omega
    rw [hs, stepProd_succ] at hprod
    refine le_of_mul_le_mul_left (a := 1 + s * D) ?_ (Nat.add_pos_left one_pos _)
    calc (1 + s * D) * (stepProd D t * stepProd D s)
        = low D t i₀ * ∏ i ∈ (range n).erase i₀, low D t i := by rw [hprod]; ring
      _ ≤ _ := by gcongr

/-! ### The powers of two -/

/-- The product of the distances to `i₀` divides `(n − 1)!`. -/
theorem prod_dist_dvd {n i₀ : ℕ} (hi : i₀ < n) :
    ∏ i ∈ (range n).erase i₀, ((i : ℤ) - i₀).natAbs ∣ (n - 1).factorial := by
  obtain ⟨s, rfl⟩ : ∃ s, n = i₀ + 1 + s := ⟨n - (i₀ + 1), by omega⟩
  have hset : (range (i₀ + 1 + s)).erase i₀
      = (range i₀) ∪ (range s).map (addLeftEmbedding (i₀ + 1)) := by
    ext x
    simp only [mem_erase, mem_range, mem_union, mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x < i₀
      · exact Or.inl h
      · exact Or.inr ⟨x - (i₀ + 1), by omega, by omega⟩
    · rintro (h | ⟨y, hy, rfl⟩) <;> omega
  have hdisj : Disjoint (range i₀) ((range s).map (addLeftEmbedding (i₀ + 1))) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_range, mem_map, addLeftEmbedding_apply] at hx hx'
    obtain ⟨y, -, rfl⟩ := hx'
    omega
  rw [hset, prod_union hdisj, prod_map]
  have h1 : ∏ i ∈ range i₀, ((i : ℤ) - i₀).natAbs = i₀.factorial := by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun j => j + 1)]
    exact prod_congr rfl fun i hi => by
      have := mem_range.mp hi
      omega
  have h2 : ∏ i ∈ range s, (((addLeftEmbedding (i₀ + 1) i : ℕ) : ℤ) - i₀).natAbs
      = s.factorial := by
    rw [← prod_range_add_one_eq_factorial]
    exact prod_congr rfl fun i _ => by
      rw [addLeftEmbedding_apply]
      omega
  rw [h1, h2, show i₀ + 1 + s - 1 = i₀ + s by omega]
  exact Nat.factorial_mul_factorial_dvd_factorial_add i₀ s

/-- **All the factors but one divide the factorial together**, if `D` is odd and the odd parts
do. -/
theorem exists_erase_prod_dvd_factorial {N : ℤ} {D n : ℕ} (hn : 1 ≤ n) (hD : Odd D)
    (h0 : ∀ i < n, N + i * D ≠ 0)
    (hodd : ∏ i ∈ range n, ordCompl[2] (N + i * D).natAbs ∣ (n - 1).factorial) :
    ∃ i₀ < n, ∏ i ∈ (range n).erase i₀, (N + i * D).natAbs ∣ (n - 1).factorial := by
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image (range n)
    (fun i => (N + i * D).natAbs.factorization 2) ⟨0, mem_range.mpr hn⟩
  refine ⟨i₀, mem_range.mp hi₀, ?_⟩
  have hsplit : ∏ i ∈ (range n).erase i₀, (N + i * D).natAbs
      = (∏ i ∈ (range n).erase i₀, ordProj[2] (N + i * D).natAbs)
        * ∏ i ∈ (range n).erase i₀, ordCompl[2] (N + i * D).natAbs := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
  rw [hsplit]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ ?_
  · refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j hj => ?_
    have hj' := h0 j (mem_range.mp (mem_of_mem_erase hj))
    exact Nat.Coprime.pow_left _
      (Nat.coprime_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr hj'))
  · refine (prod_dvd_prod_of_dvd _ _ fun i hi => ?_).trans (prod_dist_dvd (mem_range.mp hi₀))
    have h1 : ((2 ^ (N + i * D).natAbs.factorization 2 : ℕ) : ℤ) ∣ N + i * D :=
      Int.natCast_dvd.mpr (Nat.ordProj_dvd _ _)
    have h2 : ((2 ^ (N + i * D).natAbs.factorization 2 : ℕ) : ℤ) ∣ N + i₀ * D :=
      Int.natCast_dvd.mpr ((pow_dvd_pow 2 (hmax i (mem_of_mem_erase hi))).trans
        (Nat.ordProj_dvd _ _))
    have h3 := dvd_sub h1 h2
    have h4 : N + i * D - (N + i₀ * D) = ((i : ℤ) - i₀) * D := by ring
    rw [h4, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h3
    exact (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hD)).dvd_of_dvd_mul_right h3
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans hodd

/-! ### Integer arguments -/

/-- `C(k + l, k) > k + l` for `k`, `l ≥ 2`. -/
theorem lt_add_choose {k : ℕ} (hk : 2 ≤ k) (l : ℕ) : k + (l + 2) < (k + (l + 2)).choose k := by
  induction l with
  | zero =>
    rw [zero_add, Nat.choose_symm_add, Nat.choose_two_right, Nat.lt_div_iff_mul_lt (by norm_num)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show j + 2 + 2 - 1 = j + 3 by omega]
    have : (j + 2 + 2) * (j + 3) = (j + 2 + 2) * 2 + (j + 2 + 2) * (j + 1) := by ring
    have : 4 ≤ (j + 2 + 2) * (j + 1) := by nlinarith
    omega
  | succ l ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + (l + 1 + 2) = (j + 1 + (l + 2)) + 1 by omega, Nat.choose_succ_succ']
    have := Nat.choose_pos (n := j + 1 + (l + 2)) (k := j) (by omega)
    omega

/-- `n C(N + n − 1, n)` is no power of `2` for `N`, `n ≥ 2`. -/
theorem not_mul_choose_dvd_two_pow {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) (e : ℕ) :
    ¬ n * (N + n - 1).choose n ∣ 2 ^ e := by
  intro h
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_right _ _).trans h)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_left _ _).trans h)
  rcases Nat.lt_or_ge 2 N with hN3 | hN2
  · -- the binomial coefficient is too large for a power of a prime
    have h1 : (N + n - 1).choose n ≤ N + n - 1 := by
      have := Nat.pow_factorization_choose_le (p := 2) (n := N + n - 1) (k := n) (by omega)
      rwa [hj, Nat.prime_two.factorization_pow, Finsupp.single_eq_same, ← hj] at this
    obtain ⟨l, rfl⟩ : ∃ l, N = l + 3 := ⟨N - 3, by omega⟩
    have h2 := lt_add_choose hn l
    rw [show n + (l + 2) = l + 3 + n - 1 by omega] at h2
    omega
  · obtain rfl : N = 2 := by omega
    rw [show 2 + n - 1 = n + 1 by omega, Nat.choose_succ_self_right] at hj
    have hi0 : i ≠ 0 := by rintro rfl; omega
    have hj0 : j ≠ 0 := by rintro rfl; omega
    have := dvd_pow_self 2 hi0
    have := dvd_pow_self 2 hj0
    omega

/-! ### The classification -/

/-- **The arguments where `B(N/D, n)` is dyadic.** -/
theorem beta_int_dyadic_cases {N : ℤ} {D n M e e' : ℕ} (hD : 0 < D) (hcop : IsCoprime N (D : ℤ))
    (hn : 2 ≤ n) (h0 : ∀ i < n, N + i * D ≠ 0)
    (h : (∏ i ∈ range n, (N + i * D).natAbs) * (M * 2 ^ e)
      = (n - 1).factorial * D ^ n * 2 ^ e') :
    (D = 1 ∧ N ≤ 1) ∨ (D = 2 ∧ N = -1 ∧ n = 2) ∨
      (Odd D ∧ 3 ≤ D ∧ n ≤ 6 ∧ D ^ n ∣ M ∧ N.natAbs ≤ 120 + 5 * D) := by
  have hcopi : ∀ i : ℕ, Nat.Coprime (N + i * D).natAbs D := fun i => by
    have := (IsCoprime.add_mul_right_left_iff (x := N) (y := (D : ℤ)) (z := i)).mpr hcop
    exact Int.isCoprime_iff_gcd_eq_one.mp this
  have hcopP : Nat.Coprime (∏ i ∈ range n, (N + i * D).natAbs) D :=
    Nat.Coprime.prod_left fun i _ => hcopi i
  obtain ⟨t, htn, hlow⟩ := exists_low_le (D := D) h0
  have hfac : (n - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  -- the odd parts divide the factorial
  have hoddP : ∏ i ∈ range n, ordCompl[2] (N + i * D).natAbs ∣ (n - 1).factorial := by
    have h1 : ∏ i ∈ range n, ordCompl[2] (N + i * D).natAbs
        ∣ (n - 1).factorial * D ^ n * 2 ^ e' := by
      rw [← h]
      exact (prod_dvd_prod_of_dvd _ _ fun i _ => Nat.ordCompl_dvd _ _).trans (dvd_mul_right _ _)
    have h2 : Nat.Coprime (∏ i ∈ range n, ordCompl[2] (N + i * D).natAbs) (2 ^ e') :=
      Nat.Coprime.prod_left fun i hi => (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl
        Nat.prime_two (Int.natAbs_ne_zero.mpr (h0 i (mem_range.mp hi))))).symm
    have h3 : Nat.Coprime (∏ i ∈ range n, ordCompl[2] (N + i * D).natAbs) (D ^ n) :=
      Nat.Coprime.prod_left fun i _ =>
        Nat.Coprime.pow_right _ ((hcopi i).coprime_dvd_left (Nat.ordCompl_dvd _ _))
    exact h3.dvd_of_dvd_mul_right (h2.dvd_of_dvd_mul_right h1)
  rcases Nat.even_or_odd D with hev | hodd
  · -- all the factors are odd
    right; left
    have hfull : ∏ i ∈ range n, (N + i * D).natAbs ∣ (n - 1).factorial := by
      refine (prod_congr rfl fun i _ => ?_).dvd.trans hoddP
      have h2 : ¬ 2 ∣ (N + i * D).natAbs := fun hdvd => by
        have := Nat.dvd_gcd hdvd hev.two_dvd
        rw [hcopi i] at this
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd h2, pow_zero, Nat.div_one]
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hfac) hfull
    have hD2 : 2 ≤ D := Nat.le_of_dvd hD hev.two_dvd
    have hn2 : n = 2 := by
      by_contra hne
      have h1 : stepProd D t * stepProd D (n - t) ≤ ∏ i ∈ range n, (N + i * D).natAbs := by
        rw [← prod_low htn]
        exact prod_le_prod fun i hi => hlow i (mem_range.mp hi)
      have h2 := factorial_lt_stepProd_two (r := t) (s := n - t) (by omega)
      rw [show t + (n - t) - 1 = n - 1 by omega] at h2
      have h3 := Nat.mul_le_mul (stepProd_mono hD2 t) (stepProd_mono hD2 (n - t))
      omega
    subst hn2
    have h1 := h0 0 (by omega)
    have h2 := h0 1 (by omega)
    simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, zero_mul, add_zero,
      Nat.cast_one, Nat.add_one_sub_one, Nat.factorial_one] at hle h1 h2
    have h3 : 1 ≤ N.natAbs := by omega
    have h4 : 1 ≤ (N + D).natAbs := by omega
    have h5 : N.natAbs ≤ 1 := by nlinarith
    have h6 : (N + D).natAbs ≤ 1 := by nlinarith
    omega
  by_cases hD1 : D = 1
  · -- integers
    left
    refine ⟨hD1, ?_⟩
    by_contra hN
    push Not at hN
    subst hD1
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, N = a := ⟨N.toNat, by omega⟩
    have hP : ∏ i ∈ range n, ((a : ℤ) + i * (1 : ℕ)).natAbs
        = (n - 1).factorial * (n * (a + n - 1).choose n) := by
      have e1 : ∏ i ∈ range n, ((a : ℤ) + i * (1 : ℕ)).natAbs = a.ascFactorial n := by
        rw [Nat.ascFactorial_eq_prod_range]
        exact prod_congr rfl fun i _ => by omega
      rw [e1, Nat.ascFactorial_eq_factorial_mul_choose', ← mul_assoc]
      congr 1
      rw [mul_comm]
      exact (Nat.mul_factorial_pred (by omega)).symm
    rw [hP, one_pow, mul_one, mul_assoc] at h
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfac) h
    exact not_mul_choose_dvd_two_pow (by omega) hn e' ⟨_, h1.symm⟩
  · -- odd denominators
    right; right
    have hD3 : 3 ≤ D := by
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨i₀, hi₀, hdvd⟩ := exists_erase_prod_dvd_factorial (by omega) hodd h0 hoddP
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hfac) hdvd
    have hn6 : n ≤ 6 := by
      by_contra hne
      obtain ⟨r, s, hrs, h1⟩ := exists_stepProd_le_prod_erase (D := D) htn hi₀
      have h2 := factorial_lt_stepProd_three (r := r) (s := s) (by omega)
      rw [show r + s = n - 1 by omega] at h2
      have h3 := Nat.mul_le_mul (stepProd_mono hD3 r) (stepProd_mono hD3 s)
      have h4 : ∏ i ∈ (range n).erase i₀, low D t i
          ≤ ∏ i ∈ (range n).erase i₀, (N + i * D).natAbs :=
        prod_le_prod fun i hi => hlow i (mem_range.mp (mem_of_mem_erase hi))
      omega
    refine ⟨hodd, hD3, hn6, ?_, ?_⟩
    · have h1 : D ^ n ∣ (∏ i ∈ range n, (N + i * D).natAbs) * (M * 2 ^ e) := by
        rw [h]
        exact Dvd.intro_left _ (by ring : (n - 1).factorial * 2 ^ e' * D ^ n = _)
      have h2 := (Nat.Coprime.pow_left n hcopP.symm).dvd_of_dvd_mul_left h1
      exact (Nat.Coprime.pow_left n (Nat.Coprime.pow_right e
        (Nat.coprime_two_right.mpr hodd))).dvd_of_dvd_mul_right h2
    · obtain ⟨i, hi, hne⟩ : ∃ i < n, i ≠ i₀ := by
        by_cases h1 : i₀ = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, fun h => h1 h.symm⟩
      have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hfac)
        ((dvd_prod_of_mem (fun i : ℕ => (N + i * D).natAbs)
          (mem_erase.mpr ⟨hne, mem_range.mpr hi⟩)).trans hdvd)
      have h2 : (n - 1).factorial ≤ 120 :=
        (Nat.factorial_le (by omega : n - 1 ≤ 5)).trans (by decide)
      have h3 : i * D ≤ 5 * D := Nat.mul_le_mul_right _ (by omega)
      have h4 : ((i * D : ℕ) : ℤ) = i * D := by push_cast; rfl
      omega

end Azurite.BetaInt
