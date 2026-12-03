/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Apery.Defs
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-!
# Integrality of Apéry's sequences

With `d_n = lcm(1, …, n)` (`Nat.lcmUpto n`): `aN n` is a natural number (`exists_nat_aN`) and
**`2·d_n³·bN n` is an integer** (`exists_int_bN`).

* `mul_choose_dvd_lcmUpto`: `m·C(n,m) ∣ d_n` for `1 ≤ m ≤ n`, from the partial-fraction identity
  `Σ_{j≤N} (−1)^j C(N,j)/(m+j) = 1/(m·C(m+N,N))` (`altSum_mul`);
* `choose_mul_choose_sub`: `C(n+k,k)·C(k,j) = C(n+k,k−j)·C(n+j,j)`;
* so for `1 ≤ j ≤ k ≤ n`
  `d³·t(n,k)²/(j³·t(n,j)) = C(n,k)²·C(n+k,k)·C(n+k,k−j)·(d/j)·(d/(j·C(n,j)))·(d/(j·C(k,j)))`.
-/

namespace Azurite.Apery

open Finset

/-! ### `m·C(n,m)` divides `lcm(1, …, n)` -/

/-- `Σ_{j≤N} (−1)^j C(N,j)/(x+j)`. -/
def altSum (N : ℕ) (x : ℚ) : ℚ := ∑ j ∈ range (N + 1), (-1) ^ j * (N.choose j : ℚ) / (x + j)

theorem altSum_succ (N : ℕ) (x : ℚ) : altSum (N + 1) x = altSum N x - altSum N (x + 1) := by
  unfold altSum
  have L : ∑ j ∈ range (N + 1 + 1), (-1 : ℚ) ^ j * ((N + 1).choose j : ℚ) / (x + j)
      = ∑ j ∈ range (N + 1), (-1 : ℚ) ^ (j + 1) * ((N + 1).choose (j + 1) : ℚ)
          / (x + ((j + 1 : ℕ) : ℚ)) + 1 / x := by
    rw [sum_range_succ']
    simp
  have R : ∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * (N.choose j : ℚ) / (x + j)
      = ∑ j ∈ range N, (-1 : ℚ) ^ (j + 1) * (N.choose (j + 1) : ℚ) / (x + ((j + 1 : ℕ) : ℚ))
          + 1 / x := by
    rw [sum_range_succ']
    simp
  have h1 : ∀ j ∈ range (N + 1),
      (-1 : ℚ) ^ (j + 1) * ((N + 1).choose (j + 1) : ℚ) / (x + ((j + 1 : ℕ) : ℚ))
        = (-1) ^ (j + 1) * (N.choose (j + 1) : ℚ) / (x + ((j + 1 : ℕ) : ℚ))
          - (-1) ^ j * (N.choose j : ℚ) / (x + 1 + j) := by
    intro j _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have T : ∑ j ∈ range (N + 1), (-1 : ℚ) ^ (j + 1) * (N.choose (j + 1) : ℚ)
        / (x + ((j + 1 : ℕ) : ℚ))
      = ∑ j ∈ range N, (-1 : ℚ) ^ (j + 1) * (N.choose (j + 1) : ℚ) / (x + ((j + 1 : ℕ) : ℚ)) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)]
    simp
  rw [L, sum_congr rfl h1, sum_sub_distrib, T, R]
  ring

/-- **`Σ_{j≤N} (−1)^j C(N,j)/(m+j) = 1/(m·C(m+N,N))`.** -/
theorem altSum_mul (N : ℕ) : ∀ m : ℕ, 1 ≤ m →
    altSum N m * ((m : ℚ) * ((m + N).choose N : ℚ)) = 1 := by
  induction N with
  | zero =>
    intro m hm
    have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simp [altSum]
    field_simp
  | succ N ih =>
    intro m hm
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h1 := ih m hm
    have h2 := ih (m + 1) (by omega)
    have hX : ((m + N).choose N : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left N m)).ne'
    -- the neighbouring binomial coefficients
    have r1 : ((m + N).choose N : ℚ) * ((m : ℚ) + N + 1)
        = ((m + 1 + N).choose N : ℚ) * ((m : ℚ) + 1) := by
      have := Nat.choose_mul_succ_eq (m + N) N
      rw [show m + N + 1 - N = m + 1 by omega, show m + N + 1 = m + 1 + N by ring] at this
      have h := congrArg (Nat.cast : ℕ → ℚ) this
      push_cast at h
      linear_combination h
    have r2 : ((m : ℚ) + N + 1) * ((m + N).choose N : ℚ)
        = ((m + (N + 1)).choose (N + 1) : ℚ) * ((N : ℚ) + 1) := by
      have := Nat.add_one_mul_choose_eq (m + N) N
      have h := congrArg (Nat.cast : ℕ → ℚ) this
      push_cast at h
      rw [show m + (N + 1) = m + N + 1 by ring]
      linear_combination h
    have d1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have d2 : (m : ℚ) + N + 1 ≠ 0 := by positivity
    have d3 : (N : ℚ) + 1 ≠ 0 := by positivity
    have e1 : ((m + 1 + N).choose N : ℚ)
        = ((m + N).choose N : ℚ) * ((m : ℚ) + N + 1) / ((m : ℚ) + 1) := by
      rw [eq_div_iff d1]
      linear_combination -r1
    have e2 : ((m + (N + 1)).choose (N + 1) : ℚ)
        = ((m + N).choose N : ℚ) * ((m : ℚ) + N + 1) / ((N : ℚ) + 1) := by
      rw [eq_div_iff d3]
      linear_combination -r2
    have g1 : altSum N m = 1 / ((m : ℚ) * ((m + N).choose N : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hm0 hX)]
      exact h1
    have g2 : altSum N ((m : ℚ) + 1)
        = 1 / (((m : ℚ) + 1) * ((m + 1 + N).choose N : ℚ)) := by
      have hY : ((m + 1 + N).choose N : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_left N (m + 1))).ne'
      rw [eq_div_iff (mul_ne_zero d1 hY)]
      push_cast at h2
      exact h2
    rw [altSum_succ, g1, g2, e1, e2]
    field_simp
    ring

/-- **`m·C(n,m)` divides `lcm(1, …, n)`** for `1 ≤ m ≤ n`. -/
theorem mul_choose_dvd_lcmUpto {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    m * n.choose m ∣ Nat.lcmUpto n := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hmn
  set d := Nat.lcmUpto (m + N) with hd
  have hdvd : ∀ j ∈ range (N + 1), m + j ∣ d := fun j hj =>
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩)
  have hsum : (d : ℚ) * altSum N m
      = ((∑ j ∈ range (N + 1), (-1) ^ j * ((N.choose j : ℤ))
          * ((d / (m + j) : ℕ) : ℤ) : ℤ) : ℚ) := by
    unfold altSum
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hne : ((m + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : m + j ≠ 0)
    have hq : ((d / (m + j) : ℕ) : ℚ) = (d : ℚ) / ((m : ℚ) + j) := by
      rw [Nat.cast_div (hdvd j hj) hne]
      push_cast
      rfl
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      Int.cast_natCast, hq]
    ring
  have h1 := altSum_mul N m hm
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hX : ((m + N).choose N : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left N m)).ne'
  have hd' : (d : ℚ) = ((∑ j ∈ range (N + 1), (-1) ^ j * ((N.choose j : ℤ))
      * ((d / (m + j) : ℕ) : ℤ) : ℤ) : ℚ) * ((m : ℚ) * ((m + N).choose N : ℚ)) := by
    rw [← hsum, mul_assoc, h1, mul_one]
  have hsymm : (m + N).choose N = (m + N).choose m := by
    rw [add_comm m N]
    exact Nat.choose_symm_add
  rw [hsymm] at hd'
  have hint : (d : ℤ) = (∑ j ∈ range (N + 1), (-1) ^ j * ((N.choose j : ℤ))
      * ((d / (m + j) : ℕ) : ℤ)) * ((m * (m + N).choose m : ℕ) : ℤ) := by
    have : ((d : ℤ) : ℚ) = (((∑ j ∈ range (N + 1), (-1) ^ j * ((N.choose j : ℤ))
        * ((d / (m + j) : ℕ) : ℤ)) * ((m * (m + N).choose m : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast
      push_cast at hd'
      exact hd'
    exact_mod_cast this
  exact Int.natCast_dvd_natCast.mp ⟨_, by rw [hint]; ring⟩

/-- `C(n+k,k)·C(k,j) = C(n+k,k−j)·C(n+j,j)`. -/
theorem choose_mul_choose_sub {n k j : ℕ} (hj : j ≤ k) :
    (n + k).choose k * k.choose j = (n + k).choose (k - j) * (n + j).choose j := by
  have h1 := Nat.choose_mul (n := n + k) (k := k) (s := j) hj
  have h2 := Nat.choose_mul (n := n + k) (k := n + j) (s := j) (Nat.le_add_left j n)
  have e1 : (n + k - j).choose (k - j) = (n + k - j).choose (n + j - j) := by
    rw [show n + j - j = n by omega]
    have : n + k - j = n + (k - j) := by omega
    rw [this, add_comm n (k - j)]
    exact Nat.choose_symm_add
  have e2 : (n + k).choose (n + j) = (n + k).choose (k - j) := by
    rw [← Nat.choose_symm (by omega : n + j ≤ n + k)]
    congr 1
    omega
  rw [h1, e1, ← h2, e2]

/-! ### Integers among the rationals -/

/-- `q` is an integer. -/
def IsInt (q : ℚ) : Prop := ∃ z : ℤ, q = z

theorem isInt_intCast (z : ℤ) : IsInt z := ⟨z, rfl⟩

theorem isInt_natCast (n : ℕ) : IsInt n := ⟨n, by simp⟩

theorem IsInt.add {p q : ℚ} (hp : IsInt p) (hq : IsInt q) : IsInt (p + q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a + b, by push_cast; ring⟩

theorem IsInt.mul {p q : ℚ} (hp : IsInt p) (hq : IsInt q) : IsInt (p * q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a * b, by push_cast; ring⟩

theorem IsInt.sub {p q : ℚ} (hp : IsInt p) (hq : IsInt q) : IsInt (p - q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a - b, by push_cast; ring⟩

theorem isInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem isInt_aN (n : ℕ) : IsInt (aN n) := by
  unfold aN a t
  exact isInt_sum _ _ fun k _ => ⟨(tN n k : ℤ) ^ 2, by push_cast; ring⟩

/-- The first sum: `d³/(m+1)³` is an integer for `m < n`. -/
theorem isInt_cube_div {n m : ℕ} (hm : m < n) :
    IsInt ((Nat.lcmUpto n : ℚ) ^ 3 * (1 / ((m : ℚ) + 1) ^ 3)) := by
  have hdvd : m + 1 ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨(q : ℤ) ^ 3, ?_⟩
  have hne : (m : ℚ) + 1 ≠ 0 := by positivity
  rw [hq]
  push_cast
  field_simp

/-- The second sum: `2d³·a n k·(−1)^m/(2(m+1)³·t n (m+1))` is an integer for `m < k ≤ n`. -/
theorem isInt_term {n k m : ℕ} (hm : m < k) (hk : k ≤ n) :
    IsInt (2 * (Nat.lcmUpto n : ℚ) ^ 3
      * (a n k * ((-1) ^ m / (2 * ((m : ℚ) + 1) ^ 3 * t n (m + 1))))) := by
  set j := m + 1 with hj
  set d := Nat.lcmUpto n with hd
  obtain ⟨q1, h1⟩ : j ∣ d := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨q2, h2⟩ : j * n.choose j ∣ d := mul_choose_dvd_lcmUpto (by omega) (by omega)
  obtain ⟨q3, h3⟩ : j * k.choose j ∣ d :=
    (mul_choose_dvd_lcmUpto (by omega) (by omega)).trans (Nat.lcmUpto_dvd_lcmUpto hk)
  have hX := choose_mul_choose_sub (n := n) (k := k) (j := j) (by omega)
  refine ⟨(-1) ^ m * ((n.choose k ^ 2 * (n + k).choose k * (n + k).choose (k - j)
    * q1 * q2 * q3 : ℕ) : ℤ), ?_⟩
  have hd1 : (d : ℚ) = (j : ℚ) * q1 := by exact_mod_cast h1
  have hd2 : (d : ℚ) = (j : ℚ) * (n.choose j : ℚ) * q2 := by exact_mod_cast h2
  have hd3 : (d : ℚ) = (j : ℚ) * (k.choose j : ℚ) * q3 := by exact_mod_cast h3
  have hd3' : (d : ℚ) ^ 3
      = ((j : ℚ) * q1) * ((j : ℚ) * (n.choose j : ℚ) * q2) * ((j : ℚ) * (k.choose j : ℚ) * q3) := by
    rw [← hd1, ← hd2, ← hd3]
    ring
  have hXq : ((n + k).choose k : ℚ) * (k.choose j : ℚ)
      = ((n + k).choose (k - j) : ℚ) * ((n + j).choose j : ℚ) := by exact_mod_cast hX
  have hj0 : (j : ℚ) ≠ 0 := by rw [hj]; positivity
  have hCn : (n.choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ n)).ne'
  have hBj : ((n + j).choose j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j n)).ne'
  have hcast : (m : ℚ) + 1 = (j : ℚ) := by rw [hj]; push_cast; ring
  rw [hcast, hd3']
  unfold a t tN
  push_cast
  have e1 : 2 * ((j : ℚ) * q1 * ((j : ℚ) * (n.choose j : ℚ) * q2)
        * ((j : ℚ) * (k.choose j : ℚ) * q3))
      * (((n.choose k : ℚ) * ((n + k).choose k : ℚ)) ^ 2
        * ((-1) ^ m / (2 * (j : ℚ) ^ 3 * ((n.choose j : ℚ) * ((n + j).choose j : ℚ)))))
      = (-1) ^ m * ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) * q1 * q2 * q3)
        * (((n + k).choose k : ℚ) * (k.choose j : ℚ) / ((n + j).choose j : ℚ)) := by
    field_simp
  have e2 : ((n + k).choose k : ℚ) * (k.choose j : ℚ) / ((n + j).choose j : ℚ)
      = ((n + k).choose (k - j) : ℚ) := by
    rw [div_eq_iff hBj]
    exact hXq
  rw [e1, e2]
  ring

/-- **`2·lcm(1, …, n)³·bN n` is an integer.** -/
theorem isInt_bN (n : ℕ) : IsInt (2 * (Nat.lcmUpto n : ℚ) ^ 3 * bN n) := by
  unfold bN
  rw [mul_sum]
  refine isInt_sum _ _ fun k hk => ?_
  rw [mem_range] at hk
  unfold c
  rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
  refine IsInt.add ?_ ?_
  · refine isInt_sum _ _ fun m hm => ?_
    rw [mem_range] at hm
    have ha : IsInt (a n k) := ⟨(tN n k : ℤ) ^ 2, by unfold a t; push_cast; ring⟩
    have h := (isInt_natCast 2).mul (ha.mul (isInt_cube_div hm))
    have e : 2 * (Nat.lcmUpto n : ℚ) ^ 3 * (a n k * (1 / ((m : ℚ) + 1) ^ 3))
        = ((2 : ℕ) : ℚ) * (a n k * ((Nat.lcmUpto n : ℚ) ^ 3 * (1 / ((m : ℚ) + 1) ^ 3))) := by
      push_cast
      ring
    rw [e]
    exact h
  · refine isInt_sum _ _ fun m hm => ?_
    rw [mem_range] at hm
    exact isInt_term hm (by omega)

end Azurite.Apery
