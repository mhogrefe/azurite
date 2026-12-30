/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.ZivSpec
public import Azurite.AzBigExpFloat.Equiv.PowBracket
public import Azurite.Theory.Transcendental.BetaIntDyadic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# `B(q, n)` at an integer `n` as a rounding boundary

For a rational `q` and an integer `n ≥ 2`, `B(q, n)` is rational, and
`Azurite.BetaInt.beta_int_dyadic_cases` says when it is dyadic.

* `not_isDyadic_beta_int`: for a dyadic `q` (a float) it never is, except at `q = 1` and at
  `B(−1/2, 2) = −4`.
* `beta_int_not_mem_floatSet`: for a rational `q ≠ 1` it is no rounding boundary at precision `p`
  when `n > 64` or when the numerator and the denominator of `q` have more than `2p + 1024` bits
  together.  (At a given precision there are boundaries: `B(1/3, 2) = 9/4`.)
-/

namespace Azurite.AzBigExpFloat

/-- `Γ(x + n) = Γ(x) · x (x + 1) ⋯ (x + n − 1)` off the poles of `Γ`. -/
theorem gamma_add_nat_of_ne {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) (n : ℕ) :
    Real.Gamma (x + n) = Real.Gamma x * ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : x + n ≠ 0 := fun h => hx n (by linarith)
    rw [Finset.prod_range_succ, show x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 by push_cast; ring,
      Real.Gamma_add_one hne, ih]
    ring

/-- `B(x, n) = (n − 1)! / (x (x + 1) ⋯ (x + n − 1))` for `n ≥ 1`, off the poles of `Γ`. -/
theorem beta_nat_eq {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma x * Real.Gamma n / Real.Gamma (x + n)
      = ((n - 1).factorial : ℝ) / ∏ j ∈ Finset.range n, (x + j) := by
  have hG := Real.Gamma_ne_zero hx
  have hP : ∏ j ∈ Finset.range n, (x + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h => hx j (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [gamma_add_nat_of_ne hx, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl,
    Real.Gamma_nat_eq_factorial, Nat.add_sub_cancel]
  field_simp

/-- `(n − 1)! Dⁿ / ∏ (N + j D) = (n − 1)! / ∏ (N/D + j)`. -/
theorem factorial_mul_pow_div_prod {N D : ℝ} (hD : D ≠ 0) (c : ℝ) (n : ℕ) :
    c * D ^ n / ∏ j ∈ Finset.range n, (N + j * D) = c / ∏ j ∈ Finset.range n, (N / D + j) := by
  have hterm : ∀ j ∈ Finset.range n, N / D + (j : ℝ) = (N + j * D) / D := fun j _ => by
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    div_div_eq_mul_div]

/-- A real that is neither `0` nor a negative integer is not minus a natural number. -/
theorem ne_neg_nat_of_not_pole {av : ℝ} (ha0 : av ≠ 0) (hnp : ¬ (av < 0 ∧ ∃ k : ℤ, av = k)) :
    ∀ m : ℕ, av ≠ -m := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ha0 (by simpa using hm)
  · refine hnp ⟨?_, -(m : ℤ), by rw [hm]; push_cast; rfl⟩
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    linarith

/-- **The arguments `q`, `n ≥ 2` where `B(q, n) = M 2^k`.** -/
theorem beta_int_cases {q : ℚ} {n : ℕ} (hn : 2 ≤ n) (hx : ∀ m : ℕ, (q : ℝ) ≠ -m) (h1 : q ≠ 1)
    {M k : ℤ} (h : Real.Gamma q * Real.Gamma n / Real.Gamma (q + n) = M * (2 : ℝ) ^ k) :
    (q = -1 / 2 ∧ n = 2) ∨
      (Odd q.den ∧ 3 ≤ q.den ∧ n ≤ 6 ∧ q.den ^ n ∣ M.natAbs ∧
        q.num.natAbs ≤ 120 + 5 * q.den) := by
  have hD : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have h0 : ∀ i < n, q.num + i * (q.den : ℤ) ≠ 0 := fun i _ h' => hx i (by
    have : (q.num : ℝ) + i * q.den = 0 := by exact_mod_cast h'
    rw [hq, div_eq_iff hD.ne']
    linarith)
  have hP : (∏ i ∈ Finset.range n, ((q.num : ℝ) + i * q.den)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by exact_mod_cast h0 i (Finset.mem_range.mp hi)
  rw [beta_nat_eq hx (by omega), hq, ← factorial_mul_pow_div_prod hD.ne', div_eq_iff hP] at h
  -- in natural numbers
  have hk : (2 : ℝ) ^ k * 2 ^ (-k).toNat = 2 ^ k.toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have hR : ((n - 1).factorial : ℝ) * q.den ^ n * 2 ^ (-k).toNat
      = (∏ i ∈ Finset.range n, ((q.num : ℝ) + i * q.den)) * (M * 2 ^ k.toNat) := by
    rw [h, ← hk]
    ring
  have hZ : ((n - 1).factorial : ℤ) * (q.den : ℤ) ^ n * 2 ^ (-k).toNat
      = (∏ i ∈ Finset.range n, (q.num + i * (q.den : ℤ))) * (M * 2 ^ k.toNat) := by
    exact_mod_cast hR
  have hN := congrArg Int.natAbs hZ
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_prod,
    Int.reduceAbs] at hN
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  rcases Azurite.BetaInt.beta_int_dyadic_cases q.den_pos hcop hn h0 hN.symm with
    ⟨hd, hle⟩ | ⟨hd, hnum, h2⟩ | h3
  · exfalso
    have hqn : (q.num : ℚ) = q := Rat.intCast_num_of_den_eq_one hd
    rcases eq_or_ne q.num 1 with h2 | h2
    · exact h1 (by rw [← hqn, h2]; norm_num)
    · refine hx (-q.num).toNat ?_
      have h3 : (((-q.num).toNat : ℤ) : ℝ) = ((-q.num : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      rw [hq, hd]
      push_cast at h3 ⊢
      rw [h3]
      ring
  · left
    refine ⟨?_, h2⟩
    rw [← Rat.num_div_den q, hd, hnum]
    norm_num
  · exact Or.inr h3

/-- **`B(q, n)` is not dyadic for a dyadic `q ≠ 1`** and an integer `n ≥ 2`, except
`B(−1/2, 2) = −4`. -/
theorem not_isDyadic_beta_int {av : ℝ} (hd : IsDyadic av) {n : ℕ} (hn : 2 ≤ n)
    (hx : ∀ m : ℕ, av ≠ -m) (h1 : av ≠ 1) (h2 : ¬ (av = -1 / 2 ∧ n = 2)) :
    ¬ IsDyadic (Real.Gamma av * Real.Gamma n / Real.Gamma (av + n)) := by
  rintro ⟨M, k, h⟩
  obtain ⟨m, j, hmj⟩ := hd
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = m * 2 ^ j := ⟨_, rfl⟩
  have hav : av = q := by rw [hmj, hq]; push_cast; rfl
  rw [hav] at h hx h1 h2
  rcases beta_int_cases hn hx (by exact_mod_cast h1) h with ⟨h3, h4⟩ | ⟨hodd, h3, -⟩
  · exact h2 ⟨by rw [h3]; push_cast; rfl, h4⟩
  · -- the denominator is a power of two
    have hdvd : q.den ∣ 2 ^ (-j).toNat := by
      have h5 : q = ((m * 2 ^ j.toNat : ℤ) : ℚ) / ((2 ^ (-j).toNat : ℤ) : ℚ) := by
        rw [hq, eq_div_iff (by positivity)]
        push_cast
        rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
        congr 2
        omega
      have h6 := Rat.den_dvd (m * 2 ^ j.toNat) (2 ^ (-j).toNat)
      rw [Rat.divInt_eq_div, ← h5] at h6
      exact_mod_cast h6
    have := (Nat.Coprime.pow_right (-j).toNat (Nat.coprime_two_right.mpr hodd)).eq_one_of_dvd hdvd
    omega

/-- **`B(q, n)` is no rounding boundary at precision `p`** for a rational `q ≠ 1` and an integer
`n ≥ 2`, when `n > 64` or `q` has more than `2p + 1024` bits. -/
theorem beta_int_not_mem_floatSet {q : ℚ} {n : ℕ} (hn : 2 ≤ n) (hx : ∀ m : ℕ, (q : ℝ) ≠ -m)
    (h1 : q ≠ 1) (p : ℕ) [NeZero p]
    (hlong : ¬ (n ≤ 64 ∧ q.num.natAbs.size + q.den.size ≤ 2 * p + 1024)) :
    ((Real.Gamma q * Real.Gamma n / Real.Gamma (q + n) : ℝ) : EReal) ∉ floatSet (p + 1) := by
  intro hB
  have hG : Real.Gamma q * Real.Gamma n / Real.Gamma (q + n) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (Real.Gamma_ne_zero hx) ?_) (Real.Gamma_ne_zero fun m hm => ?_)
    · exact (Real.Gamma_pos_of_pos (by exact_mod_cast (by omega : 0 < n))).ne'
    · exact hx (m + n) (by push_cast; linarith)
  rcases exists_of_mem_floatSet p hB with h0 | ⟨M, k, hM0, hMlt, hMk⟩
  · exact hG h0
  rcases beta_int_cases hn hx h1 hMk.symm with ⟨h3, h4⟩ | ⟨-, -, hn6, hdvd, hnum⟩
  · refine hlong ⟨by omega, ?_⟩
    have e1 : (-1 / 2 : ℚ).num = -1 := by norm_num
    have e2 : (-1 / 2 : ℚ).den = 2 := by norm_num
    rw [h3, e1, e2]
    have e3 : Nat.size (-1 : ℤ).natAbs = 1 := by decide
    have e4 : Nat.size 2 = 2 := by decide
    omega
  · refine hlong ⟨by omega, ?_⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hM0) hdvd
    have hMlt' : M.natAbs < 2 ^ (p + 1) := by
      rw [Int.abs_eq_natAbs] at hMlt
      exact_mod_cast hMlt
    have h2 : q.den ^ 2 ≤ q.den ^ n := Nat.pow_le_pow_right q.den_pos hn
    have hs : q.den < 2 ^ ((p + 2) / 2) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [← pow_mul]
      exact (h2.trans hle).trans_lt (hMlt'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hs' : q.num.natAbs < 2 ^ ((p + 2) / 2 + 7) := by
      rw [pow_add]
      omega
    have h5 := Nat.size_le.mpr hs
    have h6 := Nat.size_le.mpr hs'
    omega

end Azurite.AzBigExpFloat
