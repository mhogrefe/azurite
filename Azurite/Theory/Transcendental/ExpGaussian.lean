/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.Gudermannian

@[expose] public section

/-!
# The parts of `e^(x + iy)` are irrational for rational `x` and `y ≠ 0`

`irrational_exp_mul_cos_rat`, `irrational_exp_mul_sin_rat`: `eˣ cos y` and `eˣ sin y` are irrational
for rational `x`, `y` with `y ≠ 0`.  Hence so are the real and imaginary parts of `e^z` and
`e^z − 1`, and Ziv loops for them need no fuel.

The Hermite–Lindemann argument of `Theory/Transcendental/Cos.lean` and `Gudermannian.lean`, for the
two numbers `α = (a + ib)/N`, `ᾱ`, roots of `f = N² X² − 2aN X + (a² + b²)`.  Let `ω = u + iv` be a
Gaussian integer (`ω = 1` for the cosine, `ω = −i` for the sine), and suppose that
`d(ω e^α + ω̄ e^ᾱ) = 2c` with integers `c ≠ 0` and `d > 0` (`re_gaussian_mul_exp_ne`).

* For every large prime `p` Mathlib's `LindemannWeierstrass.exp_polynomial_approx` gives `nₚ ∈ ℤ`
  with `p ∤ nₚ` and `gₚ ∈ ℤ[X]` of degree below `2p` with `|nₚ e^α − p gₚ(α)| ≤ C^p/(p−1)!` at both
  roots.
* `M = N^{2p}(ω gₚ(α) + ω̄ gₚ(ᾱ))` is an integer (`exists_int_scaled_aeval_conj`).
* The integer `E = 2c nₚ N^{2p} − d p M` tends to `0`, so it is `0` for large `p`, and `p` divides
  `2c nₚ N^{2p}`, which is impossible for a prime `p > max (2|c|) N` not dividing `nₚ`.
-/

namespace Azurite

open Polynomial Finset Filter Topology
open scoped Nat

/-- `N² X² − 2aN X + (a² + b²)`, with the roots `(a ± ib)/N`. -/
noncomputable def expGaussPoly (a b N : ℤ) : ℤ[X] :=
  C (N ^ 2) * X ^ 2 - C (2 * a * N) * X + C (a ^ 2 + b ^ 2)

theorem expGaussPoly_eval_zero (a b N : ℤ) : (expGaussPoly a b N).eval 0 = a ^ 2 + b ^ 2 := by
  simp [expGaussPoly]

theorem expGaussPoly_natDegree_le (a b N : ℤ) : (expGaussPoly a b N).natDegree ≤ 2 := by
  unfold expGaussPoly
  compute_degree

theorem div_mem_aroots_expGaussPoly {a b N : ℤ} (h : a ^ 2 + b ^ 2 ≠ 0) (hN : N ≠ 0) {B : ℤ}
    (hB : B ^ 2 = b ^ 2) :
    ((a : ℂ) + B * Complex.I) / N ∈ (expGaussPoly a b N).aroots ℂ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [mem_aroots]
  refine ⟨fun h0 => h ?_, ?_⟩
  · rw [← expGaussPoly_eval_zero a b N, h0, eval_zero]
  · have hB' : (b : ℂ) ^ 2 = (B : ℂ) ^ 2 := by exact_mod_cast hB.symm
    have hev : aeval (((a : ℂ) + B * Complex.I) / N) (expGaussPoly a b N)
        = (N : ℂ) ^ 2 * (((a : ℂ) + B * Complex.I) / N) ^ 2
          - 2 * a * N * (((a : ℂ) + B * Complex.I) / N) + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
      rw [expGaussPoly]
      simp only [map_add, map_sub, map_mul, aeval_C, aeval_X_pow, aeval_X]
      simp only [algebraMap_int_eq, eq_intCast]
      push_cast
      ring
    rw [hev, hB', div_pow]
    field_simp
    linear_combination (B : ℂ) ^ 2 * Complex.I_sq

/-- `N^D (ω g(α) + ω̄ g(ᾱ))` is an integer for `α = (a + ib)/N`, `ω = u + iv`, `deg g ≤ D`. -/
theorem exists_int_scaled_aeval_conj (a b u v : ℤ) {N : ℤ} (hN : N ≠ 0) (g : ℤ[X]) {D : ℕ}
    (hD : g.natDegree ≤ D) :
    ∃ M : ℤ, (N : ℂ) ^ D * (((u : ℂ) + v * Complex.I) * aeval (((a : ℂ) + b * Complex.I) / N) g
      + ((u : ℂ) - v * Complex.I) * aeval (((a : ℂ) - b * Complex.I) / N) g) = M := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  choose c d h1 h2 using exists_int_gaussian_pow a b
  refine ⟨∑ i ∈ range (D + 1), g.coeff i * N ^ (D - i) * (2 * (u * c i - v * d i)), ?_⟩
  simp only [aeval_eq_sum_range' (Nat.lt_succ_of_le hD), mul_sum, ← sum_add_distrib]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow : (N : ℂ) ^ D = N ^ (D - i) * N ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [hpow]
  simp only [zsmul_eq_mul, div_pow, h1, h2]
  field_simp
  linear_combination (2 * (g.coeff i : ℂ) * v * d i) * Complex.I_sq

/-- **Hermite–Lindemann at `(a ± ib)/N`**: `d(ω e^α + ω̄ e^ᾱ) ≠ 2c` for `α = (a + ib)/N ≠ 0`, a
Gaussian integer `ω = u + iv`, and integers `c ≠ 0`, `d > 0`. -/
theorem re_gaussian_mul_exp_ne {a b N u v c d : ℤ} (hab : a ^ 2 + b ^ 2 ≠ 0) (hN : 0 < N)
    (hc : c ≠ 0) (hd : 0 < d)
    (h : (d : ℂ) * (((u : ℂ) + v * Complex.I) * Complex.exp (((a : ℂ) + b * Complex.I) / N)
      + ((u : ℂ) - v * Complex.I) * Complex.exp (((a : ℂ) - b * Complex.I) / N)) = 2 * c) :
    False := by
  have hN0 : N ≠ 0 := hN.ne'
  set f : ℤ[X] := expGaussPoly a b N with hf
  have hf0 : f.eval 0 ≠ 0 := by rw [hf, expGaussPoly_eval_zero]; exact hab
  obtain ⟨cst, hcst⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set K : ℝ := (N : ℝ) ^ 2 * cst with hK
  set W : ℝ := (|u| : ℤ) + (|v| : ℤ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlim : Tendsto (fun p : ℕ => (2 * d * W : ℝ) * (K ^ p / ((p - 1)! : ℝ))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun p : ℕ => K ^ (p - 1) / ((p - 1)! : ℝ)) atTop (𝓝 0) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop K).comp (tendsto_sub_atTop_nat 1)
    have h3 : Tendsto (fun p : ℕ => (2 * d * W : ℝ) * K * (K ^ (p - 1) / ((p - 1)! : ℝ))) atTop
        (𝓝 0) := by
      simpa using h2.const_mul ((2 * d * W : ℝ) * K)
    refine h3.congr' (eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  -- a large prime
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes
    (max N₀ (max (f.eval 0).natAbs (max (2 * c).natAbs N.natAbs)) + 1)
  obtain ⟨nₚ, hnp, gₚ, hdeg, hbound⟩ := hcst p (by omega) hp
  have hdeg' : gₚ.natDegree ≤ 2 * p := by
    have := expGaussPoly_natDegree_le a b N
    rw [← hf] at this
    calc gₚ.natDegree ≤ p * f.natDegree - 1 := hdeg
      _ ≤ p * f.natDegree := Nat.sub_le _ _
      _ ≤ p * 2 := Nat.mul_le_mul_left p this
      _ = 2 * p := Nat.mul_comm _ _
  have hb₁ := hbound (div_mem_aroots_expGaussPoly hab hN0 (B := b) rfl)
  have hb₂ := hbound (div_mem_aroots_expGaussPoly hab hN0 (B := -b) (by ring))
  rw [zsmul_eq_mul, nsmul_eq_mul] at hb₁ hb₂
  push_cast at hb₂
  rw [neg_mul, ← sub_eq_add_neg] at hb₂
  obtain ⟨M, hM⟩ := exists_int_scaled_aeval_conj a b u v hN0 gₚ hdeg'
  -- the integer `E`
  set E : ℤ := 2 * c * nₚ * N ^ (2 * p) - d * p * M with hEdef
  have hE : (E : ℂ) = (N : ℂ) ^ (2 * p) * d
      * (((u : ℂ) + v * Complex.I) * (nₚ * Complex.exp (((a : ℂ) + b * Complex.I) / N)
          - p * aeval (((a : ℂ) + b * Complex.I) / N) gₚ)
        + ((u : ℂ) - v * Complex.I) * (nₚ * Complex.exp (((a : ℂ) - b * Complex.I) / N)
          - p * aeval (((a : ℂ) - b * Complex.I) / N) gₚ)) := by
    rw [hEdef]
    push_cast
    linear_combination (-(nₚ : ℂ) * (N : ℂ) ^ (2 * p)) * h + (d * p : ℂ) * hM
  have hω : ∀ s : ℤ, |s| = |v| → ‖(u : ℂ) + s * Complex.I‖ ≤ W := fun s hs => by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast, hW, ← hs]
    push_cast; rfl
  have hω1 := hω v rfl
  have hω2 : ‖(u : ℂ) - v * Complex.I‖ ≤ W := by
    have := hω (-v) (abs_neg v)
    rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
  have hB0 : 0 ≤ cst ^ p / ((p - 1)! : ℝ) := (norm_nonneg _).trans hb₁
  have hEle : ‖(E : ℂ)‖ ≤ (2 * d * W : ℝ) * (K ^ p / ((p - 1)! : ℝ)) := by
    rw [hE, norm_mul, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_intCast,
      abs_of_pos (by exact_mod_cast hN), abs_of_pos hdR]
    have h4 : ‖((u : ℂ) + v * Complex.I) * (nₚ * Complex.exp (((a : ℂ) + b * Complex.I) / N)
          - p * aeval (((a : ℂ) + b * Complex.I) / N) gₚ)
        + ((u : ℂ) - v * Complex.I) * (nₚ * Complex.exp (((a : ℂ) - b * Complex.I) / N)
          - p * aeval (((a : ℂ) - b * Complex.I) / N) gₚ)‖
        ≤ W * (cst ^ p / ((p - 1)! : ℝ)) + W * (cst ^ p / ((p - 1)! : ℝ)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul hω1 hb₁ (norm_nonneg _) hW0
      · rw [norm_mul]; exact mul_le_mul hω2 hb₂ (norm_nonneg _) hW0
    have hNp : (0 : ℝ) ≤ (N : ℝ) ^ (2 * p) * d := by positivity
    refine (mul_le_mul_of_nonneg_left h4 hNp).trans_eq ?_
    rw [hK, mul_pow, ← pow_mul]
    ring
  have hlt : ‖(E : ℂ)‖ < 1 := hEle.trans_lt (hN₀ p (by omega))
  have hE0 : E = 0 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs] at hlt
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
  -- `p ∣ 2c nₚ N^{2p}`, impossible
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ 2 * c * nₚ * N ^ (2 * p) := ⟨d * M, by linear_combination hE0⟩
  rcases hpZ.dvd_or_dvd hdvd with h2 | h2
  · rcases hpZ.dvd_or_dvd h2 with h3 | h3
    · have h5 : p ∣ (2 * c).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr h3
        rwa [Int.natAbs_natCast] at this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero two_ne_zero hc)) h5
      omega
    · exact hnp h3
  · have h3 := hpZ.dvd_of_dvd_pow h2
    have h5 : p ∣ N.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h3
      rwa [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hN0) h5
    omega

/-- `ω e^z + ω̄ e^z̄ = 2 eˣ (u cos y − v sin y)`, `z = x + iy`, `ω = u + iv`. -/
theorem gaussian_mul_exp_add_conj (x y u v : ℝ) :
    ((u : ℂ) + v * Complex.I) * Complex.exp ((x : ℂ) + y * Complex.I)
      + ((u : ℂ) - v * Complex.I) * Complex.exp ((x : ℂ) - y * Complex.I)
      = ((2 * (Real.exp x * (u * Real.cos y - v * Real.sin y)) : ℝ) : ℂ) := by
  rw [Complex.exp_add, sub_eq_add_neg (x : ℂ), Complex.exp_add, ← neg_mul, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  linear_combination (2 * Complex.exp x * v * Complex.sin y) * Complex.I_sq

/-- `eˣ(u cos y − v sin y)` is not a nonzero rational for rational `x`, `y` with `y ≠ 0`. -/
theorem exp_mul_trig_rat_ne (x : ℚ) {y : ℚ} (hy : y ≠ 0) (u v : ℤ) {q : ℚ} (hq : q ≠ 0) :
    Real.exp x * (u * Real.cos y - v * Real.sin y) ≠ q := by
  intro h
  have hxd : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have hyd : (0 : ℤ) < y.den := by exact_mod_cast y.den_pos
  have hb : y.num * (x.den : ℤ) ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hy) hxd.ne'
  refine re_gaussian_mul_exp_ne (a := x.num * y.den) (b := y.num * x.den) (N := x.den * y.den)
    (u := u) (v := v) (c := q.num) (d := q.den) ?_ (mul_pos hxd hyd) (Rat.num_ne_zero.mpr hq)
    (by exact_mod_cast q.den_pos) ?_
  · have : 0 < (y.num * (x.den : ℤ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (x.num * (y.den : ℤ))]
  · have hxd' : (x.den : ℂ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    have hyd' : (y.den : ℂ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    have hqd' : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hx' : (((x : ℝ)) : ℂ) = x.num / x.den := by
      rw [Complex.ofReal_ratCast]; exact Rat.cast_def x
    have hy' : (((y : ℝ)) : ℂ) = y.num / y.den := by
      rw [Complex.ofReal_ratCast]; exact Rat.cast_def y
    have hq' : (((q : ℝ)) : ℂ) = q.num / q.den := by
      rw [Complex.ofReal_ratCast]; exact Rat.cast_def q
    have key := gaussian_mul_exp_add_conj x y u v
    rw [h, Complex.ofReal_mul, hq', hx', hy'] at key
    push_cast at key ⊢
    rw [show ((x.num : ℂ) * y.den + y.num * x.den * Complex.I) / (x.den * y.den)
        = x.num / x.den + y.num / y.den * Complex.I by field_simp,
      show ((x.num : ℂ) * y.den - y.num * x.den * Complex.I) / (x.den * y.den)
        = x.num / x.den - y.num / y.den * Complex.I by field_simp, key]
    field_simp

/-- **`eˣ cos y` is irrational** for rational `x`, `y` with `y ≠ 0`. -/
theorem irrational_exp_mul_cos_rat (x : ℚ) {y : ℚ} (hy : y ≠ 0) :
    Irrational (Real.exp x * Real.cos y) := by
  rintro ⟨q, hq⟩
  have hc : Real.cos y ≠ 0 := (irrational_cos_rat hy).ne_zero
  refine exp_mul_trig_rat_ne x hy 1 0 (q := q) (fun h => ?_) ?_
  · rw [h, Rat.cast_zero] at hq
    exact mul_ne_zero (Real.exp_pos _).ne' hc hq.symm
  · rw [hq]; push_cast; ring

/-- **`eˣ sin y` is irrational** for rational `x`, `y` with `y ≠ 0`. -/
theorem irrational_exp_mul_sin_rat (x : ℚ) {y : ℚ} (hy : y ≠ 0) :
    Irrational (Real.exp x * Real.sin y) := by
  rintro ⟨q, hq⟩
  have hc : Real.sin y ≠ 0 := (irrational_sin_rat hy).ne_zero
  refine exp_mul_trig_rat_ne x hy 0 (-1) (q := q) (fun h => ?_) ?_
  · rw [h, Rat.cast_zero] at hq
    exact mul_ne_zero (Real.exp_pos _).ne' hc hq.symm
  · rw [hq]; push_cast; ring

end Azurite
