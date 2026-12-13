/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.BrentZimmermann.Chapter4.ErrorFunctionSeries

@[expose] public section

/-!
# Brent–Zimmermann §4.5 (continued): the truncation error of the positive series (4.23)

For `x ≥ 0` the series `S(x) = ∑ c_j x^(2j+1)` of (4.23) has positive terms with the ratio
`t_{j+1}/t_j = 2x²/(2j+3)`, rational for dyadic `x`.  Once `r = 2x²/(2N+3) < 1` the tail is at most
a geometric series:

* `erfExpTerm_add_le`: `t_{N+k} ≤ t_N r^k`;
* `erfExpSum_tail_le`: `∑_{j≥N} t_j ≤ t_N/(1 − r)`;
* `erfExpSum_bracket`: `∑_{j<N} t_j ≤ S(x) ≤ ∑_{j<N} t_j + t_N/(1 − r)`;
* `erf_bracket`: the same for `erf x = (2/√π) e^(−x²) S(x)`.

The size of the first omitted term: `(2N+1)‼ ≥ 2^N N!` (`two_pow_mul_factorial_le_doubleFactorial`),
so `t_N ≤ x · x^(2N)/N!` (`erfExpTerm_le_pow_div_factorial`), and Algorithm 4.2's `j₀` criterion
`erfSeriesTerm_le_two_pow` applies to this series as well: `erfExpSum_tail_le_two_pow`.
-/

namespace Azurite

namespace BZ

open Real Finset

/-- `t_{j+1} = t_j · 2x²/(2j+3)`. -/
theorem erfExpTerm_succ (j : ℕ) (x : ℝ) :
    erfExpTerm (j + 1) x = erfExpTerm j x * (2 * x ^ 2 / (2 * j + 3)) := by
  unfold erfExpTerm
  have h := erfExpCoeff_succ j
  have hj : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  have e : erfExpCoeff (j + 1) = 2 * erfExpCoeff j / (2 * j + 3) := by
    rw [eq_div_iff hj]; exact h
  rw [e, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, pow_add]
  field_simp

theorem erfExpTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ erfExpTerm j x :=
  mul_nonneg (erfExpCoeff_pos j).le (pow_nonneg hx _)

theorem erfExpTerm_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < erfExpTerm j x :=
  mul_pos (erfExpCoeff_pos j) (pow_pos hx _)

/-- The ratio `2x²/(2N+3)` of the first omitted term to its predecessor. -/
noncomputable def erfExpRatio (N : ℕ) (x : ℝ) : ℝ := 2 * x ^ 2 / (2 * N + 3)

theorem erfExpRatio_nonneg (N : ℕ) (x : ℝ) : 0 ≤ erfExpRatio N x := by
  unfold erfExpRatio; positivity

theorem erfExpRatio_antitone (x : ℝ) {M N : ℕ} (h : M ≤ N) : erfExpRatio N x ≤ erfExpRatio M x := by
  unfold erfExpRatio
  have : (M : ℝ) ≤ N := by exact_mod_cast h
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- `t_{N+k} ≤ t_N r^k`, `r = 2x²/(2N+3)`, for `x ≥ 0`. -/
theorem erfExpTerm_add_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : ∀ k : ℕ,
    erfExpTerm (N + k) x ≤ erfExpTerm N x * erfExpRatio N x ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, erfExpTerm_succ, pow_succ (erfExpRatio N x) k, ← mul_assoc]
    have h1 : 2 * x ^ 2 / (2 * ((N + k : ℕ) : ℝ) + 3) ≤ erfExpRatio N x := by
      have := erfExpRatio_antitone x (Nat.le_add_right N k)
      unfold erfExpRatio at this ⊢; exact this
    have h0 : 0 ≤ 2 * x ^ 2 / (2 * ((N + k : ℕ) : ℝ) + 3) := by positivity
    exact mul_le_mul ih h1 h0
      (mul_nonneg (erfExpTerm_nonneg hx N) (pow_nonneg (erfExpRatio_nonneg N x) k))

/-- The tail `∑_{j≥N} t_j ≤ t_N/(1 − r)` when `r = 2x²/(2N+3) < 1`, `x ≥ 0`. -/
theorem erfExpSum_tail_le {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hr : erfExpRatio N x < 1) :
    ∑' k : ℕ, erfExpTerm (k + N) x ≤ erfExpTerm N x / (1 - erfExpRatio N x) := by
  have hr0 := erfExpRatio_nonneg N x
  have hs : Summable fun k : ℕ => erfExpTerm (k + N) x :=
    (summable_nat_add_iff N).2 (summable_erfExpTerm x)
  have hg : Summable fun k : ℕ => erfExpTerm N x * erfExpRatio N x ^ k :=
    (summable_geometric_of_lt_one hr0 hr).mul_left _
  calc ∑' k : ℕ, erfExpTerm (k + N) x ≤ ∑' k : ℕ, erfExpTerm N x * erfExpRatio N x ^ k := by
        refine hs.tsum_le_tsum (fun k => ?_) hg
        rw [add_comm]; exact erfExpTerm_add_le hx N k
    _ = erfExpTerm N x / (1 - erfExpRatio N x) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr, div_eq_mul_inv]

/-- The partial sums bracket `S(x)`: `∑_{j<N} t_j ≤ S(x) ≤ ∑_{j<N} t_j + t_N/(1 − r)`, for `x ≥ 0`
and `r = 2x²/(2N+3) < 1`. -/
theorem erfExpSum_bracket {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hr : erfExpRatio N x < 1) :
    ∑ j ∈ range N, erfExpTerm j x ≤ erfExpSum x ∧
      erfExpSum x ≤ ∑ j ∈ range N, erfExpTerm j x + erfExpTerm N x / (1 - erfExpRatio N x) := by
  have hs := summable_erfExpTerm x
  have hsplit := hs.sum_add_tsum_nat_add N
  rw [erfExpSum, ← hsplit]
  constructor
  · have : 0 ≤ ∑' k : ℕ, erfExpTerm (k + N) x :=
      tsum_nonneg fun k => erfExpTerm_nonneg hx _
    linarith
  · linarith [erfExpSum_tail_le hx hr]

/-- (4.23) with its truncation error: for `x ≥ 0` and `r = 2x²/(2N+3) < 1`,
`(2/√π) e^(−x²) ∑_{j<N} t_j ≤ erf x ≤ (2/√π) e^(−x²) (∑_{j<N} t_j + t_N/(1 − r))`. -/
theorem erf_bracket {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hr : erfExpRatio N x < 1) :
    2 / √π * exp (-x ^ 2) * ∑ j ∈ range N, erfExpTerm j x ≤ erf x ∧
      erf x ≤ 2 / √π * exp (-x ^ 2) *
        (∑ j ∈ range N, erfExpTerm j x + erfExpTerm N x / (1 - erfExpRatio N x)) := by
  obtain ⟨h1, h2⟩ := erfExpSum_bracket hx hr
  have hc : 0 ≤ 2 / √π * exp (-x ^ 2) := by positivity
  rw [erf_eq_exp_mul_erfExpSum]
  exact ⟨mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc⟩

/-! ### The size of the first omitted term -/

/-- `2^N N! ≤ (2N+1)‼`. -/
theorem two_pow_mul_factorial_le_doubleFactorial (N : ℕ) :
    2 ^ N * N.factorial ≤ (2 * N + 1).doubleFactorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by ring, Nat.doubleFactorial_add_two, pow_succ,
      Nat.factorial_succ]
    calc 2 ^ N * 2 * ((N + 1) * N.factorial) = (2 * (N + 1)) * (2 ^ N * N.factorial) := by ring
      _ ≤ (2 * N + 1 + 2) * (2 * N + 1).doubleFactorial := Nat.mul_le_mul (by omega) ih

/-- `c_N ≤ 1/N!`. -/
theorem erfExpCoeff_le_inv_factorial (N : ℕ) : erfExpCoeff N ≤ 1 / N.factorial := by
  unfold erfExpCoeff
  have h : (2 : ℝ) ^ N * N.factorial ≤ (2 * N + 1).doubleFactorial := by
    exact_mod_cast two_pow_mul_factorial_le_doubleFactorial N
  have hd : (0 : ℝ) < (2 * N + 1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_div_iff₀ hd hf]
  linarith

/-- `t_N ≤ x · x^(2N)/N!` for `x ≥ 0`. -/
theorem erfExpTerm_le_pow_div_factorial {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    erfExpTerm N x ≤ x * (x ^ (2 * N) / N.factorial) := by
  unfold erfExpTerm
  rw [pow_succ]
  have := erfExpCoeff_le_inv_factorial N
  have h0 : 0 ≤ x ^ (2 * N) := pow_nonneg hx _
  calc erfExpCoeff N * (x ^ (2 * N) * x) ≤ 1 / N.factorial * (x ^ (2 * N) * x) := by gcongr
    _ = x * (x ^ (2 * N) / N.factorial) := by ring

/-- Algorithm 4.2's `j₀` criterion for (4.23): if `n ln 2 ≤ N (ln N − 2 ln x − 1)` (`N ≥ 1`) and
`r = 2x²/(2N+3) < 1`, then `∑_{j≥N} t_j ≤ x · 2^(−n)/(1 − r)`. -/
theorem erfExpSum_tail_le_two_pow {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N)
    (hr : erfExpRatio N x < 1) {n : ℕ}
    (h : (n : ℝ) * Real.log 2 ≤ N * (Real.log N - 2 * Real.log x - 1)) :
    ∑' k : ℕ, erfExpTerm (k + N) x ≤ x * (2 : ℝ) ^ (-(n : ℤ)) / (1 - erfExpRatio N x) := by
  have h1 := erfExpSum_tail_le hx.le hr
  have h2 := erfExpTerm_le_pow_div_factorial hx.le N
  have h3 := erfSeriesTerm_le_two_pow hx hN h
  have hr1 : 0 < 1 - erfExpRatio N x := by linarith
  calc ∑' k : ℕ, erfExpTerm (k + N) x ≤ erfExpTerm N x / (1 - erfExpRatio N x) := h1
    _ ≤ x * (2 : ℝ) ^ (-(n : ℤ)) / (1 - erfExpRatio N x) := by
        gcongr
        calc erfExpTerm N x ≤ x * (x ^ (2 * N) / N.factorial) := h2
          _ ≤ x * (2 : ℝ) ^ (-(n : ℤ)) := by gcongr

end BZ

end Azurite
