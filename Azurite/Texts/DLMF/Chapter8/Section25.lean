/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11

@[expose] public section

/-!
# DLMF §8.25: Methods of computation

§8.25 points to methods; the concrete facts it relies on are proven elsewhere (series 8.7.1,
8.7.3, 8.19.8, 8.21.14, 8.21.15; continued fraction 8.9.2; recurrences 8.8.5, 8.8.6; the real
asymptotic bound of §8.11(i), `incGammaRemR_bound`). This file adds the cancellation-free series
for `P(a, x)` with a two-sided bracket, the form a correctly rounded implementation uses.

* `tsum_bracket_of_ratio`: a nonnegative series whose terms satisfy `t_{k+1} ≤ r t_k` from `N` on
  (`r < 1`) lies between `∑_{k<N} t_k` and `∑_{k<N} t_k + t_N/(1 − r)`.
* `incGammaP_eq_series` (8.7.1, real form):
  `P(a, x) = x^a e^{−x} ∑_{k≥0} x^k/Γ(a + k + 1)`, `a > 0`, `x > 0`; all terms positive.
* `incGammaP_bracket`: the bracket with `r = x/(a + N + 1) < 1`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- A nonnegative series with eventual ratio at most `r < 1`: summable, and bracketed by its partial
sum and the partial sum plus the geometric tail bound. -/
theorem tsum_bracket_of_ratio {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hrat : ∀ k, N ≤ k → t (k + 1) ≤ r * t k) :
    Summable t ∧ ∑ k ∈ Finset.range N, t k ≤ ∑' k, t k ∧
      ∑' k, t k ≤ ∑ k ∈ Finset.range N, t k + t N / (1 - r) := by
  have hgeo : ∀ k, t (k + N) ≤ t N * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + N = (k + N) + 1 by ring, pow_succ]
      calc t ((k + N) + 1) ≤ r * t (k + N) := hrat _ (Nat.le_add_left N k)
        _ ≤ r * (t N * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = t N * (r ^ k * r) := by ring
  have hG : Summable fun k => t N * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsT : Summable fun k => t (k + N) := hG.of_nonneg_of_le (fun k => ht _) hgeo
  have hs : Summable t := (summable_nat_add_iff N).1 hsT
  have hsplit := hs.sum_add_tsum_nat_add N
  have htail : ∑' k, t (k + N) ≤ t N / (1 - r) := by
    calc ∑' k, t (k + N) ≤ ∑' k, t N * r ^ k := hsT.tsum_le_tsum hgeo hG
      _ = t N / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have htail0 : 0 ≤ ∑' k, t (k + N) := tsum_nonneg fun k => ht _
  refine ⟨hs, ?_, ?_⟩
  · rw [← hsplit]; linarith
  · rw [← hsplit]; linarith

/-- The terms `x^k/Γ(a + k + 1)` of 8.7.1. -/
noncomputable def incGammaPTerm (a x : ℝ) (k : ℕ) : ℝ := x ^ k / Real.Gamma (a + k + 1)

theorem incGammaPTerm_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ incGammaPTerm a x k :=
  div_nonneg (pow_nonneg hx _) (Real.Gamma_pos_of_pos (by positivity)).le

/-- `t_{k+1} = t_k · x/(a + k + 1)`. -/
theorem incGammaPTerm_succ {a : ℝ} (ha : 0 < a) (x : ℝ) (k : ℕ) :
    incGammaPTerm a x (k + 1) = incGammaPTerm a x k * (x / (a + k + 1)) := by
  have hk : 0 < a + k + 1 := by positivity
  have hG := Real.Gamma_add_one hk.ne'
  have hG0 := (Real.Gamma_pos_of_pos hk).ne'
  rw [incGammaPTerm, incGammaPTerm, show a + ((k + 1 : ℕ) : ℝ) + 1 = (a + k + 1) + 1 by
    push_cast; ring, hG, pow_succ]
  field_simp

/-- **8.7.1, real form**: `P(a, x) = x^a e^{−x} ∑_{k≥0} x^k/Γ(a + k + 1)`, `a > 0`, `x > 0`. -/
theorem incGammaP_eq_series {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    incGammaLowerR a x / Real.Gamma a =
      x ^ a * Real.exp (-x) * ∑' k, incGammaPTerm a x k := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hz : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := dlmf_8_7_1 (a : ℂ) hz
  rw [incGammaStarCont_eq ha' hz, incGammaStar, incGammaP, incGammaLower_ofReal a hx,
    Complex.Gamma_ofReal] at h
  have hS : ∑' k : ℕ, (x : ℂ) ^ k / Gamma ((a : ℂ) + k + 1) =
      ((∑' k, incGammaPTerm a x k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [incGammaPTerm, show (a : ℂ) + k + 1 = ((a + k + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hS] at h
  have hp : (x : ℂ) ^ (a : ℂ) * (x : ℂ) ^ (-(a : ℂ)) = 1 := by
    rw [← cpow_add _ _ hx0, add_neg_cancel, cpow_zero]
  apply Complex.ofReal_injective
  rw [ofReal_div, ofReal_mul, ofReal_mul, ofReal_cpow hx.le, ofReal_exp, ofReal_neg]
  linear_combination ((x : ℂ) ^ (a : ℂ)) * h -
    ((incGammaLowerR a x : ℂ) / (Real.Gamma a : ℂ)) * hp

/-- **The series bracket for `P(a, x)`**: with `r = x/(a + N + 1) < 1`,
`x^a e^{−x} ∑_{k<N} t_k ≤ P(a, x) ≤ x^a e^{−x} (∑_{k<N} t_k + t_N/(1 − r))`. -/
theorem incGammaP_bracket {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) {N : ℕ}
    (hr : x / (a + N + 1) < 1) :
    x ^ a * Real.exp (-x) * ∑ k ∈ Finset.range N, incGammaPTerm a x k ≤
        incGammaLowerR a x / Real.Gamma a ∧
      incGammaLowerR a x / Real.Gamma a ≤ x ^ a * Real.exp (-x) *
        (∑ k ∈ Finset.range N, incGammaPTerm a x k +
          incGammaPTerm a x N / (1 - x / (a + N + 1))) := by
  have hr0 : 0 ≤ x / (a + N + 1) := by positivity
  have hrat : ∀ k, N ≤ k → incGammaPTerm a x (k + 1) ≤
      x / (a + N + 1) * incGammaPTerm a x k := by
    intro k hk
    rw [incGammaPTerm_succ ha, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (incGammaPTerm_nonneg ha hx.le k)
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    exact div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
  obtain ⟨-, h1, h2⟩ := tsum_bracket_of_ratio (incGammaPTerm_nonneg ha hx.le) hr0 hr hrat
  have hpre : 0 ≤ x ^ a * Real.exp (-x) := by positivity
  rw [incGammaP_eq_series ha hx]
  exact ⟨mul_le_mul_of_nonneg_left h1 hpre, mul_le_mul_of_nonneg_left h2 hpre⟩

end Azurite.DLMF
