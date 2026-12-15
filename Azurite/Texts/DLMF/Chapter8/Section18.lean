/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section17
public import Azurite.Texts.DLMF.Chapter8.Section13

@[expose] public section

/-!
# DLMF §8.18(i): large `a` or `b` (8.18.1)

`n` integrations by parts give the exact identity (`regIncBeta_expand`)
`I_x(a, b) = Γ(a + b) (∑_{k<n} x^{a+k}(1 − x)^{b−1−k}/(Γ(a + k + 1)Γ(b − k)) + Jₙ/(Γ(a + n)Γ(b − n)))`,
`Jₙ = ∫₀^x t^{a+n−1}(1 − t)^{b−n−1} dt ≤ M x^{a+n}/(a + n)`, with the entire `1/Γ` (`rG`).
-/

open Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `Jₖ = ∫₀^x t^{a+k−1}(1 − t)^{b−k−1} dt`. -/
noncomputable def ibJ (a b x : ℝ) (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ (a + k - 1) * (1 - t) ^ (b - k - 1)

theorem continuousOn_one_sub_rpow {x : ℝ} (hx1 : x < 1) (c : ℝ) {α : ℝ} (hαx : α ≤ x) :
    ContinuousOn (fun t : ℝ => (1 - t) ^ c) (uIcc α x) := fun t ht => by
  rw [uIcc_of_le hαx] at ht
  exact ((continuousAt_const.sub continuousAt_id).rpow_const
    (Or.inl (ne_of_gt (by show (0 : ℝ) < 1 - t; linarith [ht.2])))).continuousWithinAt

theorem intervalIntegrable_ibJ {a b x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {k : ℕ}
    (hak : 0 < a + k) :
    IntervalIntegrable (fun t : ℝ => t ^ (a + k - 1) * (1 - t) ^ (b - k - 1)) volume 0 x :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
    (continuousOn_one_sub_rpow hx1 _ hx0)

/-- Integration by parts: `(a + k) Jₖ = x^{a+k}(1 − x)^{b−k−1} + (b − k − 1) J_{k+1}`. -/
theorem ibJ_parts {a b x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {k : ℕ} (hak : 0 < a + k) :
    (a + k) * ibJ a b x k = x ^ (a + k) * (1 - x) ^ (b - k - 1) + (b - k - 1) * ibJ a b x (k + 1) := by
  have hak1 : 0 < a + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hI0 := intervalIntegrable_ibJ (b := b) hx0 hx1 hak
  have hI1 := intervalIntegrable_ibJ (b := b) hx0 hx1 hak1
  have e1 : ∀ t : ℝ, t ^ (a + ((k + 1 : ℕ) : ℝ) - 1) * (1 - t) ^ (b - ((k + 1 : ℕ) : ℝ) - 1) =
      t ^ (a + k) * (1 - t) ^ (b - k - 1 - 1) := fun t => by
    push_cast; ring_nf
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => t ^ (a + k) * (1 - t) ^ (b - k - 1))
      ((a + k) * (t ^ (a + k - 1) * (1 - t) ^ (b - k - 1)) -
        (b - k - 1) * (t ^ (a + ((k + 1 : ℕ) : ℝ) - 1) *
          (1 - t) ^ (b - ((k + 1 : ℕ) : ℝ) - 1))) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 := (hasDerivAt_id t).rpow_const (p := a + k) (Or.inl ht.1.ne')
    have h2 := ((hasDerivAt_id t).const_sub 1).rpow_const (p := b - k - 1) (Or.inl ht1.ne')
    refine (h1.mul h2).congr_deriv ?_
    rw [e1]
    simp only [id]
    ring
  have hc : ContinuousOn (fun t : ℝ => t ^ (a + k) * (1 - t) ^ (b - k - 1)) (Icc 0 x) := by
    refine (continuousOn_id.rpow_const fun _ _ => Or.inr hak.le).mul ?_
    have := continuousOn_one_sub_rpow hx1 (b - k - 1) hx0
    rwa [uIcc_of_le hx0] at this
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hc hd
    ((hI0.const_mul _).sub (hI1.const_mul _))
  rw [intervalIntegral.integral_sub (hI0.const_mul _) (hI1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Real.zero_rpow hak.ne', zero_mul, sub_zero] at h
  rw [ibJ, ibJ]
  linarith

/-- **The exact expansion**: `I_x(a, b) = Γ(a + b)(∑_{k<n} x^{a+k}(1 − x)^{b−1−k} rG(a + k + 1) rG(b − k)
+ rG(a + n) rG(b − n) Jₙ)` (`a, b > 0`, `0 ≤ x < 1`; `rG = 1/Γ`). -/
theorem regIncBeta_expand {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) : regIncBeta a b x = Real.Gamma (a + b) *
      (∑ k ∈ Finset.range n, x ^ (a + k) * (1 - x) ^ (b - 1 - k) * rG (a + k + 1) * rG (b - k) +
        rG (a + n) * rG (b - n) * ibJ a b x n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, sub_zero, zero_add]
    rw [regIncBeta, betaR, rG, rG, show ibJ a b x 0 = incBeta a b x by simp [ibJ, incBeta]]
    have := (Real.Gamma_pos_of_pos ha).ne'
    have := (Real.Gamma_pos_of_pos hb).ne'
    field_simp
  | succ n ih =>
    have hak : 0 < a + n := by positivity
    have hp := ibJ_parts (b := b) hx0 hx1 hak
    have e1 : rG (a + n) = (a + n) * rG (a + n + 1) := rG_eq_mul _
    have e2 : rG (b - ((n + 1 : ℕ) : ℝ)) = rG (b - n) * (b - n - 1) := by
      rw [rG_eq_mul (b - ((n + 1 : ℕ) : ℝ)), show b - ((n + 1 : ℕ) : ℝ) + 1 = b - n by
        push_cast; ring]
      push_cast; ring
    rw [ih, Finset.sum_range_succ, e1, e2, show a + ((n + 1 : ℕ) : ℝ) = a + n + 1 by push_cast; ring,
      show b - 1 - (n : ℝ) = b - n - 1 by ring]
    linear_combination Real.Gamma (a + b) * rG (a + n + 1) * rG (b - n) * hp

/-- `0 ≤ Jₙ ≤ M x^{a+n}/(a + n)` with `M = max 1 ((1 − x)^{b−n−1})`. -/
theorem ibJ_bound {a b x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {n : ℕ} (han : 0 < a + n) :
    0 ≤ ibJ a b x n ∧ ibJ a b x n ≤ max 1 ((1 - x) ^ (b - n - 1)) * (x ^ (a + n) / (a + n)) := by
  set M := max 1 ((1 - x) ^ (b - n - 1))
  have hI := intervalIntegrable_ibJ (b := b) hx0 hx1 han
  have hle : ∀ t ∈ Icc (0 : ℝ) x, (1 - t) ^ (b - n - 1) ≤ M := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    rcases le_or_gt 0 (b - n - 1) with hc | hc
    · exact (Real.rpow_le_one ht1.le (by linarith [ht.1]) hc).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) hc.le).trans
        (le_max_right _ _)
  constructor
  · exact intervalIntegral.integral_nonneg hx0 fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  · have h2 : IntervalIntegrable (fun t : ℝ => M * t ^ (a + n - 1)) volume 0 x :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M
    calc ibJ a b x n ≤ ∫ t in (0 : ℝ)..x, M * t ^ (a + n - 1) := by
          refine intervalIntegral.integral_mono_on hx0 hI h2 fun t ht => ?_
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left (hle t ht) (Real.rpow_nonneg ht.1 _)
      _ = M * (x ^ (a + n) / (a + n)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
            sub_add_cancel, Real.zero_rpow han.ne', sub_zero]

/-- **DLMF 8.18.1**: for fixed `b > 0`, `0 < x < 1` and each `n`,
`I_x(a, b) = Γ(a + b) x^a (1 − x)^{b−1} (∑_{k<n} (x/(1 − x))ᵏ/(Γ(a + k + 1)Γ(b − k)) + O(1/Γ(a + n + 1)))`
as `a → ∞`: the remainder is at most `C/Γ(a + n + 1)` for all `a > 0` (`rG = 1/Γ`). -/
theorem dlmf_8_18_1 {b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      |regIncBeta a b x - Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1) *
        ∑ k ∈ Finset.range n, rG (a + k + 1) * rG (b - k) * (x / (1 - x)) ^ k| ≤
      C * (Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1) * rG (a + n + 1)) := by
  have hx0 := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  refine ⟨|rG (b - n)| * max 1 ((1 - x) ^ (b - n - 1)) * x ^ n * (1 - x) ^ (1 - b),
    fun a ha => ?_⟩
  have han : 0 < a + n := by positivity
  have hG := Real.Gamma_pos_of_pos (show 0 < a + b by linarith)
  have hterm : ∀ k : ℕ, x ^ (a + k) * (1 - x) ^ (b - 1 - k) * rG (a + k + 1) * rG (b - k) =
      x ^ a * (1 - x) ^ (b - 1) * (rG (a + k + 1) * rG (b - k) * (x / (1 - x)) ^ k) := by
    intro k
    rw [Real.rpow_add hx0, Real.rpow_natCast, Real.rpow_sub h1x, Real.rpow_natCast, div_pow]
    field_simp
  rw [regIncBeta_expand (a := a) ha hb hx0.le hx.2 n]
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_add, show Real.Gamma (a + b) * (x ^ a * (1 - x) ^ (b - 1) *
    ∑ k ∈ Finset.range n, rG (a + k + 1) * rG (b - k) * (x / (1 - x)) ^ k) =
    Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1) *
    ∑ k ∈ Finset.range n, rG (a + k + 1) * rG (b - k) * (x / (1 - x)) ^ k by ring, add_sub_cancel_left]
  obtain ⟨hJ0, hJ1⟩ := ibJ_bound (b := b) hx0.le hx.2 han
  have hrg : rG (a + n) = (a + n) * rG (a + n + 1) := rG_eq_mul _
  have hrg0 : 0 < rG (a + n + 1) := rG_pos (by linarith)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hG, hrg, abs_of_pos (mul_pos han hrg0),
    abs_of_nonneg hJ0]
  have hxa : x ^ (a + n) = x ^ a * x ^ n := by rw [Real.rpow_add hx0, Real.rpow_natCast]
  have h1b : (1 - x) ^ (b - 1) * (1 - x) ^ (1 - b) = 1 := by
    rw [← Real.rpow_add h1x]; simp
  calc Real.Gamma (a + b) * ((a + n) * rG (a + n + 1) * |rG (b - n)| * ibJ a b x n)
      = Real.Gamma (a + b) * ((a + n) * rG (a + n + 1)) * |rG (b - n)| * ibJ a b x n := by ring
    _ ≤ Real.Gamma (a + b) * ((a + n) * rG (a + n + 1)) * |rG (b - n)| *
        (max 1 ((1 - x) ^ (b - n - 1)) * (x ^ (a + n) / (a + n))) := by
        gcongr
    _ = _ := by
        rw [hxa]
        field_simp
        linear_combination (-|rG (b - n)|) * h1b

/-- **DLMF 8.18.1, exact case**: for `b = m ∈ {1, 2, …}` and `n ≥ m` the `O`-term vanishes. -/
theorem dlmf_8_18_1_exact {m n : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m) {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    regIncBeta a m x = Real.Gamma (a + m) *
      ∑ k ∈ Finset.range n, x ^ (a + k) * (1 - x) ^ ((m : ℝ) - 1 - k) * rG (a + k + 1) * rG (m - k) := by
  rw [regIncBeta_expand ha (by exact_mod_cast hm) hx.1 hx.2 n]
  have h0 : rG ((m : ℝ) - n) = 0 := by
    rw [rG, show (m : ℝ) - n = -((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn]; ring,
      Real.Gamma_neg_nat_eq_zero, inv_zero]
  rw [h0]; ring

/-- **DLMF §8.18(i), large `b`**: 8.18.1 with `a ↔ b`, `x ↔ 1 − x`, combined with 8.17.4:
for fixed `a > 0`, `0 < x < 1`,
`1 − I_x(a, b) = Γ(a + b)(1 − x)^b x^{a−1}(∑_{k<n} ((1 − x)/x)ᵏ/(Γ(b + k + 1)Γ(a − k)) + O(1/Γ(b + n + 1)))`. -/
theorem dlmf_8_18_1_large_b {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b →
      |(1 - regIncBeta a b x) - Real.Gamma (a + b) * (1 - x) ^ b * x ^ (a - 1) *
        ∑ k ∈ Finset.range n, rG (b + k + 1) * rG (a - k) * ((1 - x) / x) ^ k| ≤
      C * (Real.Gamma (a + b) * (1 - x) ^ b * x ^ (a - 1) * rG (b + n + 1)) := by
  obtain ⟨C, hC⟩ := dlmf_8_18_1 (b := a) (x := 1 - x) ha ⟨by linarith [hx.2], by linarith [hx.1]⟩ n
  refine ⟨C, fun b hb => ?_⟩
  have h := hC b hb
  rw [dlmf_8_17_4 ha hb ⟨hx.1.le, hx.2.le⟩, sub_sub_cancel, add_comm a b]
  simpa only [sub_sub_cancel] using h

end Azurite.DLMF
