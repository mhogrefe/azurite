/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section17Series

@[expose] public section

/-!
# §7.17(iii): `inverfc x` for small `x` (DLMF 7.17.3–7.17.6)

With `u = −2/ln(πx² ln(1/x))`, `v = ln ln(1/x) − 2 + ln π` and `a₂, a₃, a₄` from 7.17.4,
`dlmf_7_17_3` proves
`|inverfc x − (u^{−1/2} + a₂u^{3/2} + a₃u^{5/2} + a₄u^{7/2})| ≤ C u^{9/2}(1 + |v|)⁴`
for small `x > 0`. The bound is the order of the next term, since `a₅` has degree `4` in `v`.

Method (verification, not a fixed point):
* Let `Y₀ = u^{−1/2}(1 + P)`, `P = a₂u² + a₃u³ + a₄u⁴`, and `F = −ln erfc`. Then
  `F(Y₀) − ln(1/x) = u⁻¹(2P + P²) + ln(1+P) − ½ln(1 + u(v/2 + 1)) − ln S`, where
  `S = erfc(Y₀) Y₀ √π e^{Y₀²}` (`inverfc_D_eq`).
* `S = 1 − q/2 + 3q²/4 − 15q³/8 + O(q⁴)` with `q = 1/Y₀²`. This is Brent–Zimmermann's
  alternating remainder (`S_expansion`).
* The terms of order `u`, `u²`, `u³` cancel. These cancellations are exactly the definitions of
  `a₂, a₃, a₄`. The rest is `O(u⁴(1+|v|)⁴)` (`inverfc_core`).
* `F′ ≥ 2Y` then turns this into `|inverfc x − Y₀| = O(u^{9/2}(1+|v|)⁴)`.
-/

open Filter Topology Set Finset
open scoped Real

namespace Azurite.DLMF

theorem log_one_add_sub_le1 {w : ℝ} (hw : |w| ≤ 1 / 2) : |Real.log (1 + w) - w| ≤ 2 * w ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -w) (by rw [abs_neg]; linarith) 1
  simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg] at h
  have e : -w + Real.log (1 + w) = Real.log (1 + w) - w := by ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith), sq_abs]
  nlinarith [sq_nonneg w]

theorem log_one_add_sub_le3 {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3)| ≤ 2 * w ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -w) (by rw [abs_neg]; linarith) 3
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, sub_neg_eq_add, abs_neg] at h
  norm_num at h
  have e : -w + w ^ 2 / 2 + (-w) ^ 3 / 3 + Real.log (1 + w) =
      Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3) := by ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith),
    show |w| ^ 4 = w ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
  nlinarith [pow_nonneg (sq_nonneg w) 2, abs_nonneg w]

/-- **The `erfc` expansion in the form needed**: with `S = erfc(Y) √π Y e^{Y²}`,
`|S − (1 − 1/(2Y²) + 3/(4Y⁴) − 15/(8Y⁶))| ≤ 7/Y⁸`. -/
theorem S_expansion {Y : ℝ} (hY : 0 < Y) :
    |BZ.erfc Y * (√π * Y * Real.exp (Y ^ 2)) -
      (1 - 1 / (2 * Y ^ 2) + 3 / (4 * Y ^ 4) - 15 / (8 * Y ^ 6))| ≤ 7 / Y ^ 8 := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hE : Real.exp (-Y ^ 2) * Real.exp (Y ^ 2) = 1 := by rw [← Real.exp_add]; simp
  set M := √π * Y * Real.exp (Y ^ 2) with hM
  have hM0 : 0 < M := by positivity
  have hterm : ∀ j : ℕ, BZ.erfcTerm j Y * M = (-1) ^ j * BZ.erfcCoeff j / Y ^ (2 * j) := by
    intro j
    have e1 : BZ.erfcTerm j Y * M = (-1) ^ j * BZ.erfcCoeff j *
        (Real.exp (-Y ^ 2) * Real.exp (Y ^ 2)) * (√π * Y) / (√π * Y ^ (2 * j + 1)) := by
      simp only [BZ.erfcTerm, hM]; ring
    rw [e1, hE, pow_succ]
    field_simp
  have hc : BZ.erfcCoeff 0 = 1 ∧ BZ.erfcCoeff 1 = 1 / 2 ∧ BZ.erfcCoeff 2 = 3 / 4 ∧
      BZ.erfcCoeff 3 = 15 / 8 ∧ BZ.erfcCoeff 4 = 105 / 16 := by
    simp only [BZ.erfcCoeff, Nat.factorial]; norm_num
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  have hsum := BZ.erfc_eq_sum_add_rem hY 4
  have hrem := BZ.abs_erfcRem_le_abs_term hY 4
  have e : BZ.erfc Y * M - (1 - 1 / (2 * Y ^ 2) + 3 / (4 * Y ^ 4) - 15 / (8 * Y ^ 6)) =
      BZ.erfcRem 4 Y * M := by
    rw [hsum, add_mul, sum_mul]
    simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add, hterm, c0, c1, c2, c3]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hM0]
  have h4 : |BZ.erfcTerm 4 Y| * M = 105 / 16 / Y ^ 8 := by
    rw [← abs_of_pos hM0, ← abs_mul, hterm, c4]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Y ^ (2 * 4))]
    norm_num
  calc |BZ.erfcRem 4 Y| * M ≤ |BZ.erfcTerm 4 Y| * M := by gcongr
    _ = 105 / 16 / Y ^ 8 := h4
    _ ≤ 7 / Y ^ 8 := by gcongr; norm_num

/-- **DLMF 7.17.4**: `a₂ = v/8`. -/
noncomputable def inverfcA2 (v : ℝ) : ℝ := v / 8

/-- **DLMF 7.17.4**: `a₃ = −(v² + 6v − 6)/32`. -/
noncomputable def inverfcA3 (v : ℝ) : ℝ := -(v ^ 2 + 6 * v - 6) / 32

/-- **DLMF 7.17.4**: `a₄ = (4v³ + 27v² + 108v − 300)/384`. -/
noncomputable def inverfcA4 (v : ℝ) : ℝ := (4 * v ^ 3 + 27 * v ^ 2 + 108 * v - 300) / 384

/-- `P = a₂u² + a₃u³ + a₄u⁴`. -/
noncomputable def inverfcP (u v : ℝ) : ℝ :=
  inverfcA2 v * u ^ 2 + inverfcA3 v * u ^ 3 + inverfcA4 v * u ^ 4

theorem inverfcA_bounds (v : ℝ) :
    |inverfcA2 v| ≤ (1 + |v|) / 8 ∧ |inverfcA3 v| ≤ (1 + |v|) ^ 2 / 2 ∧
      |inverfcA4 v| ≤ 2 * (1 + |v|) ^ 3 ∧ |v / 2 + 1| ≤ 1 + |v| := by
  have hv := abs_nonneg v
  have h1 := abs_le.1 (le_refl |v|)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inverfcA2, abs_div]; norm_num; linarith
  · rw [inverfcA3, abs_div, abs_neg]
    have : |v ^ 2 + 6 * v - 6| ≤ |v| ^ 2 + 6 * |v| + 6 := by
      refine (abs_sub _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans ?_) (by norm_num)
      rw [abs_pow, abs_mul]; norm_num
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have e : (1 + |v|) ^ 2 = 1 + 2 * |v| + |v| ^ 2 := by ring
    rw [e, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; nlinarith [sq_nonneg |v|]
  · rw [inverfcA4, abs_div]
    have : |4 * v ^ 3 + 27 * v ^ 2 + 108 * v - 300| ≤
        4 * |v| ^ 3 + 27 * |v| ^ 2 + 108 * |v| + 300 := by
      refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      all_goals simp [abs_mul, abs_pow]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 384), div_le_iff₀ (by norm_num)]
    have e : (1 + |v|) ^ 3 = 1 + 3 * |v| + 3 * |v| ^ 2 + |v| ^ 3 := by ring
    rw [e]; nlinarith [pow_nonneg hv 2, pow_nonneg hv 3]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_div]; norm_num; linarith

section core

variable {u v : ℝ}

theorem core_P (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) :
    |inverfcP u v - inverfcA2 v * u ^ 2| ≤ u ^ 3 * (1 + |v|) ^ 2 ∧
      |inverfcP u v| ≤ u ^ 2 * (1 + |v|) / 4 ∧ |inverfcP u v| ≤ 1 / 1000 := by
  obtain ⟨b2, b3, b4, -⟩ := inverfcA_bounds v
  set V := 1 + |v| with hV
  have hV1 : 1 ≤ V := by simp [hV, abs_nonneg]
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have h1 : |inverfcP u v - inverfcA2 v * u ^ 2| ≤ u ^ 3 * V ^ 2 := by
    have e : inverfcP u v - inverfcA2 v * u ^ 2 = inverfcA3 v * u ^ 3 + inverfcA4 v * u ^ 4 := by
      simp only [inverfcP]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hu 3), abs_of_pos (pow_pos hu 4)]
    have : |inverfcA4 v| * u ^ 4 ≤ 2 * V ^ 3 * u ^ 4 := by gcongr
    have : |inverfcA3 v| * u ^ 3 ≤ V ^ 2 / 2 * u ^ 3 := by gcongr
    have : 2 * V ^ 3 * u ^ 4 ≤ V ^ 2 / 2 * u ^ 3 := by
      have : 0 < V ^ 2 * u ^ 3 := by positivity
      nlinarith
    linarith
  have h2 : |inverfcP u v| ≤ u ^ 2 * V / 4 := by
    have := abs_sub_abs_le_abs_sub (inverfcP u v) (inverfcA2 v * u ^ 2)
    rw [abs_mul, abs_of_pos (pow_pos hu 2)] at this
    have hA : |inverfcA2 v| * u ^ 2 ≤ V / 8 * u ^ 2 := by gcongr
    have : u ^ 3 * V ^ 2 ≤ u ^ 2 * V / 100 := by
      have : u ^ 3 * V ^ 2 = u ^ 2 * V * (u * V) := by ring
      rw [this]
      have : 0 ≤ u ^ 2 * V := by positivity
      nlinarith
    nlinarith
  refine ⟨h1, h2, h2.trans ?_⟩
  have : u ^ 2 * V = u * (u * V) := by ring
  rw [this]
  have : u * (u * V) ≤ 1 / 100 * (1 / 100) := by
    have : 0 ≤ u * V := by positivity
    exact mul_le_mul hu1 hη this (by norm_num)
  linarith

theorem core_T1 (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) :
    |u⁻¹ * (2 * inverfcP u v + inverfcP u v ^ 2) - (2 * inverfcA2 v * u + 2 * inverfcA3 v * u ^ 2 +
      2 * inverfcA4 v * u ^ 3 + inverfcA2 v ^ 2 * u ^ 3)| ≤ u ^ 4 * (1 + |v|) ^ 4 := by
  obtain ⟨hP1, hP2, -⟩ := core_P hu hη
  obtain ⟨b2, -, -, -⟩ := inverfcA_bounds v
  set V := 1 + |v| with hV
  have hV1 : 1 ≤ V := by simp [hV, abs_nonneg]
  set P := inverfcP u v
  have e : u⁻¹ * (2 * P + P ^ 2) - (2 * inverfcA2 v * u + 2 * inverfcA3 v * u ^ 2 +
      2 * inverfcA4 v * u ^ 3 + inverfcA2 v ^ 2 * u ^ 3) =
      u⁻¹ * ((P - inverfcA2 v * u ^ 2) * (P + inverfcA2 v * u ^ 2)) := by
    simp only [P, inverfcP]; field_simp; ring
  rw [e, abs_mul, abs_mul, abs_inv, abs_of_pos hu]
  have h3 : |P + inverfcA2 v * u ^ 2| ≤ u ^ 2 * V / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (pow_pos hu 2)]
    have : |inverfcA2 v| * u ^ 2 ≤ V / 8 * u ^ 2 := by gcongr
    have : 0 ≤ u ^ 2 * V := by positivity
    linarith
  calc u⁻¹ * (|P - inverfcA2 v * u ^ 2| * |P + inverfcA2 v * u ^ 2|) ≤
      u⁻¹ * (u ^ 3 * V ^ 2 * (u ^ 2 * V / 2)) := by gcongr
    _ = u ^ 4 * V ^ 3 / 2 := by field_simp
    _ ≤ u ^ 4 * V ^ 4 := by
      have : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
      have : 0 ≤ u ^ 4 := by positivity
      nlinarith [pow_pos (by linarith : (0 : ℝ) < V) 3]

theorem core_T2 (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) :
    |Real.log (1 + inverfcP u v) - (inverfcA2 v * u ^ 2 + inverfcA3 v * u ^ 3)| ≤
      3 * (u ^ 4 * (1 + |v|) ^ 4) := by
  obtain ⟨-, hP2, hP3⟩ := core_P hu hη
  obtain ⟨-, -, b4, -⟩ := inverfcA_bounds v
  set V := 1 + |v| with hV
  have hV1 : 1 ≤ V := by simp [hV, abs_nonneg]
  set P := inverfcP u v
  have hl := log_one_add_sub_le1 (w := P) (by linarith)
  have e : Real.log (1 + P) - (inverfcA2 v * u ^ 2 + inverfcA3 v * u ^ 3) =
      (Real.log (1 + P) - P) + inverfcA4 v * u ^ 4 := by simp only [P, inverfcP]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : 2 * P ^ 2 ≤ u ^ 4 * V ^ 4 := by
    have : P ^ 2 ≤ (u ^ 2 * V / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP2 2
    have : (u ^ 2 * V / 4) ^ 2 = u ^ 4 * V ^ 2 / 16 := by ring
    have : V ^ 2 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have h2 : |inverfcA4 v * u ^ 4| ≤ 2 * (u ^ 4 * V ^ 4) := by
    rw [abs_mul, abs_of_pos (pow_pos hu 4)]
    have : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
    have : |inverfcA4 v| * u ^ 4 ≤ 2 * V ^ 3 * u ^ 4 := by gcongr
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  linarith

theorem core_T3 (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) :
    |Real.log (1 + u * (v / 2 + 1)) - (u * (v / 2 + 1) - (u * (v / 2 + 1)) ^ 2 / 2 +
      (u * (v / 2 + 1)) ^ 3 / 3)| ≤ 2 * (u ^ 4 * (1 + |v|) ^ 4) := by
  obtain ⟨-, -, -, bA⟩ := inverfcA_bounds v
  have hx : |u * (v / 2 + 1)| ≤ u * (1 + |v|) := by
    rw [abs_mul, abs_of_pos hu]; gcongr
  refine (log_one_add_sub_le3 (by linarith)).trans ?_
  have : (u * (v / 2 + 1)) ^ 4 ≤ (u * (1 + |v|)) ^ 4 := by
    rw [show (u * (v / 2 + 1)) ^ 4 = |u * (v / 2 + 1)| ^ 4 by
      rw [pow_abs, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 4
  rw [mul_pow] at this
  linarith

theorem core_q (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) :
    0 < u / (1 + inverfcP u v) ^ 2 ∧ u / (1 + inverfcP u v) ^ 2 ≤ 2 * u ∧
      |u / (1 + inverfcP u v) ^ 2 - (u - 2 * inverfcA2 v * u ^ 3)| ≤ 3 * (u ^ 4 * (1 + |v|) ^ 2) ∧
      |u / (1 + inverfcP u v) ^ 2 - u| ≤ u ^ 3 * (1 + |v|) := by
  obtain ⟨hP1, hP2, hP3⟩ := core_P hu hη
  obtain ⟨b2, -, -, -⟩ := inverfcA_bounds v
  set V := 1 + |v| with hV
  have hV1 : 1 ≤ V := by simp [hV, abs_nonneg]
  have hu1 : u ≤ 1 / 100 := by nlinarith
  set P := inverfcP u v
  have hPa := abs_le.1 hP3
  have h1P : 0 < 1 + P := by linarith
  have h1P2 : (999 / 1000 : ℝ) ^ 2 ≤ (1 + P) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hq0 : 0 < u / (1 + P) ^ 2 := by positivity
  have hq2 : u / (1 + P) ^ 2 ≤ 2 * u := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq3 : |u / (1 + P) ^ 2 - (u - 2 * inverfcA2 v * u ^ 3)| ≤ 3 * (u ^ 4 * V ^ 2) := by
    have e : u / (1 + P) ^ 2 - (u - 2 * inverfcA2 v * u ^ 3) =
        u * P ^ 2 * (3 + 2 * P) / (1 + P) ^ 2 - 2 * u * (P - inverfcA2 v * u ^ 2) := by
      field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have hPP : P ^ 2 ≤ u ^ 4 * V ^ 2 / 16 := by
      have : P ^ 2 ≤ (u ^ 2 * V / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP2 2
      nlinarith
    have t1 : |u * P ^ 2 * (3 + 2 * P) / (1 + P) ^ 2| ≤ u ^ 4 * V ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + P) ^ 2), div_le_iff₀ (by positivity)]
      rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_nonneg (sq_nonneg P),
        abs_of_pos (by linarith : (0 : ℝ) < 3 + 2 * P)]
      have : u * P ^ 2 ≤ u * (u ^ 4 * V ^ 2 / 16) := by gcongr
      have : 0 ≤ u * P ^ 2 := by positivity
      have : u ^ 4 * V ^ 2 * (999 / 1000) ^ 2 ≤ u ^ 4 * V ^ 2 * (1 + P) ^ 2 := by gcongr
      have : u * (u ^ 4 * V ^ 2 / 16) * 4 ≤ u ^ 4 * V ^ 2 * (999 / 1000) ^ 2 := by
        have : 0 ≤ u ^ 4 * V ^ 2 := by positivity
        nlinarith
      nlinarith
    have t2 : |2 * u * (P - inverfcA2 v * u ^ 2)| ≤ 2 * (u ^ 4 * V ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * u)]
      calc 2 * u * |P - inverfcA2 v * u ^ 2| ≤ 2 * u * (u ^ 3 * V ^ 2) := by gcongr
        _ = 2 * (u ^ 4 * V ^ 2) := by ring
    linarith
  refine ⟨hq0, hq2, hq3, ?_⟩
  have h2a : |2 * inverfcA2 v * u ^ 3| ≤ u ^ 3 * V / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hu 3)]; norm_num
    have : |inverfcA2 v| * u ^ 3 ≤ V / 8 * u ^ 3 := by gcongr
    linarith
  have h3 : 3 * (u ^ 4 * V ^ 2) ≤ 3 / 100 * (u ^ 3 * V) := by
    have : u ^ 4 * V ^ 2 = u ^ 3 * V * (u * V) := by ring
    rw [this]
    have : 0 ≤ u ^ 3 * V := by positivity
    nlinarith
  have := abs_sub_abs_le_abs_sub (u / (1 + P) ^ 2 - u) (-(2 * inverfcA2 v * u ^ 3))
  rw [abs_neg] at this
  have e : u / (1 + P) ^ 2 - u - -(2 * inverfcA2 v * u ^ 3) =
      u / (1 + P) ^ 2 - (u - 2 * inverfcA2 v * u ^ 3) := by ring
  rw [e] at this
  have : 0 ≤ u ^ 3 * V := by positivity
  linarith

theorem poly_q_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |((-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) -
      (-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) ^ 2 / 2 +
      (-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) ^ 3 / 3) -
        (-q / 2 + 5 * q ^ 2 / 8 - 37 * q ^ 3 / 24)| ≤ 10 * q ^ 4 := by
  have e : ((-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) -
      (-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) ^ 2 / 2 +
      (-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) ^ 3 / 3) -
        (-q / 2 + 5 * q ^ 2 / 8 - 37 * q ^ 3 / 24) =
      q ^ 4 * (-33 / 32 + 21 * q / 32 - 27 * q ^ 2 / 128 - 45 * q ^ 3 / 16 +
        675 * q ^ 4 / 256 - 1125 * q ^ 5 / 512) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
  have : q ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1
  have : q ^ 4 ≤ 1 := pow_le_one₀ hq0 hq1
  have : q ^ 5 ≤ 1 := pow_le_one₀ hq0 hq1
  have : 0 ≤ q ^ 2 := by positivity
  have : 0 ≤ q ^ 3 := by positivity
  have : 0 ≤ q ^ 4 := by positivity
  have : 0 ≤ q ^ 5 := by positivity
  rw [abs_le]; constructor <;> linarith

theorem cubic_diff_bound {z w a : ℝ} (hz : |z| ≤ 3 * a) (hw : |w| ≤ 2 * a) (ha : 0 ≤ a)
    (ha1 : a ≤ 1 / 100) :
    |(z - z ^ 2 / 2 + z ^ 3 / 3) - (w - w ^ 2 / 2 + w ^ 3 / 3)| ≤ 15 / 14 * |z - w| := by
  have e : (z - z ^ 2 / 2 + z ^ 3 / 3) - (w - w ^ 2 / 2 + w ^ 3 / 3) =
      (z - w) * (1 - (z + w) / 2 + (z ^ 2 + z * w + w ^ 2) / 3) := by ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have a1 := abs_le.1 hz
  have a2 := abs_le.1 hw
  have : z ^ 2 ≤ 9 * a ^ 2 := by nlinarith
  have : w ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have : |z * w| ≤ 6 * a ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg z, abs_nonneg w]
  have := abs_le.1 this
  rw [abs_le]; constructor <;> nlinarith

theorem poly_qu_bound {u q V a : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 100) (hV1 : 1 ≤ V)
    (hq0 : 0 < q) (hq2 : q ≤ 2 * u) (hq3 : |q - (u - 2 * a * u ^ 3)| ≤ 3 * (u ^ 4 * V ^ 2))
    (hq4 : |q - u| ≤ u ^ 3 * V) :
    |(-q / 2 + 5 * q ^ 2 / 8 - 37 * q ^ 3 / 24) -
      (-u / 2 + a * u ^ 3 + 5 * u ^ 2 / 8 - 37 * u ^ 3 / 24)| ≤ 5 * (u ^ 4 * V ^ 2) := by
  have e : (-q / 2 + 5 * q ^ 2 / 8 - 37 * q ^ 3 / 24) -
      (-u / 2 + a * u ^ 3 + 5 * u ^ 2 / 8 - 37 * u ^ 3 / 24) =
      -(q - (u - 2 * a * u ^ 3)) / 2 + 5 / 8 * ((q - u) * (q + u)) -
        37 / 24 * ((q - u) * (q ^ 2 + q * u + u ^ 2)) := by ring
  rw [e]
  have t2 : |(q - u) * (q + u)| ≤ 3 * (u ^ 4 * V) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q + u)]
    calc |q - u| * (q + u) ≤ u ^ 3 * V * (3 * u) := by gcongr; linarith
      _ = 3 * (u ^ 4 * V) := by ring
  have t3 : |(q - u) * (q ^ 2 + q * u + u ^ 2)| ≤ u ^ 4 * V := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q ^ 2 + q * u + u ^ 2)]
    have : q ^ 2 + q * u + u ^ 2 ≤ 7 * u ^ 2 := by nlinarith
    have hV0 : 0 ≤ u ^ 4 * V := by positivity
    calc |q - u| * (q ^ 2 + q * u + u ^ 2) ≤ u ^ 3 * V * (7 * u ^ 2) := by gcongr
      _ = u ^ 4 * V * (7 * u) := by ring
      _ ≤ u ^ 4 * V * 1 := by gcongr; linarith
      _ = u ^ 4 * V := mul_one _
  have hVV : u ^ 4 * V ≤ u ^ 4 * V ^ 2 := by
    have : V ≤ V ^ 2 := by nlinarith
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have a1 := abs_add_le (-(q - (u - 2 * a * u ^ 3)) / 2) (5 / 8 * ((q - u) * (q + u)))
  have a2 := abs_sub (-(q - (u - 2 * a * u ^ 3)) / 2 + 5 / 8 * ((q - u) * (q + u)))
    (37 / 24 * ((q - u) * (q ^ 2 + q * u + u ^ 2)))
  have a3 : |-(q - (u - 2 * a * u ^ 3)) / 2| = |q - (u - 2 * a * u ^ 3)| / 2 := by
    rw [abs_div, abs_neg]; norm_num
  have a4 : |5 / 8 * ((q - u) * (q + u))| = 5 / 8 * |(q - u) * (q + u)| := by
    rw [abs_mul]; norm_num
  have a5 : |37 / 24 * ((q - u) * (q ^ 2 + q * u + u ^ 2))| =
      37 / 24 * |(q - u) * (q ^ 2 + q * u + u ^ 2)| := by rw [abs_mul]; norm_num
  have : 0 ≤ u ^ 4 * V := by positivity
  linarith

theorem core_T4 (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) {S : ℝ}
    (hS : |S - (1 - u / (1 + inverfcP u v) ^ 2 / 2 + 3 * (u / (1 + inverfcP u v) ^ 2) ^ 2 / 4 -
      15 * (u / (1 + inverfcP u v) ^ 2) ^ 3 / 8)| ≤ 7 * (u / (1 + inverfcP u v) ^ 2) ^ 4) :
    0 < S ∧ |Real.log S - (-u / 2 + inverfcA2 v * u ^ 3 + 5 * u ^ 2 / 8 - 37 * u ^ 3 / 24)| ≤
      450 * (u ^ 4 * (1 + |v|) ^ 4) := by
  obtain ⟨hq0, hq2, hq3, hq4⟩ := core_q hu hη
  generalize u / (1 + inverfcP u v) ^ 2 = q at hS hq0 hq2 hq3 hq4
  generalize hVdef : 1 + |v| = V at hη hq3 hq4 ⊢
  have hV1 : 1 ≤ V := by rw [← hVdef]; linarith [abs_nonneg v]
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq4' : q ^ 4 ≤ 16 * u ^ 4 := by
    have : q ^ 4 ≤ (2 * u) ^ 4 := pow_le_pow_left₀ hq0.le hq2 4
    nlinarith
  generalize hz₀def : -q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8 = z₀
  have hz1 : |(S - 1) - z₀| ≤ 112 * u ^ 4 := by
    rw [← hz₀def]
    have e : S - 1 - (-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) =
        S - (1 - q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8) := by ring
    rw [e]; linarith
  have hq1 : q ≤ 1 / 50 := by linarith
  have hz₀ : |z₀| ≤ 2 * u := by
    rw [← hz₀def]
    have : |-q / 2 + 3 * q ^ 2 / 4 - 15 * q ^ 3 / 8| ≤ q := by
      rw [abs_le]; constructor <;> nlinarith
    linarith
  have hz : |S - 1| ≤ 3 * u := by
    have := abs_sub_abs_le_abs_sub (S - 1) z₀
    have : 112 * u ^ 4 ≤ u := by
      have : u ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hu.le hu1 3
      nlinarith
    linarith
  have hzs : |S - 1| ≤ 1 / 2 := by linarith
  have hS0 : 0 < S := by have := abs_le.1 hzs; linarith
  refine ⟨hS0, ?_⟩
  generalize hzdef : S - 1 = z at hz1 hz hzs
  have hSz : S = 1 + z := by rw [← hzdef]; ring
  have h4 := log_one_add_sub_le3 hzs
  rw [← hSz] at h4
  have h4' : 2 * z ^ 4 ≤ 162 * u ^ 4 := by
    have : z ^ 4 ≤ (3 * u) ^ 4 := by
      rw [show z ^ 4 = |z| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 4
    nlinarith
  have h5 := cubic_diff_bound hz hz₀ hu.le hu1
  have h6 := poly_q_bound hq0.le (by linarith)
  rw [hz₀def] at h6
  have h7 := poly_qu_bound hu hu1 hV1 hq0 hq2 hq3 hq4
  -- combine
  have hV4 : u ^ 4 ≤ u ^ 4 * V ^ 4 := by
    have : 1 ≤ V ^ 4 := one_le_pow₀ hV1
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have hV24 : u ^ 4 * V ^ 2 ≤ u ^ 4 * V ^ 4 := by
    have : V ^ 2 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  set A1 := Real.log S - (z - z ^ 2 / 2 + z ^ 3 / 3)
  set A2 := (z - z ^ 2 / 2 + z ^ 3 / 3) - (z₀ - z₀ ^ 2 / 2 + z₀ ^ 3 / 3)
  set A3 := (z₀ - z₀ ^ 2 / 2 + z₀ ^ 3 / 3) - (-q / 2 + 5 * q ^ 2 / 8 - 37 * q ^ 3 / 24)
  set A4 := (-q / 2 + 5 * q ^ 2 / 8 - 37 * q ^ 3 / 24) -
    (-u / 2 + inverfcA2 v * u ^ 3 + 5 * u ^ 2 / 8 - 37 * u ^ 3 / 24)
  have e : Real.log S - (-u / 2 + inverfcA2 v * u ^ 3 + 5 * u ^ 2 / 8 - 37 * u ^ 3 / 24) =
      A1 + A2 + A3 + A4 := by simp only [A1, A2, A3, A4]; ring
  rw [e]
  have b1 := abs_add_le (A1 + A2 + A3) A4
  have b2 := abs_add_le (A1 + A2) A3
  have b3 := abs_add_le A1 A2
  have : |A2| ≤ 15 / 14 * (112 * u ^ 4) := h5.trans (by gcongr)
  have : 0 ≤ u ^ 4 * V ^ 4 := by positivity
  linarith

/-- **The core estimate**: `|u⁻¹(2P+P²) + ln(1+P) − ½ln(1 + uA) − ln S| ≤ 460 u⁴(1+|v|)⁴`. -/
theorem inverfc_core (hu : 0 < u) (hη : u * (1 + |v|) ≤ 1 / 100) {S : ℝ}
    (hS : |S - (1 - u / (1 + inverfcP u v) ^ 2 / 2 + 3 * (u / (1 + inverfcP u v) ^ 2) ^ 2 / 4 -
      15 * (u / (1 + inverfcP u v) ^ 2) ^ 3 / 8)| ≤ 7 * (u / (1 + inverfcP u v) ^ 2) ^ 4) :
    |u⁻¹ * (2 * inverfcP u v + inverfcP u v ^ 2) + Real.log (1 + inverfcP u v) -
      1 / 2 * Real.log (1 + u * (v / 2 + 1)) - Real.log S| ≤ 460 * (u ^ 4 * (1 + |v|) ^ 4) := by
  have t1 := core_T1 hu hη
  have t2 := core_T2 hu hη
  have t3 := core_T3 hu hη
  have t4 := (core_T4 hu hη hS).2
  set P := inverfcP u v
  set E1 := u⁻¹ * (2 * P + P ^ 2) - (2 * inverfcA2 v * u + 2 * inverfcA3 v * u ^ 2 +
      2 * inverfcA4 v * u ^ 3 + inverfcA2 v ^ 2 * u ^ 3)
  set E2 := Real.log (1 + P) - (inverfcA2 v * u ^ 2 + inverfcA3 v * u ^ 3)
  set E3 := Real.log (1 + u * (v / 2 + 1)) - (u * (v / 2 + 1) - (u * (v / 2 + 1)) ^ 2 / 2 +
      (u * (v / 2 + 1)) ^ 3 / 3)
  set E4 := Real.log S - (-u / 2 + inverfcA2 v * u ^ 3 + 5 * u ^ 2 / 8 - 37 * u ^ 3 / 24)
  have e : u⁻¹ * (2 * P + P ^ 2) + Real.log (1 + P) - 1 / 2 * Real.log (1 + u * (v / 2 + 1)) -
      Real.log S = E1 + E2 - 1 / 2 * E3 - E4 := by
    simp only [E1, E2, E3, E4, inverfcA2, inverfcA3, inverfcA4]; ring
  rw [e]
  have a1 := abs_add_le E1 E2
  have a2 := abs_sub (E1 + E2) (1 / 2 * E3)
  have a3 := abs_sub (E1 + E2 - 1 / 2 * E3) E4
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a2
  have : 0 ≤ u ^ 4 * (1 + |v|) ^ 4 := by positivity
  linarith

end core

/-! ### `F = −ln erfc` and the localization -/

theorem BZerfc_pos {Y : ℝ} (hY : 0 < Y) : 0 < BZ.erfc Y := by
  unfold BZ.erfc
  have := Real.sqrt_pos.2 Real.pi_pos
  have := BZ.gaussTail_pos hY 0
  positivity

theorem hasDerivAt_BZerfc (Y : ℝ) :
    HasDerivAt BZ.erfc (-(2 / √π * Real.exp (-Y ^ 2))) Y := by
  have h := (hasDerivAt_BZerf Y).const_sub 1
  have e : BZ.erfc = fun y => 1 - BZ.erf y := funext fun y => by simp [BZ.erf]
  rw [e]; exact h

/-- `F(b) − F(a) ≥ b² − a²` for `0 < a ≤ b`, with `F = −ln erfc` (since `F′ ≥ 2Y`). -/
theorem neg_log_erfc_growth {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ 2 - a ^ 2 ≤ -Real.log (BZ.erfc b) - -Real.log (BZ.erfc a) := by
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  have h := le_of_hasDerivAt_nonneg hab (φ := fun Y => -Real.log (BZ.erfc Y) - Y ^ 2)
    (φ' := fun Y => 2 / √π * Real.exp (-Y ^ 2) / BZ.erfc Y - 2 * Y)
    (fun Y hY => by
      have hY0 : 0 < Y := by linarith [hY.1]
      have := ((hasDerivAt_BZerfc Y).log (BZerfc_pos hY0).ne').neg.sub (hasDerivAt_pow 2 Y)
      convert this using 1; push_cast; ring)
    (fun Y hY => by
      have hY0 : 0 < Y := by linarith [hY.1]
      have hle := BZ.erfc_le_leading hY0
      have hpos := BZerfc_pos hY0
      rw [sub_nonneg, le_div_iff₀ hpos]
      calc 2 * Y * BZ.erfc Y ≤ 2 * Y * (Real.exp (-Y ^ 2) / (Y * √π)) := by gcongr
        _ = 2 / √π * Real.exp (-Y ^ 2) := by field_simp)
  linarith

/-- **Localization**: if `F(y) = L` and `F(Y₀) = L + D` with `|D| < Y₀²/2`, then
`|y − Y₀| ≤ |D|/Y₀`. -/
theorem locate_of_neg_log_erfc {y Y₀ L D : ℝ} (hy : 0 < y) (hY₀ : 0 < Y₀)
    (hFy : -Real.log (BZ.erfc y) = L) (hFY : -Real.log (BZ.erfc Y₀) = L + D)
    (hD : |D| < Y₀ ^ 2 / 2) : |y - Y₀| ≤ |D| / Y₀ := by
  rw [abs_le, neg_le, le_div_iff₀ hY₀, le_div_iff₀ hY₀]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hD
  rcases le_total Y₀ y with h | h
  · have g := neg_log_erfc_growth hY₀ h
    rw [hFy, hFY] at g
    have : 2 * Y₀ * (y - Y₀) ≤ y ^ 2 - Y₀ ^ 2 := by nlinarith
    have hDle : -D ≤ |D| := neg_le_abs D
    constructor <;> nlinarith
  · -- first `y ≥ Y₀/2`
    have hy2 : Y₀ / 2 ≤ y := by
      by_contra hlt
      push Not at hlt
      have g := neg_log_erfc_growth (by linarith : 0 < y) (by linarith : y ≤ Y₀ / 2)
      have g2 := neg_log_erfc_growth (by linarith : 0 < Y₀ / 2) (by linarith : Y₀ / 2 ≤ Y₀)
      rw [hFy] at g
      rw [hFY] at g2
      have : D ≤ |D| := le_abs_self D
      nlinarith
    have g := neg_log_erfc_growth hy h
    rw [hFy, hFY] at g
    have : (Y₀ - y) * Y₀ ≤ Y₀ ^ 2 - y ^ 2 := by nlinarith
    have : D ≤ |D| := le_abs_self D
    constructor <;> nlinarith

/-! ### DLMF 7.17.3–7.17.6 -/

/-- **DLMF 7.17.5**: `u = −2/ln(πx² ln(1/x))`. -/
noncomputable def inverfcU (x : ℝ) : ℝ := -2 / Real.log (π * x ^ 2 * Real.log (1 / x))

/-- **DLMF 7.17.6**: `v = ln(ln(1/x)) − 2 + ln π`. -/
noncomputable def inverfcV (x : ℝ) : ℝ := Real.log (Real.log (1 / x)) - 2 + Real.log π

theorem inverfcU_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    inverfcU x = 1 / (Real.log (1 / x) - (inverfcV x + 2) / 2) := by
  have hL : 0 < Real.log (1 / x) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hx0, hx1⟩)
  have hπ := Real.pi_pos
  have e : Real.log (π * x ^ 2 * Real.log (1 / x)) =
      Real.log π - 2 * Real.log (1 / x) + Real.log (Real.log (1 / x)) := by
    rw [Real.log_mul (by positivity) hL.ne', Real.log_mul hπ.ne' (by positivity), Real.log_pow,
      one_div, Real.log_inv]
    push_cast; ring
  rw [inverfcU, e, inverfcV]
  set X := Real.log π - 2 * Real.log (1 / x) + Real.log (Real.log (1 / x))
  rw [show Real.log (1 / x) - (Real.log (Real.log (1 / x)) - 2 + Real.log π + 2) / 2 = -X / 2 by
    simp only [X]; ring, one_div_div, div_neg, neg_div]

theorem log_pi_bounds : 0 ≤ Real.log π ∧ Real.log π ≤ 3 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos Real.pi_pos
  linarith

theorem tendsto_log_one_div : Tendsto (fun x : ℝ => Real.log (1 / x)) (𝓝[>] 0) atTop := by
  have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine this.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
  simp [one_div, Real.log_inv]

/-- For small `x`: `0 < x < 1`, `u > 0`, `u(1+|v|) ≤ 2(6 + ln ln(1/x))/ln(1/x) ≤ 1/100`. -/
theorem inverfc_eventually : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < 1 ∧ 0 < inverfcU x ∧
    inverfcU x * (1 + |inverfcV x|) ≤ 2 * (6 + Real.log (Real.log (1 / x))) / Real.log (1 / x) ∧
    inverfcU x * (1 + |inverfcV x|) ≤ 1 / 100 := by
  have hlog : ∀ᶠ L in atTop, (10000 : ℝ) ≤ L ∧ Real.log L ≤ L / 1000 := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)),
      eventually_ge_atTop 10000] with L h1 h2
    refine ⟨h2, ?_⟩
    simp only [pow_one, one_mul, add_zero] at h1
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  filter_upwards [tendsto_log_one_div.eventually hlog, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x ⟨hL1, hL2⟩ hx0 hx1
  have hx0 : 0 < x := hx0
  obtain ⟨lp0, lp3⟩ := log_pi_bounds
  set L := Real.log (1 / x)
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hv : |inverfcV x| ≤ Real.log L + 5 := by
    rw [inverfcV, abs_le]; constructor <;> linarith
  have hD : L / 2 ≤ L - (inverfcV x + 2) / 2 := by rw [inverfcV]; linarith
  have hu := inverfcU_eq hx0 hx1.2
  have hDpos : 0 < L - (inverfcV x + 2) / 2 := by linarith
  have hu0 : 0 < inverfcU x := by rw [hu]; positivity
  have hb : inverfcU x * (1 + |inverfcV x|) ≤ 2 * (6 + Real.log L) / L := by
    rw [hu, one_div_mul_eq_div, div_le_div_iff₀ hDpos (by linarith)]
    have : 0 ≤ 1 + |inverfcV x| := by positivity
    nlinarith
  refine ⟨hx0, hx1.2, hu0, hb, hb.trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem rpow_odd_half {u : ℝ} (hu : 0 < u) (k : ℕ) :
    u ^ ((2 * (k : ℝ) + 1) / 2) = u ^ k * √u := by
  rw [show (2 * (k : ℝ) + 1) / 2 = k + 1 / 2 by ring, Real.rpow_add hu, Real.rpow_natCast,
    Real.sqrt_eq_rpow]

theorem rpow_neg_half {u : ℝ} (hu : 0 < u) : u ^ (-(1 : ℝ) / 2) = 1 / √u := by
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hu.le, Real.sqrt_eq_rpow]
  exact (one_div _).symm

/-- `F(Y₀) = L + D` with `D` the expression of `inverfc_core`. -/
theorem neg_log_erfc_Y0 {u v L P : ℝ} (hu : 0 < u) (hL : 0 < L) (huinv : u⁻¹ = L - (v + 2) / 2)
    (hv : v + 2 = Real.log L + Real.log π) (huL : u * L = 1 + u * (v / 2 + 1)) (h1P : 0 < 1 + P) :
    -Real.log (BZ.erfc ((1 + P) / √u)) = L + (u⁻¹ * (2 * P + P ^ 2) + Real.log (1 + P) -
      1 / 2 * Real.log (1 + u * (v / 2 + 1)) - Real.log (BZ.erfc ((1 + P) / √u) *
        (√π * ((1 + P) / √u) * Real.exp (((1 + P) / √u) ^ 2)))) := by
  have hπ := Real.pi_pos
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  set Y₀ := (1 + P) / √u with hY₀def
  have hY₀ : 0 < Y₀ := by positivity
  have hE0 : 0 < BZ.erfc Y₀ := BZerfc_pos hY₀
  have l1 : Real.log (BZ.erfc Y₀ * (√π * Y₀ * Real.exp (Y₀ ^ 2))) =
      Real.log (BZ.erfc Y₀) + (Real.log √π + Real.log Y₀ + Y₀ ^ 2) := by
    rw [Real.log_mul hE0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hY₀.ne', Real.log_exp]
  have l2 : Real.log √π = 1 / 2 * Real.log π := by rw [Real.log_sqrt hπ.le]; ring
  have l3 : Real.log Y₀ = Real.log (1 + P) - 1 / 2 * Real.log u := by
    rw [hY₀def, Real.log_div h1P.ne' hsu.ne', Real.log_sqrt hu.le]; ring
  have l4 : Real.log (1 + u * (v / 2 + 1)) = Real.log u + Real.log L := by
    rw [← huL, Real.log_mul hu.ne' hL.ne']
  have l5 : Y₀ ^ 2 = u⁻¹ + u⁻¹ * (2 * P + P ^ 2) := by
    rw [hY₀def, div_pow, Real.sq_sqrt hu.le]; field_simp; ring
  rw [l4]
  linear_combination l1 + l3 + l5 + l2 + huinv - (1 / 2) * hv

theorem Y0_eq {u v : ℝ} (hu : 0 < u) :
    (1 + inverfcP u v) / √u = u ^ (-(1 : ℝ) / 2) + inverfcA2 v * u ^ ((3 : ℝ) / 2) +
      inverfcA3 v * u ^ ((5 : ℝ) / 2) + inverfcA4 v * u ^ ((7 : ℝ) / 2) := by
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  rw [rpow_neg_half hu, show (3 : ℝ) / 2 = (2 * ((1 : ℕ) : ℝ) + 1) / 2 by norm_num,
    show (5 : ℝ) / 2 = (2 * ((2 : ℕ) : ℝ) + 1) / 2 by norm_num,
    show (7 : ℝ) / 2 = (2 * ((3 : ℕ) : ℝ) + 1) / 2 by norm_num,
    rpow_odd_half hu, rpow_odd_half hu, rpow_odd_half hu, div_eq_iff hsu.ne']
  have hss : √u * √u = u := Real.mul_self_sqrt hu.le
  have h1 : 1 / √u * √u = 1 := by field_simp
  simp only [inverfcP]
  linear_combination -h1 - (inverfcA2 v * u + inverfcA3 v * u ^ 2 + inverfcA4 v * u ^ 3) * hss

theorem inverfc_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < inverfc x := by
  have hEy : BZ.erfc (inverfc x) = x := BZerfc_inverfc ⟨hx0, by linarith⟩
  by_contra hle
  push Not at hle
  have h1 : BZ.erf (inverfc x) ≤ BZ.erf 0 := BZerf_strictMono.monotone hle
  rw [BZ.erf_zero] at h1
  have : BZ.erfc (inverfc x) = 1 - BZ.erf (inverfc x) := by simp [BZ.erf]
  linarith

/-- **DLMF 7.17.3–7.17.6**: as `x → 0+`,
`inverfc x = u^{−1/2} + a₂u^{3/2} + a₃u^{5/2} + a₄u^{7/2} + O(u^{9/2}(1 + |v|)⁴)`. -/
theorem dlmf_7_17_3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < inverfcU x ∧
    |inverfc x - (inverfcU x ^ (-(1 : ℝ) / 2) +
      inverfcA2 (inverfcV x) * inverfcU x ^ ((3 : ℝ) / 2) +
      inverfcA3 (inverfcV x) * inverfcU x ^ ((5 : ℝ) / 2) +
      inverfcA4 (inverfcV x) * inverfcU x ^ ((7 : ℝ) / 2))| ≤
      461 * inverfcU x ^ ((9 : ℝ) / 2) * (1 + |inverfcV x|) ^ 4 := by
  filter_upwards [inverfc_eventually] with x hx
  obtain ⟨hx0, hx1, hu, -, hη⟩ := hx
  refine ⟨hu, ?_⟩
  have hL : 0 < Real.log (1 / x) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hx0, hx1⟩)
  have hueq : inverfcU x = 1 / (Real.log (1 / x) - (inverfcV x + 2) / 2) := inverfcU_eq hx0 hx1
  have huinv : (inverfcU x)⁻¹ = Real.log (1 / x) - (inverfcV x + 2) / 2 := by
    rw [hueq, one_div, inv_inv]
  have huL : inverfcU x * Real.log (1 / x) = 1 + inverfcU x * (inverfcV x / 2 + 1) := by
    have : inverfcU x * (Real.log (1 / x) - (inverfcV x + 2) / 2) = 1 := by
      rw [← huinv, mul_inv_cancel₀ hu.ne']
    linarith
  have hv : inverfcV x + 2 = Real.log (Real.log (1 / x)) + Real.log π := by
    simp only [inverfcV]; ring
  obtain ⟨-, -, hP⟩ := core_P hu hη
  have hPa := abs_le.1 hP
  have h1P : 0 < 1 + inverfcP (inverfcU x) (inverfcV x) := by linarith
  have hF := neg_log_erfc_Y0 hu hL huinv hv huL h1P
  rw [← Y0_eq hu]
  generalize inverfcU x = u at *
  generalize inverfcV x = v at *
  generalize hPdef : inverfcP u v = P at *
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  set Y₀ := (1 + P) / √u with hY₀def
  have hY₀ : 0 < Y₀ := by positivity
  have hY2 : Y₀ ^ 2 = (1 + P) ^ 2 / u := by rw [hY₀def, div_pow, Real.sq_sqrt hu.le]
  have hq : 1 / Y₀ ^ 2 = u / (1 + P) ^ 2 := by rw [hY2, one_div_div]
  have hS : |BZ.erfc Y₀ * (√π * Y₀ * Real.exp (Y₀ ^ 2)) - (1 - u / (1 + P) ^ 2 / 2 +
      3 * (u / (1 + P) ^ 2) ^ 2 / 4 - 15 * (u / (1 + P) ^ 2) ^ 3 / 8)| ≤
      7 * (u / (1 + P) ^ 2) ^ 4 := by
    have h := S_expansion hY₀
    have hY0 : Y₀ ^ 2 ≠ 0 := by positivity
    have e1 : 1 - 1 / (2 * Y₀ ^ 2) + 3 / (4 * Y₀ ^ 4) - 15 / (8 * Y₀ ^ 6) =
        1 - u / (1 + P) ^ 2 / 2 + 3 * (u / (1 + P) ^ 2) ^ 2 / 4 -
          15 * (u / (1 + P) ^ 2) ^ 3 / 8 := by
      rw [← hq]; field_simp
    have e2 : 7 / Y₀ ^ 8 = 7 * (u / (1 + P) ^ 2) ^ 4 := by rw [← hq]; field_simp
    rwa [e1, e2] at h
  have hcore := inverfc_core hu hη (hPdef ▸ hS)
  rw [hPdef] at hcore
  have hy0 := inverfc_pos hx0 hx1
  have hFy : -Real.log (BZ.erfc (inverfc x)) = Real.log (1 / x) := by
    rw [BZerfc_inverfc ⟨hx0, by linarith⟩, one_div, Real.log_inv]
  have hη4 : u ^ 4 * (1 + |v|) ^ 4 ≤ (1 / 100) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hη 4
  have hu1 : u ≤ 1 / 100 := by nlinarith [abs_nonneg v]
  have hY2big : 99 ≤ Y₀ ^ 2 := by
    rw [hY2, le_div_iff₀ hu]
    have : (999 / 1000 : ℝ) ^ 2 ≤ (1 + P) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  set D' := u⁻¹ * (2 * P + P ^ 2) + Real.log (1 + P) - 1 / 2 * Real.log (1 + u * (v / 2 + 1)) -
    Real.log (BZ.erfc Y₀ * (√π * Y₀ * Real.exp (Y₀ ^ 2)))
  have hDs : |D'| < Y₀ ^ 2 / 2 := by
    have : |D'| ≤ 460 * (1 / 100) ^ 4 := hcore.trans (by gcongr)
    linarith
  have hloc := locate_of_neg_log_erfc hy0 hY₀ hFy hF hDs
  have h9 : u ^ ((9 : ℝ) / 2) = u ^ 4 * √u := by
    rw [show (9 : ℝ) / 2 = (2 * ((4 : ℕ) : ℝ) + 1) / 2 by norm_num, rpow_odd_half hu]
  rw [h9]
  refine hloc.trans ?_
  rw [div_le_iff₀ hY₀, hY₀def]
  have hB : 0 ≤ u ^ 4 * (1 + |v|) ^ 4 := by positivity
  have e : 461 * (u ^ 4 * √u) * (1 + |v|) ^ 4 * ((1 + P) / √u) =
      461 * (1 + P) * (u ^ 4 * (1 + |v|) ^ 4) := by field_simp
  rw [e]
  have : (460 : ℝ) ≤ 461 * (1 + P) := by linarith
  nlinarith

/-- The expansion is asymptotic: `u(1 + |v|) → 0` as `x → 0+` (so each term of 7.17.3 is
`o` of the previous one). -/
theorem tendsto_inverfcU_mul : Tendsto (fun x => inverfcU x * (1 + |inverfcV x|)) (𝓝[>] 0)
    (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => 2 * (6 + Real.log L) / L) atTop (𝓝 0) := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at ht
    have h2 : Tendsto (fun L : ℝ => 12 / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have := h2.add (ht.const_mul 2)
    simp only [add_zero, mul_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
    field_simp; ring
  have h3 := h1.comp tendsto_log_one_div
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [inverfc_eventually] with x hx
    have := hx.2.2.1
    positivity
  · filter_upwards [inverfc_eventually] with x hx
    exact hx.2.2.2.1

end Azurite.DLMF
