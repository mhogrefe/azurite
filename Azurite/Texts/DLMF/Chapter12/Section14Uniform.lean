/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14Scale

@[expose] public section

/-!
# DLMF §12.14(ix): uniform expansions in terms of elementary functions

The function `pcfZW a x = k^{−½}W(a, x) + ik^{½}W(a, −x)` is a multiple of `U(ia, xe^{−πi/4})`. In the variable `t′ = te^{−πi/4}` the equation is that of §12.10 with `c = ∓i` in place of `±1`, and the
horizontal half-lines that start at `t′` avoid the turning points and the cut (`lgLine_neg_I`, `lgLine_I`). So `exists_lgQ_bound_mul` applies, and real and imaginary parts give
`W(±½μ², ±μt√2)`.

* `t ≥ 1 + δ`: **12.14.25**, **12.14.26** (`dlmf_12_14_25_26`) and the derivatives; `|t| ≤ 1 − δ`: **12.14.31** (`dlmf_12_14_31`) and the derivative; every real `t`, negative `a`: **12.14.34**,
  **12.14.35** (`dlmf_12_14_34_35`).
* DLMF's `l(μ)` is complex, with an imaginary part that is exponentially small in comparison with `l`; the expansions hold with `l(μ)` itself. Errors are `O(μ^{−4n})` after `n` pairs of terms.
-/

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Half-lines -/

theorem lg_sum_mem_slitPlane {c t : ℂ} (hc : c.re = 0) (hc0 : c ≠ 0) (h : lgq c t ∈ slitPlane) : t + lgr c t ∈ slitPlane := by
  rw [mem_slitPlane_iff_not_le_zero]
  intro hle
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  rw [zero_re] at hre
  rw [zero_im] at him
  have hr := lgr_re_pos h
  have hw : (t + lgr c t) * (lgr c t - t) = -c := by have := lgr_sq c t; rw [lgq] at this; linear_combination this
  have h1 := congrArg re hw
  rw [mul_re, him, zero_mul, sub_zero, neg_re, hc, neg_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have h3 : t + lgr c t = 0 := Complex.ext h2 him
    rw [h3, zero_mul] at hw
    exact hc0 (neg_eq_zero.1 hw.symm)
  · have h3 : (t + lgr c t).re + (lgr c t - t).re = 2 * (lgr c t).re := by rw [add_re, sub_re]; ring
    rw [h2] at h3; linarith

theorem pcwω_eq : pcwω = ((√2 / 2 : ℝ) : ℂ) + ((-(√2 / 2) : ℝ) : ℂ) * I := by
  rw [pcwω, show -((π : ℂ) / 4 * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- `t² − c` on the half-line that starts at `se^{−πi/4}`. -/
theorem lgq_ray (c : ℂ) (s v : ℝ) : lgq c (((√2 / 2 * s + v : ℝ) : ℂ) + ((-(√2 / 2) * s : ℝ) : ℂ) * I) = ((v ^ 2 + √2 * v * s : ℝ) : ℂ) + ((-(s ^ 2 + √2 * v * s) : ℝ) : ℂ) * I - c := by
  have hs := sqrt_two_sq_c
  rw [lgq]; push_cast
  linear_combination (((√2 : ℝ) : ℂ) ^ 2 * s ^ 2 / 4) * I_sq + (-(s : ℂ) ^ 2 * I / 2) * hs

theorem half_abs_add_le_norm (x y : ℝ) : 1 / 2 * (|x| + |y|) ≤ ‖(x : ℂ) + y * I‖ := by
  have h1 := abs_re_le_norm ((x : ℂ) + y * I)
  have h2 := abs_im_le_norm ((x : ℂ) + y * I)
  simp at h1 h2; linarith

theorem ray_square_le (s v : ℝ) : (√2 / 2 * s + v) ^ 2 = v ^ 2 + √2 * v * s + s ^ 2 / 2 := by
  have := Real.sq_sqrt (two_pos.le : (0 : ℝ) ≤ 2); linear_combination (s ^ 2 / 4) * this

theorem re_im_add_mul_I (x y : ℝ) : ((x : ℂ) + y * I).re = x ∧ ((x : ℂ) + y * I).im = y := by simp

/-- `c = −i`, `t ≥ 1 + δ` or `|t| ≤ 1 − δ`. -/
theorem lgLine_neg_I {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s : ℝ} (hs : 1 + δ ≤ s ∨ |s| ≤ 1 - δ) : LGLineSlit (-I) (δ / 12) (-(√2 / 2) * s) (√2 / 2 * s) := fun x hx => by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ x = √2 / 2 * s + v := ⟨x - √2 / 2 * s, by linarith, by ring⟩
  have hq := lgq_ray (-I) s v
  have h2 := Real.sqrt_pos.2 two_pos
  have hsq := ray_square_le s v
  set p := √2 * v * s with hp
  have hq' : lgq (-I) (((√2 / 2 * s + v : ℝ) : ℂ) + ((-(√2 / 2) * s : ℝ) : ℂ) * I) = ((v ^ 2 + p : ℝ) : ℂ) + ((1 - s ^ 2 - p : ℝ) : ℂ) * I := by rw [hq]; push_cast; ring
  have hv2 := sq_nonneg v
  have hmem : lgq (-I) (((√2 / 2 * s + v : ℝ) : ℂ) + ((-(√2 / 2) * s : ℝ) : ℂ) * I) ∈ slitPlane := by
    rw [hq', mem_slitPlane_iff]
    rw [(re_im_add_mul_I _ _).1, (re_im_add_mul_I _ _).2]
    by_contra hcon
    push Not at hcon
    obtain ⟨h3, h4⟩ := hcon
    rcases hs with hs | hs
    · have hp0 : 0 ≤ p := by rw [hp]; have : 0 ≤ s := by linarith
                             positivity
      nlinarith
    · obtain ⟨l, u⟩ := abs_le.1 hs
      have hs2 : s ^ 2 < 1 := by nlinarith
      rcases le_total 0 s with h0 | h0
      · have hp0 : 0 ≤ p := by positivity
        have : p = 0 := by nlinarith
        linarith
      · have hp0 : p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
        linarith
  refine ⟨hmem, lg_sum_mem_slitPlane (by simp) (neg_ne_zero.2 I_ne_zero) hmem, ?_⟩
  rw [hq', hsq]
  refine le_trans ?_ (half_abs_add_le_norm _ _)
  rcases hs with hs | hs
  · have hp0 : 0 ≤ p := by rw [hp]; have : 0 ≤ s := by linarith
                           positivity
    have a1 := le_abs_self (v ^ 2 + p)
    have a2 := neg_abs_le (1 - s ^ 2 - p)
    have h3 : δ * (1 + s ^ 2) / 3 ≤ s ^ 2 - 1 := by
      have hσ : (1 + δ) ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hσ) (show 0 ≤ 1 - δ / 3 by linarith), mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hδ1)]
    nlinarith
  · obtain ⟨l, u⟩ := abs_le.1 hs
    have hs2 : δ ≤ 1 - s ^ 2 := by nlinarith
    have hs3 : s ^ 2 ≤ 1 := by linarith
    have a1 := le_abs_self (v ^ 2 + p)
    have a2 := le_abs_self (1 - s ^ 2 - p)
    have a3 := abs_nonneg (1 - s ^ 2 - p)
    have a4 := abs_nonneg (v ^ 2 + p)
    rcases le_total 0 s with h0 | h0
    · have hp0 : 0 ≤ p := by positivity
      nlinarith
    · have hp0 : p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      nlinarith

/-- `c = i`, `t ≥ 0`. -/
theorem lgLine_I {s : ℝ} (hs : 0 ≤ s) : LGLineSlit I (1 / 2) (-(√2 / 2) * s) (√2 / 2 * s) := fun x hx => by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ x = √2 / 2 * s + v := ⟨x - √2 / 2 * s, by linarith, by ring⟩
  have hq := lgq_ray I s v
  have hsq := ray_square_le s v
  have h2 := Real.sqrt_pos.2 two_pos
  have hp0 : 0 ≤ √2 * v * s := by positivity
  set p := √2 * v * s with hp
  have hq' : lgq I (((√2 / 2 * s + v : ℝ) : ℂ) + ((-(√2 / 2) * s : ℝ) : ℂ) * I) = ((v ^ 2 + p : ℝ) : ℂ) + ((-(s ^ 2 + p + 1) : ℝ) : ℂ) * I := by rw [hq]; push_cast; ring
  have hmem : lgq I (((√2 / 2 * s + v : ℝ) : ℂ) + ((-(√2 / 2) * s : ℝ) : ℂ) * I) ∈ slitPlane := by
    rw [hq', mem_slitPlane_iff]
    right
    rw [(re_im_add_mul_I _ _).2]; nlinarith [sq_nonneg s]
  refine ⟨hmem, lg_sum_mem_slitPlane (by simp) I_ne_zero hmem, ?_⟩
  rw [hq', hsq]
  refine le_trans ?_ (half_abs_add_le_norm _ _)
  have a1 := le_abs_self (v ^ 2 + p)
  have a2 := neg_abs_le (-(s ^ 2 + p + 1))
  nlinarith [sq_nonneg s]

/-! ### Values at `t′ = te^{−πi/4}` -/

theorem log_neg_I_mul {y : ℝ} (hy : 0 < y) : log (-I * y) = (Real.log y : ℝ) - π / 2 * I ∧ log (I * y) = (Real.log y : ℝ) + π / 2 * I := by
  rw [mul_comm (-I), mul_comm I, log_ofReal_mul hy (neg_ne_zero.2 I_ne_zero), log_ofReal_mul hy I_ne_zero, log_neg_I, log_I]; constructor <;> ring

theorem log_pcwω_mul {y : ℝ} (hy : 0 < y) : log (pcwω * y) = (Real.log y : ℝ) - π / 4 * I := by
  rw [mul_comm, log_ofReal_mul hy pcwω_facts.1, pcwω, Complex.log_exp]
  · ring
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

/-- `e^{−πi/8}`. -/
noncomputable def pcwε : ℂ := cexp (-(π / 8 * I))

theorem pcwε_facts : pcwε ≠ 0 ∧ pcwε ^ 2 = pcwω ∧ pcwε * cexp (π / 8 * I) = 1 := by
  refine ⟨exp_ne_zero _, ?_, ?_⟩
  · rw [pcwε, pcwω, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  · rw [pcwε, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Roots of `−iy`, `y > 0`. -/
theorem roots_neg_I {y : ℝ} (hy : 0 < y) : (-I * y : ℂ) ^ (1 / 2 : ℂ) = pcwω * (√y : ℝ) ∧ (-I * y : ℂ) ^ (1 / 4 : ℂ) = pcwε * ((y ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have h0 : (-I * y : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ofReal_ne_zero.2 hy.ne')
  rw [cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h0, (log_neg_I_mul hy).1, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hy, pcwω, pcwε, ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- `c = −i`, `t > 1`. -/
theorem lgW_gt {t : ℝ} (ht : 1 < t) : lgρ (-I) (pcwω * t) = pcwε * (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧ lgξ (-I) (pcwω * t) = -(I * (pcfξ t : ℝ)) + π / 8 ∧
    lgp (-I) (pcwω * t) = lgp 1 t := by
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  have hω2 := pcwω_facts.2.1
  have hω0 := pcwω_facts.1
  have hq : lgq (-I) (pcwω * t) = -I * ((t ^ 2 - 1 : ℝ) : ℂ) := by rw [lgq, mul_pow, hω2]; push_cast; ring
  have hr : lgr (-I) (pcwω * t) = pcwω * (√(t ^ 2 - 1) : ℝ) := by rw [lgr, hq, (roots_neg_I h0).1]
  have hs : 0 < t + √(t ^ 2 - 1) := by have := Real.sqrt_nonneg (t ^ 2 - 1); linarith
  refine ⟨by rw [lgρ, hq, (roots_neg_I h0).2], ?_, ?_⟩
  · rw [lgξ, hr, ← mul_add, ← ofReal_add, log_pcwω_mul hs, pcfξ]; push_cast
    linear_combination (1 / 2 * (t : ℂ) * (√(t ^ 2 - 1) : ℝ)) * hω2 - (π / 8 : ℂ) * I_sq
  · rw [lgp, lgp, hr, (lg_real_gt ht).1, mul_div_mul_left _ _ hω0]

/-- `c = −i`, `|t| < 1`. -/
theorem lgW_lt {t : ℝ} (ht : |t| < 1) : lgρ (-I) (pcwω * t) = pcwε⁻¹ * (((1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧ lgξ (-I) (pcwω * t) = -(pcfη t : ℝ) + π / 8 ∧
    lgp (-I) (pcwω * t) = lgp 1 t := by
  have h1 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  obtain ⟨l, u⟩ := abs_lt.1 ht
  obtain ⟨hω0, hω2, hωi, -⟩ := pcwω_facts
  have hq : lgq (-I) (pcwω * t) = I * ((1 - t ^ 2 : ℝ) : ℂ) := by rw [lgq, mul_pow, hω2]; push_cast; ring
  have hq0 : (I * ((1 - t ^ 2 : ℝ) : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 h1.ne')
  have hr : lgr (-I) (pcwω * t) = pcwω⁻¹ * (√(1 - t ^ 2) : ℝ) := by
    rw [lgr, hq, cpow_def_of_ne_zero hq0, (log_neg_I_mul h1).2, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1, pcwω, ← Complex.exp_neg, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lgρ, hq, cpow_def_of_ne_zero hq0, (log_neg_I_mul h1).2, Real.rpow_def_of_pos h1, pcwε, ← Complex.exp_neg, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · have h2 := Real.arccos_nonneg t
    have h3 := Real.arccos_le_pi t
    have e : pcwω * t + lgr (-I) (pcwω * t) = cexp (((Real.arccos t - π / 4 : ℝ) : ℂ) * I) := by
      have e1 : cexp (((Real.arccos t - π / 4 : ℝ) : ℂ) * I) = pcwω * (t + (√(1 - t ^ 2) : ℝ) * I) := by
        rw [show ((Real.arccos t - π / 4 : ℝ) : ℂ) * I = -(π / 4 * I) + (Real.arccos t : ℝ) * I by push_cast; ring, Complex.exp_add, ← pcwω, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arccos l.le u.le, Real.sin_arccos]
      rw [e1, hr, hωi]; ring
    have hlog : log (pcwω * t + lgr (-I) (pcwω * t)) = ((Real.arccos t - π / 4 : ℝ) : ℂ) * I := by
      have hi : (((Real.arccos t - π / 4 : ℝ) : ℂ) * I).im = Real.arccos t - π / 4 := by simp
      rw [e, Complex.log_exp] <;> rw [hi] <;> linarith [Real.pi_pos]
    rw [lgξ, hlog, hr, pcfη, hωi]; push_cast
    linear_combination (1 / 2 * (t : ℂ) * (√(1 - t ^ 2) : ℝ) * I) * hω2 + (-(1 / 2 * (t : ℂ) * (√(1 - t ^ 2) : ℝ)) + (Real.arccos t : ℂ) / 2 - π / 8) * I_sq
  · have hsc : ((√(1 - t ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'
    rw [lgp, lgp, hr, (lg_real_lt ht).1]
    field_simp
    linear_combination (t : ℂ) * I * hω2 - (t : ℂ) * I_sq

/-- `c = i`. -/
theorem lgW_I (t : ℝ) : lgρ I (pcwω * t) = pcwε * (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧ lgξ I (pcwω * t) = -(I * (pcfξb t : ℝ)) - π / 8 ∧
    lgp I (pcwω * t) = ((t / √(t ^ 2 + 1) : ℝ) : ℂ) := by
  have h0 : 0 < t ^ 2 + 1 := by positivity
  have hω2 := pcwω_facts.2.1
  have hω0 := pcwω_facts.1
  have hq : lgq I (pcwω * t) = -I * ((t ^ 2 + 1 : ℝ) : ℂ) := by rw [lgq, mul_pow, hω2]; push_cast; ring
  have hr : lgr I (pcwω * t) = pcwω * (√(t ^ 2 + 1) : ℝ) := by rw [lgr, hq, (roots_neg_I h0).1]
  have hs : 0 < t + √(t ^ 2 + 1) := by
    have : |t| < √(t ^ 2 + 1) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    linarith [neg_abs_le t]
  refine ⟨by rw [lgρ, hq, (roots_neg_I h0).2], ?_, ?_⟩
  · rw [lgξ, hr, ← mul_add, ← ofReal_add, log_pcwω_mul hs, pcfξb]; push_cast
    linear_combination (1 / 2 * (t : ℂ) * (√(t ^ 2 + 1) : ℝ)) * hω2 + (π / 8 : ℂ) * I_sq
  · rw [lgp, hr, mul_div_mul_left _ _ hω0, ofReal_div]

/-! ### `Z(±½μ², μt√2)` -/

/-- `Z` and `Z′` in terms of `lgY`, `lgX`. -/
theorem pcfZW_eq_lg_complex {c : ℂ} {a μ : ℝ} (hμ : 0 < μ) (ha : I * (a : ℂ) = -(c * μ ^ 2 / 2)) (t : ℂ) (hρ : lgρ c (pcwω * t) ≠ 0) (G : ℂ) (hG : G ≠ 0) :
    pcfZW a (μ * t * (√2 : ℝ)) = pcfZc a * lgH c μ * G * (cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t))) / lgρ c (pcwω * t)) * (lgY c (μ ^ 2) (pcfLG c μ) (pcwω * t) / (lgH c μ * G)) ∧
    pcfZWD a (μ * t * (√2 : ℝ)) = -(μ / (√2 : ℝ) * (pcfZc a * lgH c μ * G) * (pcwω * lgρ c (pcwω * t) * cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t)))) * (lgX c (μ ^ 2) (pcfLGD c μ) (pcwω * t) / (lgH c μ * G))) := by
  have hH := lgH_ne_zero c μ
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hE : cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t))) * cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t)) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e1 : pcwω * ((μ * t * (√2 : ℝ)) : ℂ) = μ * (√2 : ℝ) * (pcwω * t) := by ring
  constructor
  · rw [pcfZW, lgY, pcfLG, ha, e1]
    generalize pcfU (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * (pcwω * t)) = W
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t))) = E' at *
    generalize cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t)) = E at *
    field_simp
    linear_combination (-(pcfZc a * W)) * hE
  · rw [pcfZWD, lgX, pcfLGD, ha, e1]
    generalize pcfUD (-(c * μ ^ 2 / 2)) (μ * (√2 : ℝ) * (pcwω * t)) = W
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t))) = E' at *
    generalize cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t)) = E at *
    push_cast
    field_simp
    linear_combination (-(pcfZc a * pcwω * W)) * hE

/-- For real `t`. -/
theorem pcfZW_eq_lg {c : ℂ} {a μ : ℝ} (hμ : 0 < μ) (ha : I * (a : ℂ) = -(c * μ ^ 2 / 2)) (t : ℝ) (hρ : lgρ c (pcwω * t) ≠ 0) (G : ℂ) (hG : G ≠ 0) :
    pcfZW a (μ * t * √2 : ℝ) = pcfZc a * lgH c μ * G * (cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t))) / lgρ c (pcwω * t)) * (lgY c (μ ^ 2) (pcfLG c μ) (pcwω * t) / (lgH c μ * G)) ∧
    pcfZWD a (μ * t * √2 : ℝ) = -(μ / (√2 : ℝ) * (pcfZc a * lgH c μ * G) * (pcwω * lgρ c (pcwω * t) * cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ c (pcwω * t)))) * (lgX c (μ ^ 2) (pcfLGD c μ) (pcwω * t) / (lgH c μ * G))) := by
  have h := pcfZW_eq_lg_complex hμ ha (t : ℂ) hρ G hG
  rwa [show (μ : ℂ) * t * (√2 : ℝ) = ((μ * t * √2 : ℝ) : ℂ) by push_cast; ring] at h

/-- The constant factor for `a = ½μ²`. -/
theorem pcfZc_pos_a {μ : ℝ} : pcfZc (1 / 2 * μ ^ 2) * lgH (-I) μ * pcfgc (-I) μ = pcfl μ * (Real.exp (π * μ ^ 2 / 8) : ℝ) * cexp (π / 8 * I) := by
  rw [pcfZc, pcfl, show π * (1 / 2 * μ ^ 2) / 4 = π * μ ^ 2 / 8 by ring, show ((π : ℂ) / 8 + 1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2)) * I = 1 / 2 * pcfφ₂ (1 / 2 * μ ^ 2) * I + π / 8 * I by ring, Complex.exp_add]; ring

theorem pcfφ₂_neg (a : ℝ) : pcfφ₂ (-a) = -pcfφ₂ a := by
  have h := dlmf_12_14_7
  have h1 := h.2 (fun a => -pcfφ₂ (-a)) (h.1.1.comp continuous_neg).neg (by simp [h.1.2.1]) (fun a => ?_)
  · have := congrFun h1 a; linarith
  · have h2 := congrArg conj (h.1.2.2 (-a))
    have e1 : conj (1 / 2 + I * ((-a : ℝ) : ℂ)) = 1 / 2 + I * a := by simp [map_ofNat]
    have e3 : ‖Gamma (1 / 2 + I * ((-a : ℝ) : ℂ))‖ = ‖Gamma (1 / 2 + I * a)‖ := by rw [← RCLike.norm_conj, ← Complex.Gamma_conj, e1]
    rw [← Complex.Gamma_conj, e1, map_mul, conj_ofReal, e3, ← Complex.exp_conj] at h2
    exact h2.trans (by congr 2; simp)

/-- The constant factor for `a = −½μ²`. -/
theorem pcfZc_neg_a {μ : ℝ} (hμ : 0 < μ) : pcfZc (-(1 / 2 * μ ^ 2)) * lgH I μ * pcfgc I μ = conj (pcfl μ) * (Real.exp (-(π * μ ^ 2 / 8)) : ℝ) * cexp (π / 8 * I) := by
  have h1 : conj (lgH (-I) μ) = lgH I μ := by
    rw [lgH, lgH, ← Complex.exp_conj]; congr 1
    simp only [map_sub, map_mul, map_div₀, map_pow, map_neg, map_add, conj_I, conj_ofReal, map_one, map_ofNat, neg_neg]
  have hz : -I * (μ : ℂ) ^ 2 / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right
    rw [show (-I * (μ : ℂ) ^ 2 / 2) = ((0 : ℝ) : ℂ) + ((-(μ ^ 2 / 2) : ℝ) : ℂ) * I by push_cast; ring, (re_im_add_mul_I _ _).2]
    have : 0 < μ ^ 2 := by positivity
    exact (by linarith : -(μ ^ 2 / 2) < 0).ne
  have hzc : conj (-I * (μ : ℂ) ^ 2 / 2) = I * μ ^ 2 / 2 := by simp [map_ofNat]
  have h2 : conj (pcfgc (-I) μ) = pcfgc I μ := by
    have h4 : conj ((-I * (μ : ℂ) ^ 2 / 2) ^ (-I * (μ : ℂ) ^ 2 / 2)) = (I * (μ : ℂ) ^ 2 / 2) ^ (I * (μ : ℂ) ^ 2 / 2) := by
      rw [← hzc, conj_cpow _ _ (mem_slitPlane_iff_arg.1 hz).1, conj_conj]
    have h3 : conj (pcfGc (-I) μ) = pcfGc I μ := by
      rw [pcfGc, pcfGc, map_div₀, map_mul, map_mul, ← Complex.Gamma_conj, ← Complex.exp_conj, map_add, map_neg, hzc, conj_ofReal, h4]; simp [map_ofNat]
    rw [pcfgc, pcfgc, map_div₀, map_add, h3, map_one, map_ofNat]
  rw [pcfl, map_mul, map_mul, map_mul, h1, h2, conj_ofReal, ← Complex.exp_conj, pcfZc, pcfφ₂_neg, show π * -(1 / 2 * μ ^ 2) / 4 = -(π * μ ^ 2 / 8) by ring,
    show ((π : ℂ) / 8 + 1 / 2 * ((-pcfφ₂ (1 / 2 * μ ^ 2) : ℝ) : ℂ)) * I = conj (1 / 2 * (pcfφ₂ (1 / 2 * μ ^ 2) : ℂ) * I) + π / 8 * I by simp [map_ofNat]; ring, Complex.exp_add]; ring

end Azurite.DLMF
