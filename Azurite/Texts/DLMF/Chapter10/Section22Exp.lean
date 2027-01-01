/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSQuad
public import Azurite.Texts.DLMF.Chapter10.Section22Laplace

@[expose] public section

/-!
# DLMF 10.22.59–10.22.61: `∫₀^∞ e^{ibt}𝒞(at)dt`

For `p > 0` the Laplace transforms are 10.22.49 with the quadratic transformation 15.8.16:
`∫₀^∞ t^{−1}e^{−pt}J_μ(at)dt = r^μ/μ`, `∫₀^∞ e^{−pt}J_μ(at)dt = r^μ/S`, where
`S = (p + ia)^{1/2}(p − ia)^{1/2}` and `r = a/(p + S)`; by holomorphy they hold for `ℜp > 0`, and
`Y₀` follows from `ν → 0`. The boundary value `p → −ib` is immediate for **10.22.61**; for
**10.22.59** and **10.22.60** one integration by parts (`expValue`) makes the integrals absolutely
convergent for `ℜp ≥ 0`, `p² ≠ −a²`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `S(p) = (p² + a²)^{1/2}` -/

/-- `S(p) = (p + ia)^{1/2}(p − ia)^{1/2}`. -/
noncomputable def expWS (a : ℝ) (p : ℂ) : ℂ := (p + I * a) ^ (1 / 2 : ℂ) * (p - I * a) ^ (1 / 2 : ℂ)

/-- `r(p) = a/(p + S(p))`. -/
noncomputable def expWR (a : ℝ) (p : ℂ) : ℂ := a / (p + expWS a p)

theorem half_cpow_sq (z : ℂ) : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
  have h := Complex.cpow_nat_inv_pow z two_ne_zero
  rw [← sq, one_div]; exact_mod_cast h

theorem expS_sq (a : ℝ) (p : ℂ) : expWS a p ^ 2 = p ^ 2 + (a : ℂ) ^ 2 := by
  rw [expWS, mul_pow, sq (_ ^ _), sq (_ ^ _), half_cpow_sq, half_cpow_sq]
  linear_combination (-(a : ℂ) ^ 2) * I_sq

theorem re_half_cpow_mul_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    0 < (x ^ (1 / 2 : ℂ) * y ^ (1 / 2 : ℂ)).re := by
  have hx0 : x ≠ 0 := by intro e; rw [e, zero_re] at hx; exact lt_irrefl _ hx
  have hy0 : y ≠ 0 := by intro e; rw [e, zero_re] at hy; exact lt_irrefl _ hy
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hy0, ← Complex.exp_add, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log x * (1 / 2) + Complex.log y * (1 / 2)).im = (x.arg + y.arg) / 2 := by
    rw [show Complex.log x * (1 / 2) + Complex.log y * (1 / 2) =
      ((1 / 2 : ℝ) : ℂ) * (Complex.log x + Complex.log y) by push_cast; ring, im_ofReal_mul,
      add_im, log_im, log_im]; ring
  rw [e]; constructor <;> linarith

theorem expS_re_pos (a : ℝ) {p : ℂ} (hp : 0 < p.re) : 0 < (expWS a p).re :=
  re_half_cpow_mul_pos (by simpa using hp) (by simpa using hp)

theorem expS_add_re_pos (a : ℝ) {p : ℂ} (hp : 0 < p.re) : 0 < (p + expWS a p).re := by
  rw [add_re]; linarith [expS_re_pos a hp]

theorem expR_mem {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : 0 < p.re) : expWR a p ∈ slitPlane := by
  have h := expS_add_re_pos a hp
  have h0 : p + expWS a p ≠ 0 := by intro e; rw [e, zero_re] at h; exact lt_irrefl _ h
  rw [expWR, div_eq_mul_inv, mem_slitPlane_iff]; left
  rw [re_ofReal_mul, inv_re]
  have := normSq_pos.2 h0
  positivity

theorem differentiableAt_expS (a : ℝ) {p : ℂ} (hp : 0 < p.re) : DifferentiableAt ℂ (expWS a) p := by
  have h1 : p + I * a ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa using hp
  have h2 : p - I * a ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa using hp
  exact ((by fun_prop : DifferentiableAt ℂ (fun p : ℂ => p + I * a) p).cpow_const h1).mul
    ((by fun_prop : DifferentiableAt ℂ (fun p : ℂ => p - I * a) p).cpow_const h2)

theorem differentiableAt_expR (a : ℝ) {p : ℂ} (hp : 0 < p.re) : DifferentiableAt ℂ (expWR a) p := by
  have h := expS_add_re_pos a hp
  have h0 : p + expWS a p ≠ 0 := by intro e; rw [e, zero_re] at h; exact lt_irrefl _ h
  exact (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_expS a hp)) h0

theorem expS_real (a : ℝ) {p : ℝ} (hp : 0 < p) : expWS a p = ((√(p ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 := expS_sq a (p : ℂ)
  have h2 := expS_re_pos a (p := (p : ℂ)) (by simpa using hp)
  have h3 : ((√(p ^ 2 + a ^ 2) : ℝ) : ℂ) ^ 2 = (p : ℂ) ^ 2 + (a : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h3.symm) with h | h
  · exact h
  · rw [h, neg_re, ofReal_re] at h2
    linarith [Real.sqrt_nonneg (p ^ 2 + a ^ 2)]

/-! ### The Laplace transforms for real `p` -/

theorem exp_real_data {a p : ℝ} (ha : 0 < a) (hp : 0 < p) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    expWR a p = r ∧ p = a * (1 - r ^ 2) / (2 * r) ∧ √(p ^ 2 + a ^ 2) = a * (1 + r ^ 2) / (2 * r) := by
  set S := √(p ^ 2 + a ^ 2) with hS
  have hS0 : a < S := by rw [hS, Real.lt_sqrt ha.le]; nlinarith
  have hS2 : S ^ 2 = p ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hpS : 0 < p + S := by linarith
  have hsum : (p + S) ^ 2 - a ^ 2 = 2 * p * (p + S) := by nlinarith
  have hsum2 : (p + S) ^ 2 + a ^ 2 = 2 * S * (p + S) := by nlinarith
  refine ⟨a / (p + S), by positivity, by rw [div_lt_one hpS]; linarith, ?_, ?_, ?_⟩
  · rw [expWR, expS_real a hp]; push_cast; rfl
  · field_simp; linarith
  · field_simp; linarith

theorem hypRegSeries_zero_right (A C z : ℂ) : hypRegSeries A 0 C z = (Gamma C)⁻¹ := by
  rw [hypRegSeries, tsum_eq_single 0 fun n hn => ?_]
  · simp [hypRegCoeff, riseProd]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hypRegCoeff, Nat.succ_eq_add_one, riseProd_succ_left 0]; simp

theorem laplace_real_pow {a p r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r < 1)
    (hp : p = a * (1 - r ^ 2) / (2 * r)) (μ : ℂ) :
    (1 / 2 * (a : ℂ)) ^ μ / (p : ℂ) ^ μ * ((1 - r ^ 2 : ℝ) : ℂ) ^ μ = (r : ℂ) ^ μ := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hpc : (p : ℂ) ^ μ ≠ 0 := by simp [cpow_eq_zero_iff, hp0.ne']
  rw [div_mul_eq_mul_div, div_eq_iff hpc,
    show (1 / 2 : ℂ) * a = ((a / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_pos_mul_cpow (by positivity), ← ofReal_pos_mul_cpow hr0, ← ofReal_mul, ← ofReal_mul]
  congr 2
  rw [hp]; field_simp

theorem laplace_real_arg {a p r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r < 1)
    (hp : p = a * (1 - r ^ 2) / (2 * r)) :
    4 * ((-(r ^ 2) : ℝ) : ℂ) / (1 + ((-(r ^ 2) : ℝ) : ℂ)) ^ 2 = -((a : ℂ) ^ 2 / (p : ℂ) ^ 2) := by
  have h1 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h : 4 * (-(r ^ 2)) / (1 + -(r ^ 2)) ^ 2 = -(a ^ 2 / p ^ 2) := by
    have h2 : 1 + -(r ^ 2) ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [hp]; field_simp; ring
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h

/-- `∫₀^∞ t^{−1}e^{−pt}J_μ(at)dt = r^μ/μ`, `p > 0`. -/
theorem laplace_inv_real {a p : ℝ} (ha : 0 < a) (hp : 0 < p) {μ : ℂ} (hμ : 0 < μ.re) :
    ∫ t in Ioi (0 : ℝ), laplaceJ 0 μ a p t = expWR a p ^ μ / μ := by
  obtain ⟨r, hr0, hr1, hr, hpr, -⟩ := exp_real_data ha hp
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hμ0 : μ ≠ 0 := by intro e; rw [e, zero_re] at hμ; exact lt_irrefl _ hμ
  have h := dlmf_10_22_49 (μ := 0) (ν := μ) (a := (p : ℂ)) (b := (a : ℂ)) (by rwa [zero_add]) hac
    (by simpa using hp) (by simpa using hp)
  have hz : ‖((-(r ^ 2) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ hr0.le hr1 two_ne_zero
  have hq := quadratic_transformation μ (μ + 1) hz
  rw [show μ - (μ + 1) + 1 = 0 by ring, hypRegSeries_zero_right,
    laplace_real_arg ha hr0 hr1 hpr,
    show 1 + ((-(r ^ 2) : ℝ) : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring, cpow_neg] at hq
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have hP : ((1 - r ^ 2 : ℝ) : ℂ) ^ μ ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 (ofReal_ne_zero.2 h1.ne')
  have hF : hyp2F1Reg (μ / 2) ((μ + 1) / 2) (μ + 1) (-((a : ℂ) ^ 2 / (p : ℂ) ^ 2)) =
      ((1 - r ^ 2 : ℝ) : ℂ) ^ μ * (Gamma (μ + 1))⁻¹ := by
    rw [hq, mul_inv_cancel_left₀ hP]
  simp only [zero_add] at h
  rw [hF, Complex.Gamma_add_one μ hμ0] at h
  simp only [laplaceJ]
  rw [h, hr, ← laplace_real_pow ha hr0 hr1 hpr μ]
  have hG := Gamma_ne_zero_of_re_pos hμ
  field_simp

/-- `∫₀^∞ e^{−pt}J_μ(at)dt = r^μ/S`, `p > 0`. -/
theorem laplace_one_real {a p : ℝ} (ha : 0 < a) (hp : 0 < p) {μ : ℂ} (hμ : -1 < μ.re) :
    ∫ t in Ioi (0 : ℝ), laplaceJ 1 μ a p t = expWR a p ^ μ / expWS a p := by
  obtain ⟨r, hr0, hr1, hr, hpr, hSr⟩ := exp_real_data ha hp
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hpc : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hμ1 : 0 < (μ + 1).re := by simp; linarith
  have h := dlmf_10_22_49 (μ := 1) (ν := μ) (a := (p : ℂ)) (b := (a : ℂ)) (by rwa [add_comm]) hac
    (by simpa using hp) (by simpa using hp)
  have hz : ‖((-(r ^ 2) : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ hr0.le hr1 two_ne_zero
  have hq := quadratic_transformation (μ + 1) (μ + 1) hz
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have h1c : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  rw [show μ + 1 - (μ + 1) + 1 = 1 by ring, hypRegSeries_cancel hμ1 _ hz,
    laplace_real_arg ha hr0 hr1 hpr,
    show 1 + ((-(r ^ 2) : ℝ) : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring, cpow_neg,
    cpow_one, cpow_neg, cpow_add _ _ h1c, cpow_one] at hq
  have hP : ((1 - r ^ 2 : ℝ) : ℂ) ^ μ ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 h1c
  have hF : hyp2F1Reg ((μ + 1) / 2) ((μ + 1 + 1) / 2) (μ + 1) (-((a : ℂ) ^ 2 / (p : ℂ) ^ 2)) =
      ((1 - r ^ 2 : ℝ) : ℂ) ^ μ * ((1 - r ^ 2 : ℝ) : ℂ) *
        ((1 - ((-(r ^ 2) : ℝ) : ℂ))⁻¹ / Gamma (μ + 1)) := by
    rw [hq, mul_inv_cancel_left₀ (mul_ne_zero hP h1c)]
  rw [add_comm 1 μ, hF, cpow_add _ _ hpc, cpow_one] at h
  simp only [laplaceJ]
  rw [h, hr, ← laplace_real_pow ha hr0 hr1 hpr μ, expS_real a hp, hSr]
  have hG := Gamma_ne_zero_of_re_pos hμ1
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have h2c : (1 : ℂ) - ((-(r ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    exact (by nlinarith [sq_nonneg r] : (0 : ℝ) < 1 - -(r ^ 2)).ne'
  have hppow : (p : ℂ) ^ μ ≠ 0 := by simp [cpow_eq_zero_iff, hpc]
  have hkey : ((1 - r ^ 2 : ℝ) : ℂ) * (1 - ((-(r ^ 2) : ℝ) : ℂ))⁻¹ / p =
      ((a * (1 + r ^ 2) / (2 * r) : ℝ) : ℂ)⁻¹ := by
    have h3 : (1 - r ^ 2) * (1 - -(r ^ 2))⁻¹ / p = (a * (1 + r ^ 2) / (2 * r))⁻¹ := by
      have : 1 - -(r ^ 2) ≠ 0 := (by nlinarith [sq_nonneg r] : (0 : ℝ) < 1 - -(r ^ 2)).ne'
      rw [hpr]; field_simp; ring
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h3
  rw [div_eq_mul_inv _ ((a * (1 + r ^ 2) / (2 * r) : ℝ) : ℂ), ← hkey]
  field_simp

/-! ### Complex `p` -/

theorem laplaceJ_eq_expR_aux {a : ℝ} (ha : 0 < a) {κ μ : ℂ} (h : 0 < (κ + μ).re) {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R {p | 0 < p.re})
    (hreal : ∀ x : ℝ, 0 < x → ∫ t in Ioi (0 : ℝ), laplaceJ κ μ a x t = R x) {p : ℂ}
    (hp : 0 < p.re) : ∫ t in Ioi (0 : ℝ), laplaceJ κ μ a p t = R p := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hU : IsOpen {p : ℂ | 0 < p.re} := isOpen_lt continuous_const continuous_re
  have hL := differentiableOn_integral_laplaceJ h hac
  rw [ofReal_im, abs_zero] at hL
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hU)
    (hR.analyticOnNhd hU) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp)
    (frequently_real_near_one hreal) hp

theorem laplace_inv {a : ℝ} (ha : 0 < a) {μ : ℂ} (hμ : 0 < μ.re) {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), laplaceJ 0 μ a p t = expWR a p ^ μ / μ :=
  laplaceJ_eq_expR_aux ha (R := fun p => expWR a p ^ μ / μ) (by rwa [zero_add])
    (fun _ hp => (((differentiableAt_expR a hp).cpow_const
      (expR_mem ha hp)).div_const _).differentiableWithinAt)
    (fun _ hx => laplace_inv_real ha hx hμ) hp

theorem laplace_one {a : ℝ} (ha : 0 < a) {μ : ℂ} (hμ : -1 < μ.re) {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), laplaceJ 1 μ a p t = expWR a p ^ μ / expWS a p :=
  laplaceJ_eq_expR_aux ha (R := fun p => expWR a p ^ μ / expWS a p) (by simp; linarith)
    (fun p hp => (((differentiableAt_expR a hp).cpow_const (expR_mem ha hp)).div
      (differentiableAt_expS a hp) (by
        have := expS_re_pos a hp
        intro e; rw [e, zero_re] at this; exact lt_irrefl _ this)).differentiableWithinAt)
    (fun _ hx => laplace_one_real ha hx hμ) hp

/-! ### Boundary values of `S` and `r` -/

theorem ofReal_mul_I_half {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℂ) * I) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) * cexp (π / 4 * I) ∧
      ((x : ℂ) * -I) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) * cexp (-(π / 4 * I)) := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have e : ((√x : ℝ) : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hx]; push_cast; rfl
    rw [ofReal_pos_mul_cpow h, ofReal_pos_mul_cpow h, I_cpow_eq, neg_I_cpow, e]
    constructor <;> congr 2 <;> ring

theorem expS_boundary_lt {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    expWS a (-I * b) = ((√(a ^ 2 - b ^ 2) : ℝ) : ℂ) := by
  have h1 := (ofReal_mul_I_half (by linarith : 0 ≤ a - b)).1
  have h2 := (ofReal_mul_I_half (by linarith : 0 ≤ a + b)).2
  rw [expWS, show -I * (b : ℂ) + I * a = ((a - b : ℝ) : ℂ) * I by push_cast; ring,
    show -I * (b : ℂ) - I * a = ((a + b : ℝ) : ℂ) * -I by push_cast; ring, h1, h2,
    show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, Real.sqrt_mul (by linarith), Complex.exp_neg]
  have := Complex.exp_ne_zero (π / 4 * I)
  push_cast; field_simp

theorem expS_boundary_gt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    expWS a (-I * b) = -I * ((√(b ^ 2 - a ^ 2) : ℝ) : ℂ) := by
  have h1 := (ofReal_mul_I_half (by linarith : 0 ≤ b - a)).2
  have h2 := (ofReal_mul_I_half (by linarith : 0 ≤ a + b)).2
  have hE : cexp (-(π / 4 * I)) * cexp (-(π / 4 * I)) = -I := by
    rw [← Complex.exp_add, show -(π / 4 * I) + -(π / 4 * I) = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [expWS, show -I * (b : ℂ) + I * a = ((b - a : ℝ) : ℂ) * -I by push_cast; ring,
    show -I * (b : ℂ) - I * a = ((a + b : ℝ) : ℂ) * -I by push_cast; ring, h1, h2,
    show b ^ 2 - a ^ 2 = (b - a) * (a + b) by ring, Real.sqrt_mul (by linarith), ← hE]
  push_cast; ring

/-- `r(−ib) = e^{i arcsin(b/a)}`, `0 ≤ b ≤ a`. -/
theorem expR_boundary_lt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ a) :
    expWR a (-I * b) = cexp (Real.arcsin (b / a) * I) := by
  have h0 : 0 ≤ b / a := by positivity
  have h1 : b / a ≤ 1 := (div_le_one ha).2 hab
  have hs : Real.sin (Real.arcsin (b / a)) = b / a := Real.sin_arcsin (by linarith) h1
  have hc : Real.cos (Real.arcsin (b / a)) = √(a ^ 2 - b ^ 2) / a := by
    rw [Real.cos_arcsin, show 1 - (b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le]
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hE : cexp (-(Real.arcsin (b / a) * I)) = (-I * b + expWS a (-I * b)) / a := by
    rw [show -((Real.arcsin (b / a) : ℂ) * I) = (-(Real.arcsin (b / a) : ℂ)) * I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin, hs, hc,
      expS_boundary_lt hb hab]
    push_cast; field_simp; ring
  rw [expWR, ← inv_div, ← hE, Complex.exp_neg, inv_inv]

/-- `r(−ib) = ia/(b + (b² − a²)^{1/2})`, `a ≤ b`. -/
theorem expR_boundary_gt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    expWR a (-I * b) = ((a / (b + √(b ^ 2 - a ^ 2)) : ℝ) : ℂ) * I := by
  have hb : 0 < b := ha.trans_le hab
  have hs := Real.sqrt_nonneg (b ^ 2 - a ^ 2)
  have h0 : ((b + √(b ^ 2 - a ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [expWR, expS_boundary_gt ha hab, show -I * (b : ℂ) + -I * ((√(b ^ 2 - a ^ 2) : ℝ) : ℂ) =
    -I * ((b + √(b ^ 2 - a ^ 2) : ℝ) : ℂ) by push_cast; ring, ofReal_div]
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (neg_ne_zero.2 I_ne_zero) h0) h0]
  linear_combination (a : ℂ) * ((b + √(b ^ 2 - a ^ 2) : ℝ) : ℂ) * I_sq

theorem continuousAt_expS (a b : ℝ) (_hb : 0 < a + b) : ContinuousAt (expWS a) (-I * b) := by
  have hhalf : 0 < (1 / 2 : ℂ).re := by norm_num
  have key : ∀ z : ℂ, z.re = 0 → ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) z := fun z hz =>
    continuousAt_cpow_const_of_re_pos (Or.inl hz.ge) hhalf
  have c1 : ContinuousAt (fun p : ℂ => p + I * a) (-I * b) := by fun_prop
  have c2 : ContinuousAt (fun p : ℂ => p - I * a) (-I * b) := by fun_prop
  exact (ContinuousAt.comp (f := fun p : ℂ => p + I * a) (key _ (by simp)) c1).mul
    (ContinuousAt.comp (f := fun p : ℂ => p - I * a) (key _ (by simp)) c2)

theorem expR_boundary_mem {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : expWR a (-I * b) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases le_total b a with h | h
  · rw [expR_boundary_lt ha hb h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    by_contra hc
    push Not at hc
    have h1 := Real.sin_sq_add_cos_sq (Real.arcsin (b / a))
    have h2 := Real.cos_arcsin_nonneg (b / a)
    rw [hc.2] at h1
    nlinarith [hc.1]
  · right
    rw [expR_boundary_gt ha h, mul_I_im, ofReal_re]
    have hs := Real.sqrt_nonneg (b ^ 2 - a ^ 2)
    have : 0 < b := ha.trans_le h
    positivity

/-! ### One integration by parts, for any cylinder function -/

/-- `e^{−pt}𝒞_μ(at)`, `𝒞_μ = AJ_μ + BY_μ`. -/
noncomputable def expX (A B : ℂ) (a : ℝ) (μ p : ℂ) (t : ℝ) : ℂ :=
  cexp (-(p * t)) * cylinderC A B μ (a * t)

/-- `t^{−1}(a(μ + 1)e^{−pt}𝒞_{μ+1}(at) + pμe^{−pt}𝒞_μ(at))`. -/
noncomputable def expRest (A B : ℂ) (a : ℝ) (μ p : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)⁻¹ * (a * (μ + 1) * expX A B a (μ + 1) p t + p * μ * expX A B a μ p t)

/-- The value of `∫₀^∞ e^{−pt}𝒞_μ(at)dt`, `ℜp ≥ 0`, `p² + a² ≠ 0`. -/
noncomputable def expValue (A B : ℂ) (a : ℝ) (μ p : ℂ) : ℂ :=
  (∫ t in Ioc (0 : ℝ) 1, expX A B a μ p t) -
    (a * expX A B a (μ + 1) p 1 - p * expX A B a μ p 1) / (p ^ 2 + (a : ℂ) ^ 2) +
      (∫ t in Ioi (1 : ℝ), expRest A B a μ p t) / (p ^ 2 + (a : ℂ) ^ 2)

theorem hasDerivAt_expX (A B : ℂ) {a : ℝ} (ha : 0 < a) (μ p : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => a * expX A B a (μ + 1) p t - p * expX A B a μ p t)
      ((p ^ 2 + (a : ℂ) ^ 2) * expX A B a μ p t - expRest A B a μ p t) t := by
  have hm := ofReal_mul_ofReal_mem_slitPlane ha ht
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 := (hasDerivAt_cylinderC_mul A B μ (a : ℂ) (z := (t : ℂ)) hm).comp_ofReal
  have h2 := (hasDerivAt_cylinderC_mul_sub A B (μ + 1) (a : ℂ) (z := (t : ℂ)) hm).comp_ofReal
  have hE : HasDerivAt (fun t : ℝ => cexp (-(p * t))) (cexp (-(p * t)) * -p) t := by
    have h3 : HasDerivAt (fun z : ℂ => p * z) p (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul p
    exact (h3.neg.cexp).comp_ofReal
  refine (((hE.mul h2).const_mul (a : ℂ)).sub ((hE.mul h1).const_mul p)).congr_deriv ?_
  rw [add_sub_cancel_right, expRest, expX, expX]
  field_simp
  ring

theorem continuousOn_expX (A B : ℂ) {a : ℝ} (ha : 0 < a) (μ p : ℂ) :
    ContinuousOn (expX A B a μ p) (Ioi 0) := fun t ht => by
  have hm := ofReal_mul_ofReal_mem_slitPlane ha ht
  exact ((by fun_prop : ContinuousAt (fun t : ℝ => cexp (-(p * t))) t).mul
    (hasDerivAt_cylinderC_mul A B μ (a : ℂ) (z := (t : ℂ))
      hm).comp_ofReal.continuousAt).continuousWithinAt

theorem continuousOn_expRest (A B : ℂ) {a : ℝ} (ha : 0 < a) (μ p : ℂ) :
    ContinuousOn (expRest A B a μ p) (Ioi 0) :=
  (show ContinuousOn (fun t : ℝ => (t : ℂ)⁻¹) (Ioi 0) from fun _ ht =>
    (continuous_ofReal.continuousAt.inv₀
      (ofReal_ne_zero.2 (ne_of_gt ht))).continuousWithinAt).mul
    ((continuousOn_const.mul (continuousOn_expX A B ha (μ + 1) p)).add
      (continuousOn_const.mul (continuousOn_expX A B ha μ p)))

theorem norm_cexp_neg_mul_ofReal_le_one {p : ℂ} (hp : 0 ≤ p.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(p * t))‖ ≤ 1 := by
  rw [norm_exp, neg_re, re_mul_ofReal]
  exact Real.exp_le_one_iff.2 (by have := mul_nonneg hp ht; linarith)

/-- What the argument needs about `𝒞_μ(at)`. -/
structure ExpAdm (A B : ℂ) (a : ℝ) (μ : ℂ) (K : ℝ) : Prop where
  head : IntegrableOn (fun t : ℝ => cylinderC A B μ (a * t)) (Ioc 0 1)
  nonneg : 0 ≤ K
  decay : ∀ t : ℝ, 1 ≤ t → ‖cylinderC A B μ (a * t)‖ ≤ K * t ^ (-(1 / 2) : ℝ)
  decay_succ : ∀ t : ℝ, 1 ≤ t → ‖cylinderC A B (μ + 1) (a * t)‖ ≤ K * t ^ (-(1 / 2) : ℝ)

theorem ExpAdm.norm_expRest_le {A B : ℂ} {a : ℝ} (ha : 0 < a) {μ : ℂ} {K : ℝ}
    (h : ExpAdm A B a μ K) {P : ℝ} {p : ℂ} (hp : 0 ≤ p.re) (hP : ‖p‖ ≤ P) {t : ℝ} (ht : 1 ≤ t) :
    ‖expRest A B a μ p t‖ ≤ (a * ‖μ + 1‖ + P * ‖μ‖) * K * t ^ (-(3 / 2) : ℝ) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hK := h.nonneg
  have e1 := norm_cexp_neg_mul_ofReal_le_one hp ht0.le
  have e2 : t ^ (-(3 / 2) : ℝ) = t⁻¹ * t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
  have hX : ∀ ν : ℂ, ‖cylinderC A B ν (a * t)‖ ≤ K * t ^ (-(1 / 2) : ℝ) →
      ‖expX A B a ν p t‖ ≤ K * t ^ (-(1 / 2) : ℝ) := fun ν hν => by
    rw [expX, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) e1).trans hν
  have hP0 : 0 ≤ P := (norm_nonneg p).trans hP
  rw [expRest, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le, e2]
  have h3 : ‖(a : ℂ) * (μ + 1) * expX A B a (μ + 1) p t + p * μ * expX A B a μ p t‖ ≤
      a * ‖μ + 1‖ * (K * t ^ (-(1 / 2) : ℝ)) + P * ‖μ‖ * (K * t ^ (-(1 / 2) : ℝ)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ha.le]
    gcongr
    · exact hX _ (h.decay_succ t ht)
    · exact hX _ (h.decay t ht)
  calc _ ≤ t⁻¹ * (a * ‖μ + 1‖ * (K * t ^ (-(1 / 2) : ℝ)) + P * ‖μ‖ * (K * t ^ (-(1 / 2) : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem integrableOn_three_halves (c : ℝ) :
    IntegrableOn (fun t : ℝ => c * t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul c

theorem ExpAdm.integrableOn_head {A B : ℂ} {a : ℝ} (ha : 0 < a) {μ : ℂ} {K : ℝ}
    (h : ExpAdm A B a μ K) {p : ℂ} (hp : 0 ≤ p.re) : IntegrableOn (expX A B a μ p) (Ioc 0 1) := by
  refine Integrable.mono' h.head.norm (((continuousOn_expX A B ha μ p).mono
    Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [expX, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_neg_mul_ofReal_le_one hp ht.1.le)

theorem ExpAdm.integrableOn_rest {A B : ℂ} {a : ℝ} (ha : 0 < a) {μ : ℂ} {K : ℝ}
    (h : ExpAdm A B a μ K) {p : ℂ} (hp : 0 ≤ p.re) : IntegrableOn (expRest A B a μ p) (Ioi 1) :=
  Integrable.mono' (integrableOn_three_halves _) (((continuousOn_expRest A B ha μ p).mono
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
      h.norm_expRest_le ha hp le_rfl (le_of_lt ht))

theorem ExpAdm.tendsto_integral {A B : ℂ} {a : ℝ} (ha : 0 < a) {μ : ℂ} {K : ℝ}
    (h : ExpAdm A B a μ K) {p : ℂ} (hp : 0 ≤ p.re) (hne : p ^ 2 + (a : ℂ) ^ 2 ≠ 0) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, expX A B a μ p t) atTop
      (𝓝 (expValue A B a μ p)) := by
  have hz : ∀ ν : ℂ, (∀ t : ℝ, 1 ≤ t → ‖cylinderC A B ν (a * t)‖ ≤ K * t ^ (-(1 / 2) : ℝ)) →
      Tendsto (expX A B a ν p) atTop (𝓝 0) := fun ν hν => by
    refine squeeze_zero_norm' (a := fun t : ℝ => K * t ^ (-(1 / 2) : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [expX, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (norm_cexp_neg_mul_ofReal_le_one hp (one_pos.trans_le ht).le)).trans (hν t ht)
    · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
  have hbd := ((hz _ h.decay_succ).const_mul (a : ℂ)).sub ((hz _ h.decay).const_mul p)
  rw [mul_zero, mul_zero, sub_zero] at hbd
  have hr := h.integrableOn_rest ha hp
  have hlim := (((hbd.sub_const (a * expX A B a (μ + 1) p 1 - p * expX A B a μ p 1)).add
    (intervalIntegral_tendsto_integral_Ioi 1 hr tendsto_id)).div_const
      (p ^ 2 + (a : ℂ) ^ 2)).const_add (∫ t in Ioc (0 : ℝ) 1, expX A B a μ p t)
  have hval : (∫ t in Ioc (0 : ℝ) 1, expX A B a μ p t) +
      (0 - (a * expX A B a (μ + 1) p 1 - p * expX A B a μ p 1) +
        ∫ t in Ioi (1 : ℝ), expRest A B a μ p t) / (p ^ 2 + (a : ℂ) ^ 2) =
      expValue A B a μ p := by rw [expValue]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hsub : uIcc 1 R ⊆ Ioi 0 := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact one_pos.trans_le ht.1
  have i0 : IntervalIntegrable (expX A B a μ p) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (h.integrableOn_head ha hp)
  have i1 : IntervalIntegrable (expX A B a μ p) volume 1 R :=
    ((continuousOn_expX A B ha μ p).mono hsub).intervalIntegrable
  have i2 : IntervalIntegrable (expRest A B a μ p) volume 1 R :=
    ((continuousOn_expRest A B ha μ p).mono hsub).intervalIntegrable
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_expX A B ha μ p (hsub ht)) ((i1.const_mul _).sub i2)
  rw [intervalIntegral.integral_sub (i1.const_mul _) i2, intervalIntegral.integral_const_mul] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1,
    intervalIntegral.integral_of_le zero_le_one]
  simp only [id]
  congr 1
  rw [div_eq_iff hne]
  linear_combination -h2

/-- Passage to the boundary `p → −ib`. -/
theorem ExpAdm.boundary {A B : ℂ} {a : ℝ} (ha : 0 < a) {μ : ℂ} {K : ℝ} (h : ExpAdm A B a μ K)
    {b : ℝ} (hb : 0 ≤ b) (hab : a ≠ b) {R : ℂ → ℂ}
    (hR : ∀ p : ℂ, 0 < p.re → ∫ t in Ioi (0 : ℝ), expX A B a μ p t = R p)
    (hRc : ContinuousAt R (-I * b)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * cylinderC A B μ (a * t)) atTop
      (𝓝 (R (-I * b))) := by
  have hIb : (-I * (b : ℂ)).re = 0 := by simp
  have hne : (-I * (b : ℂ)) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
    have e : (-I * (b : ℂ)) ^ 2 + (a : ℂ) ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, neg_sq, I_sq]; push_cast; ring
    rw [e, ofReal_ne_zero, sub_ne_zero]
    exact fun h => hab ((sq_eq_sq₀ ha.le hb).1 h)
  have h0 := h.tendsto_integral ha (p := -I * b) hIb.ge hne
  have hfun : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, expX A B a μ (-I * b) t =
      ∫ t in (0 : ℝ)..T, cexp (I * b * t) * cylinderC A B μ (a * t) := fun T => by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [expX]; congr 2; ring
  simp only [hfun] at h0
  suffices hv : expValue A B a μ (-I * b) = R (-I * b) by rwa [hv] at h0
  -- the approach `p = ε − ib`
  set P : ℝ → ℂ := fun ε => (ε : ℂ) + -I * b with hP
  have hPre : ∀ ε : ℝ, (P ε).re = ε := fun ε => by simp [hP]
  have hPl : Tendsto P (𝓝[>] 0) (𝓝 (-I * b)) := by
    have hc : Continuous P := by simp only [hP]; fun_prop
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hP] using h1
  -- equality for `ε > 0`
  have heq : ∀ ε : ℝ, 0 < ε → expValue A B a μ (P ε) = R (P ε) := fun ε hε => by
    have hp : 0 < (P ε).re := by rw [hPre]; exact hε
    have hneε : P ε ^ 2 + (a : ℂ) ^ 2 ≠ 0 :=
      slitPlane_ne_zero (laplace_sq_add_sq_mem (by rw [ofReal_im, abs_zero]; exact hp))
    have hint : IntegrableOn (expX A B a μ (P ε)) (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      refine (h.integrableOn_head ha hp.le).union ?_
      have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hε) 1).const_mul K
      refine Integrable.mono' he (((continuousOn_expX A B ha μ _).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have h2 := h.decay t ht1.le
      have h3 : t ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
      have h4 : ‖cylinderC A B μ (a * t)‖ ≤ K := h2.trans (mul_le_of_le_one_right h.nonneg h3)
      rw [expX, norm_mul, norm_exp, neg_re, re_mul_ofReal, hPre, mul_comm K, neg_mul]
      gcongr
    rw [← hR _ hp]
    exact tendsto_nhds_unique (h.tendsto_integral ha hp.le hneε)
      (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  -- continuity of `expValue`
  have hX : ∀ (ν : ℂ) (t : ℝ), Tendsto (fun ε => expX A B a ν (P ε) t) (𝓝[>] 0)
      (𝓝 (expX A B a ν (-I * b) t)) := fun ν t => by
    have hc : Continuous fun p : ℂ => cexp (-(p * t)) := by fun_prop
    exact ((hc.tendsto _).comp hPl).mul_const _
  have hPn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (P ε).re ∧ ‖P ε‖ ≤ 1 + b := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine ⟨by rw [hPre]; exact hε.1.le, (norm_add_le _ _).trans ?_⟩
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg hε.1.le,
      Real.norm_of_nonneg hb]
    linarith [hε.2]
  have t1 : Tendsto (fun ε => ∫ t in Ioc (0 : ℝ) 1, expX A B a μ (P ε) t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, expX A B a μ (-I * b) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => ((continuousOn_expX A B ha μ _).mono
        Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_ h.head.norm
      (Eventually.of_forall fun t => hX μ t)
    filter_upwards [hPn] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [expX, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_neg_mul_ofReal_le_one hε.1 ht.1.le)
  have t2 : Tendsto (fun ε => ∫ t in Ioi (1 : ℝ), expRest A B a μ (P ε) t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (1 : ℝ), expRest A B a μ (-I * b) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => ((continuousOn_expRest A B ha μ _).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      (integrableOn_three_halves ((a * ‖μ + 1‖ + (1 + b) * ‖μ‖) * K))
      (Eventually.of_forall fun t => ?_)
    · filter_upwards [hPn] with ε hε
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        h.norm_expRest_le ha hε.1 hε.2 (le_of_lt ht)
    · exact (((hX (μ + 1) t).const_mul _).add ((hPl.mul_const μ).mul (hX μ t))).const_mul _
  have t3 := ((hPl.pow 2).add_const ((a : ℂ) ^ 2))
  have hL : Tendsto (fun ε => expValue A B a μ (P ε)) (𝓝[>] 0) (𝓝 (expValue A B a μ (-I * b))) :=
    (t1.sub ((((hX (μ + 1) 1).const_mul (a : ℂ)).sub (hPl.mul (hX μ 1))).div t3 hne)).add
      (t2.div t3 hne)
  refine tendsto_nhds_unique hL ((hRc.tendsto.comp hPl).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε using (heq ε hε).symm

/-! ### Boundary data -/

theorem cexp_mul_I_cpow_le {w : ℝ} (h1 : -π < w) (h2 : w ≤ π) (μ : ℂ) :
    cexp (w * I) ^ μ = cexp (I * μ * w) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1)
    (by simpa using h2)]
  congr 1; ring

theorem arcsin_mem_Ioc (x : ℝ) : -π < Real.arcsin x ∧ Real.arcsin x ≤ π := by
  have h1 := Real.neg_pi_div_two_le_arcsin x
  have h2 := Real.arcsin_le_pi_div_two x
  have := Real.pi_pos
  constructor <;> linarith

theorem expR_cpow_lt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ a) (μ : ℂ) :
    expWR a (-I * b) ^ μ = cexp (I * μ * Real.arcsin (b / a)) := by
  obtain ⟨h1, h2⟩ := arcsin_mem_Ioc (b / a)
  rw [expR_boundary_lt ha hb hab, cexp_mul_I_cpow_le h1 h2]

theorem expR_cpow_gt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (μ : ℂ) :
    expWR a (-I * b) ^ μ = (a : ℂ) ^ μ * cexp (1 / 2 * μ * π * I) /
      ((b : ℂ) + (√(b ^ 2 - a ^ 2) : ℝ)) ^ μ := by
  have hb : 0 < b := ha.trans_le hab
  have hs := Real.sqrt_nonneg (b ^ 2 - a ^ 2)
  have hq : 0 < b + √(b ^ 2 - a ^ 2) := by positivity
  rw [expR_boundary_gt ha hab, ofReal_pos_mul_cpow (by positivity), I_cpow_eq, div_eq_mul_inv a,
    ofReal_mul, ofReal_pos_mul_cpow ha, ofReal_inv, inv_cpow _ _ (arg_ofReal_pos_ne_pi hq),
    show μ * π * I / 2 = 1 / 2 * μ * π * I by ring]
  push_cast; ring

theorem sqrt_sq_sub_ne {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) : ((√(a ^ 2 - b ^ 2) : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (by nlinarith)).ne'

theorem expS_boundary_ne {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a ≠ b) :
    expWS a (-I * b) ≠ 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [expS_boundary_gt ha h.le]
    exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sqrt_sq_sub_ne ha.le h)
  · rw [expS_boundary_lt hb h.le]; exact sqrt_sq_sub_ne hb h

theorem continuousAt_expR {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ContinuousAt (expWR a) (-I * b) := by
  have h0 : -I * (b : ℂ) + expWS a (-I * b) ≠ 0 := by
    intro h
    have h1 := slitPlane_ne_zero (expR_boundary_mem ha hb)
    rw [expWR, h, div_zero] at h1; exact h1 rfl
  exact continuousAt_const.div (continuousAt_id.add (continuousAt_expS a b (by linarith))) h0

/-! ### DLMF 10.22.59 -/

theorem expAdm_besselJ {a : ℝ} (ha : 0 < a) {μ : ℂ} (hμ : -1 < μ.re) :
    ∃ K, ExpAdm 1 0 a μ K := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖μ‖) (norm_nonneg _)
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_uniform ha (‖μ‖ + 1)
  refine ⟨K, ?_, hK0, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [← cylinderC_besselJ]
    refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hμ)).const_mul A)
      (((continuousOn_besselJ_scaled μ ha).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hA μ le_rfl t ht.1 ht.2
  · rw [← cylinderC_besselJ]; exact hK μ (by linarith) t ht
  · rw [← cylinderC_besselJ]
    exact hK _ ((norm_add_le _ _).trans (by rw [norm_one])) t ht

/-- `∫₀^T e^{ibt}J_μ(at)dt → r^μ/S` at `p = −ib`. -/
theorem tendsto_integral_exp_besselJ {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a ≠ b) {μ : ℂ}
    (hμ : -1 < μ.re) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * besselJ μ (a * t)) atTop
      (𝓝 (expWR a (-I * b) ^ μ / expWS a (-I * b))) := by
  obtain ⟨K, hK⟩ := expAdm_besselJ ha hμ
  have h := hK.boundary ha hb hab (R := fun p => expWR a p ^ μ / expWS a p) (fun p hp => by
    rw [← laplace_one ha hμ hp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [expX, laplaceJ, ← cylinderC_besselJ]
    rw [sub_self, cpow_zero, one_mul])
    (((continuousAt_expR ha hb).cpow continuousAt_const (expR_boundary_mem ha hb)).div
      (continuousAt_expS a b (by linarith)) (expS_boundary_ne ha hb hab))
  simpa only [← cylinderC_besselJ] using h

/-- **DLMF 10.22.59** (`ℜμ > −1`): `∫₀^∞ e^{ibt}J_μ(at)dt` is
`exp(iμ arcsin(b/a))/(a² − b²)^{1/2}` for `0 ≤ b < a` and
`ia^μ exp(½μπi)/((b² − a²)^{1/2}(b + (b² − a²)^{1/2})^μ)` for `0 < a < b` (the limit of `∫₀^T`). -/
theorem dlmf_10_22_59 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {μ : ℂ} (hμ : -1 < μ.re) :
    (b < a → Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * besselJ μ (a * t)) atTop
      (𝓝 (cexp (I * μ * Real.arcsin (b / a)) / (√(a ^ 2 - b ^ 2) : ℝ)))) ∧
    (a < b → Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * besselJ μ (a * t)) atTop
      (𝓝 (I * (a : ℂ) ^ μ * cexp (1 / 2 * μ * π * I) /
        ((√(b ^ 2 - a ^ 2) : ℝ) * ((b : ℂ) + (√(b ^ 2 - a ^ 2) : ℝ)) ^ μ)))) := by
  constructor
  · intro hab
    have h := tendsto_integral_exp_besselJ ha hb hab.ne' hμ
    rwa [expR_cpow_lt ha hb hab.le, expS_boundary_lt hb hab.le] at h
  · intro hab
    have h := tendsto_integral_exp_besselJ ha hb hab.ne hμ
    rw [expR_cpow_gt ha hab.le, expS_boundary_gt ha hab.le] at h
    convert h using 2
    have h1 := sqrt_sq_sub_ne ha.le hab
    have hI := I_ne_zero
    have hinv : (-I * ((√(b ^ 2 - a ^ 2) : ℝ) : ℂ))⁻¹ = I * ((√(b ^ 2 - a ^ 2) : ℝ) : ℂ)⁻¹ := by
      rw [mul_inv, inv_neg, inv_I, neg_neg]
    rw [div_eq_mul_inv _ (-I * _), hinv]
    simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### DLMF 10.22.61 -/

theorem integrableOn_inv_mul_besselJ_scaled {a : ℝ} (ha : 0 < a) {μ : ℂ} (hμ : 0 < μ.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹ * besselJ μ (a * t)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ)⁻¹ * besselJ μ (a * t)) (Ioi 0) :=
    (show ContinuousOn (fun t : ℝ => (t : ℂ)⁻¹) (Ioi 0) from fun _ ht =>
      (continuous_ofReal.continuousAt.inv₀
        (ofReal_ne_zero.2 (ne_of_gt ht))).continuousWithinAt).mul (continuousOn_besselJ_scaled μ ha)
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖μ‖) (norm_nonneg _)
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_uniform ha ‖μ‖
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ.re - 1))).const_mul A)
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le, Real.rpow_sub_one ht0.ne']
    calc _ ≤ t⁻¹ * (A * t ^ μ.re) := by gcongr; exact hA μ le_rfl t ht.1 ht.2
      _ = _ := by ring
  · refine Integrable.mono' (integrableOn_three_halves K)
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := one_pos.trans ht1
    have e2 : t ^ (-(3 / 2) : ℝ) = t⁻¹ * t ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le, e2]
    calc _ ≤ t⁻¹ * (K * t ^ (-(1 / 2) : ℝ)) := by gcongr; exact hK μ le_rfl t ht1.le
      _ = _ := by ring

theorem integral_exp_inv_besselJ {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {μ : ℂ} (hμ : 0 < μ.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * cexp (I * b * t) * besselJ μ (a * t) =
      expWR a (-I * b) ^ μ / μ := by
  have hi := integrableOn_inv_mul_besselJ_scaled ha hμ
  set P : ℝ → ℂ := fun ε => (ε : ℂ) + -I * b with hP
  have hPre : ∀ ε : ℝ, (P ε).re = ε := fun ε => by simp [hP]
  have hPl : Tendsto P (𝓝[>] 0) (𝓝 (-I * b)) := by
    have hc : Continuous P := by simp only [hP]; fun_prop
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hP] using h1
  have hL : Tendsto (fun ε => ∫ t in Ioi (0 : ℝ), cexp (-(P ε * t)) *
      ((t : ℂ)⁻¹ * besselJ μ (a * t))) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), cexp (-(-I * b * t)) * ((t : ℂ)⁻¹ * besselJ μ (a * t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => (by fun_prop : Continuous fun t : ℝ =>
        cexp (-(P ε * t))).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_ hi.norm
      (Eventually.of_forall fun t => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_cexp_neg_mul_ofReal_le_one (by rw [hPre]; exact le_of_lt hε) (le_of_lt ht))
    · have hc : Continuous fun p : ℂ => cexp (-(p * t)) := by fun_prop
      exact ((hc.tendsto _).comp hPl).mul_const _
  have hR : ContinuousAt (fun p => expWR a p ^ μ / μ) (-I * b) :=
    ((continuousAt_expR ha hb).cpow continuousAt_const (expR_boundary_mem ha hb)).div_const _
  have e : ∀ t : ℝ, (t : ℂ)⁻¹ * cexp (I * b * t) * besselJ μ (a * t) =
      cexp (-(-I * b * t)) * ((t : ℂ)⁻¹ * besselJ μ (a * t)) := fun t => by
    rw [show -(-I * (b : ℂ) * t) = I * b * t by ring]; ring
  simp only [e]
  refine tendsto_nhds_unique hL ((hR.tendsto.comp hPl).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply]
  rw [← laplace_inv ha hμ (p := P ε) (by rw [hPre]; exact hε)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [laplaceJ]
  rw [zero_sub, cpow_neg_one]; ring

/-- **DLMF 10.22.61** (`ℜμ > 0`): `∫₀^∞ t^{−1}e^{ibt}J_μ(at)dt` is `μ^{−1}exp(iμ arcsin(b/a))` for
`0 ≤ b ≤ a` and `a^μ exp(½μπi)/(μ(b + (b² − a²)^{1/2})^μ)` for `0 < a ≤ b`
(absolutely convergent). -/
theorem dlmf_10_22_61 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {μ : ℂ} (hμ : 0 < μ.re) :
    (b ≤ a → ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * cexp (I * b * t) * besselJ μ (a * t) =
      1 / μ * cexp (I * μ * Real.arcsin (b / a))) ∧
    (a ≤ b → ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * cexp (I * b * t) * besselJ μ (a * t) =
      (a : ℂ) ^ μ * cexp (1 / 2 * μ * π * I) /
        (μ * ((b : ℂ) + (√(b ^ 2 - a ^ 2) : ℝ)) ^ μ)) := by
  constructor
  · intro hab
    rw [integral_exp_inv_besselJ ha hb hμ, expR_cpow_lt ha hb hab]; ring
  · intro hab
    rw [integral_exp_inv_besselJ ha hb hμ, expR_cpow_gt ha hab]
    simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### DLMF 10.22.60 -/

theorem exists_besselY_near_zero_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℂ, ‖ν‖ ≤ 1 / 2 →
    ∀ t : ℝ, 0 < t → ‖besselY ν (t : ℂ)‖ ≤ K * (t ^ (-(1 / 2) : ℝ) + 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_besselY_near_int_bound 0 (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨K, hK0, fun ν hν t ht => ?_⟩
  have hp : 0 < t ^ (-(1 / 2) : ℝ) := by positivity
  obtain ⟨h1, h2⟩ := hK ν (by simpa using hν)
  rcases le_total t 1 with h | h
  · have := h1 t ⟨ht, h⟩
    rw [show -|((0 : ℤ) : ℝ)| - 1 / 2 = -(1 / 2 : ℝ) by simp] at this
    nlinarith
  · have := h2 t h
    nlinarith [mul_nonneg hK0 hp.le]

theorem continuousOn_besselY_scaled (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => besselY ν (a * t)) (Ioi 0) := fun t ht => by
  have h := (hasDerivAt_cylinderC_mul 0 1 ν (a : ℂ) (z := (t : ℂ))
    (ofReal_mul_ofReal_mem_slitPlane ha ht)).comp_ofReal.continuousAt
  simp only [← cylinderC_besselY] at h
  exact h.continuousWithinAt

theorem exists_norm_besselY_scaled_le (ν : ℂ) {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t : ℝ, 1 ≤ t → ‖besselY ν (a * t)‖ ≤ K * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_rpow ν
  set T := max 1 (1 / a)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T)).exists_bound_of_continuousOn
    ((continuousOn_besselY_scaled ν ha).mono fun t ht => one_pos.trans_le ht.1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨le_rfl, le_max_left _ _⟩)
  refine ⟨K * a ^ (-(1 / 2) : ℝ) + M * T ^ (1 / 2 : ℝ), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hp : 0 < t ^ (-(1 / 2) : ℝ) := by positivity
  rcases le_total t T with h | h
  · have h1 : 1 ≤ T ^ (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    calc _ ≤ M := hM t ⟨ht, h⟩
      _ ≤ M * (T ^ (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ)) := le_mul_of_one_le_right hM0 h1
      _ ≤ _ := by
          have : 0 ≤ K * a ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) := by positivity
          linarith
  · have h1 : 1 ≤ a * t := by
      have h2 := (le_max_right 1 (1 / a)).trans h
      rw [div_le_iff₀ ha] at h2; linarith
    have h3 := hK (a * t) h1
    rw [ofReal_mul, Real.mul_rpow ha.le ht0.le] at h3
    have : 0 ≤ M * T ^ (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) := by positivity
    calc _ ≤ _ := h3
      _ ≤ _ := by linarith

theorem expAdm_besselY_zero {a : ℝ} (ha : 0 < a) : ∃ K, ExpAdm 0 1 a 0 K := by
  obtain ⟨K1, h10, h1⟩ := exists_norm_besselY_scaled_le 0 ha
  obtain ⟨K2, h20, h2⟩ := exists_norm_besselY_scaled_le (0 + 1) ha
  obtain ⟨K, hK0, hK⟩ := exists_besselY_near_zero_bound
  refine ⟨max K1 K2, ?_, le_max_of_le_left h10, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [← cylinderC_besselY]
    have i1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have i2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
    refine Integrable.mono' (((i1.const_mul (a ^ (-(1 / 2) : ℝ))).add i2).const_mul K)
      (((continuousOn_besselY_scaled 0 ha).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h3 := hK 0 (by simp) (a * t) (mul_pos ha ht.1)
    rwa [ofReal_mul, Real.mul_rpow ha.le ht.1.le] at h3
  · rw [← cylinderC_besselY]
    have : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    exact (h1 t ht).trans (by gcongr; exact le_max_left _ _)
  · rw [← cylinderC_besselY]
    have : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    exact (h2 t ht).trans (by gcongr; exact le_max_right _ _)

/-- `∫₀^∞ e^{−pt}Y₀(at)dt = (2/π)ln r/S`, `ℜp > 0`. -/
theorem laplace_besselY_zero {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * besselY 0 (a * t) =
      2 / π * Complex.log (expWR a p) / expWS a p := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hr0 : expWR a p ≠ 0 := slitPlane_ne_zero (expR_mem ha hp)
  have hS0 : expWS a p ≠ 0 := by
    have := expS_re_pos a hp
    intro e; rw [e, zero_re] at this; exact lt_irrefl _ this
  obtain ⟨K, hK0, hK⟩ := exists_besselY_near_zero_bound
  -- non-integer orders
  have hval : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) *
      besselY (s : ℂ) (a * t) = (expWS a p)⁻¹ *
        (((s : ℂ)⁻¹ * (Complex.cos (s * π) * expWR a p ^ (s : ℂ) - expWR a p ^ (-(s : ℂ)))) /
          ((s : ℂ)⁻¹ * Complex.sin (s * π))) := fun s hs => by
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.1.ne'
    have hν : ∀ n : ℤ, (s : ℂ) ≠ n := fun n e => by
      have h1 : s = n := by exact_mod_cast e
      have h2 : (0 : ℝ) < n := h1 ▸ hs.1
      have h3 : (n : ℝ) < 1 := by rw [← h1]; linarith [hs.2]
      have h4 : 0 < n := by exact_mod_cast h2
      have h5 : n < 1 := by exact_mod_cast h3
      omega
    have hsin := (sin_mul_pi_ne_zero_iff (s : ℂ)).2 hν
    have c1 : -1 < (s : ℂ).re := by rw [ofReal_re]; linarith [hs.1]
    have c2 : -1 < (-(s : ℂ)).re := by rw [neg_re, ofReal_re]; linarith [hs.2]
    have him : |((a : ℂ)).im| < p.re := by rw [ofReal_im, abs_zero]; exact hp
    have i1 := integrableOn_laplaceJ (μ := 1) (ν := (s : ℂ)) (by simp; linarith [hs.1]) hac him
    have i2 := integrableOn_laplaceJ (μ := 1) (ν := -(s : ℂ)) (by simp; linarith [hs.2]) hac him
    have e : ∀ t : ℝ, cexp (-(p * t)) * besselY (s : ℂ) (a * t) =
        Complex.cos (s * π) / Complex.sin (s * π) * laplaceJ 1 s a p t +
          (-1 / Complex.sin (s * π)) * laplaceJ 1 (-(s : ℂ)) a p t := fun t => by
      rw [besselY_eq_of_not_int hν, laplaceJ, laplaceJ, sub_self, cpow_zero]; ring
    simp only [e]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      laplace_one ha c1 hp, laplace_one ha c2 hp]
    field_simp
    ring
  have hL : Tendsto (fun s : ℝ => ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * besselY (s : ℂ) (a * t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * besselY 0 (a * t))) := by
    have hg := (integrableOn_laplace_dom (s := 1 / 2) (m := 1) (by norm_num) one_pos
      hp).const_mul (K * (a ^ (-(1 / 2) : ℝ) + 1))
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => ((by fun_prop : Continuous fun t : ℝ =>
        cexp (-(p * t))).continuousOn.mul (continuousOn_besselY_scaled _ ha)).aestronglyMeasurable
          measurableSet_Ioi) ?_ hg ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have h1 := hK (s : ℂ) (by rw [norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2.le) (a * t)
        (mul_pos ha ht)
      rw [ofReal_mul, Real.mul_rpow ha.le ht0.le] at h1
      have p1 : 0 < a ^ (-(1 / 2) : ℝ) := by positivity
      have p2 : 0 < t ^ (-(1 / 2) : ℝ) := by positivity
      rw [norm_mul, norm_exp, neg_re, re_mul_ofReal, ← neg_mul,
        show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, sub_self, Real.rpow_zero]
      calc _ ≤ Real.exp (-p.re * t) * (K * (a ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) + 1)) := by
            gcongr
        _ ≤ Real.exp (-p.re * t) * (K * ((a ^ (-(1 / 2) : ℝ) + 1) *
              (t ^ (-(1 / 2) : ℝ) + 1))) := by
            gcongr; nlinarith
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hc : Continuous fun ν : ℂ => besselY ν (a * t) := (dlmf_10_2_3_entire_nu
        (mul_ne_zero hac (ofReal_ne_zero.2 (ne_of_gt ht)))).continuous
      have h1 := ((hc.tendsto 0).comp ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))))
      exact h1.const_mul _
  -- l'Hôpital
  have hN : HasDerivAt (fun s : ℂ => Complex.cos (s * π) * expWR a p ^ s - expWR a p ^ (-s))
      (2 * Complex.log (expWR a p)) 0 := by
    have d1 : HasDerivAt (fun s : ℂ => Complex.cos (s * π)) 0 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const (π : ℂ)).ccos
      simpa using this
    have d2 : HasDerivAt (fun s : ℂ => expWR a p ^ s) (Complex.log (expWR a p)) 0 := by
      have := (hasDerivAt_id (0 : ℂ)).const_cpow (c := expWR a p) (Or.inl hr0)
      simpa using this
    have d3 : HasDerivAt (fun s : ℂ => expWR a p ^ (-s)) (-Complex.log (expWR a p)) 0 := by
      have := (hasDerivAt_neg (0 : ℂ)).const_cpow (c := expWR a p) (Or.inl hr0)
      simpa using this
    refine ((d1.mul d2).sub d3).congr_deriv ?_
    simp; ring
  have hD : HasDerivAt (fun s : ℂ => Complex.sin (s * π)) (π : ℂ) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const (π : ℂ)).csin
    simpa using this
  have hN1 := hN.comp_ofReal (z := (0 : ℝ)) |>.tendsto_slope_zero_right
  have hD1 := hD.comp_ofReal (z := (0 : ℝ)) |>.tendsto_slope_zero_right
  have hRl := (hN1.div hD1 hπ).const_mul (expWS a p)⁻¹
  rw [show (expWS a p)⁻¹ * (2 * Complex.log (expWR a p) / π) =
    2 / π * Complex.log (expWR a p) / expWS a p by ring] at hRl
  refine tendsto_nhds_unique hL (hRl.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  rw [hval s hs]
  simp [real_smul]

/-- **DLMF 10.22.60**: `∫₀^∞ e^{ibt}Y₀(at)dt` is `(2i/π)(a² − b²)^{−1/2} arcsin(b/a)` for `0 ≤ b < a`
and `(b² − a²)^{−1/2}(−1 + (2i/π)ln(a/(b + (b² − a²)^{1/2})))` for `0 < a < b`
(the limit of `∫₀^T`). -/
theorem dlmf_10_22_60 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (b < a → Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * besselY 0 (a * t)) atTop
      (𝓝 (2 * I / π * ((√(a ^ 2 - b ^ 2) : ℝ) : ℂ)⁻¹ * Real.arcsin (b / a)))) ∧
    (a < b → Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * besselY 0 (a * t)) atTop
      (𝓝 (((√(b ^ 2 - a ^ 2) : ℝ) : ℂ)⁻¹ *
        (-1 + 2 * I / π * (Real.log (a / (b + √(b ^ 2 - a ^ 2))) : ℝ))))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : a ≠ b → Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, cexp (I * b * t) * besselY 0 (a * t))
      atTop (𝓝 (2 / π * Complex.log (expWR a (-I * b)) / expWS a (-I * b))) := fun hab => by
    obtain ⟨K, hK⟩ := expAdm_besselY_zero ha
    have h := hK.boundary ha hb hab (R := fun p => 2 / π * Complex.log (expWR a p) / expWS a p)
      (fun p hp => by
        rw [← laplace_besselY_zero ha hp]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp only [expX, ← cylinderC_besselY])
      ((continuousAt_const.mul ((continuousAt_expR ha hb).clog (expR_boundary_mem ha hb))).div
        (continuousAt_expS a b (by linarith)) (expS_boundary_ne ha hb hab))
    simpa only [← cylinderC_besselY] using h
  constructor
  · intro hab
    have h := key hab.ne'
    obtain ⟨h1, h2⟩ := arcsin_mem_Ioc (b / a)
    rw [expR_boundary_lt ha hb hab.le, expS_boundary_lt hb hab.le,
      Complex.log_exp (by simpa using h1) (by simpa using h2)] at h
    convert h using 2
    ring
  · intro hab
    have h := key hab.ne
    have hs := Real.sqrt_nonneg (b ^ 2 - a ^ 2)
    have hq : 0 < a / (b + √(b ^ 2 - a ^ 2)) := by
      have : 0 < b := ha.trans hab
      positivity
    rw [expR_boundary_gt ha hab.le, expS_boundary_gt ha hab.le, Complex.log_ofReal_mul hq I_ne_zero,
      log_I] at h
    convert h using 2
    have h1 := sqrt_sq_sub_ne ha.le hab
    have hinv : (-I * ((√(b ^ 2 - a ^ 2) : ℝ) : ℂ))⁻¹ = I * ((√(b ^ 2 - a ^ 2) : ℝ) : ℂ)⁻¹ := by
      rw [mul_inv, inv_neg, inv_I, neg_neg]
    rw [div_eq_mul_inv _ (-I * _), hinv]
    field_simp
    linear_combination (-(π : ℂ)) * I_sq

end Azurite.DLMF
