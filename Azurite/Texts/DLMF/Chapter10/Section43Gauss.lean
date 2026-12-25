/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22GaussY
public import Azurite.Texts.DLMF.Chapter10.Section22Weber
public import Azurite.Texts.DLMF.Chapter10.Section25

@[expose] public section

/-!
# DLMF §10.43(iv): Integrals over `(0, ∞)` — Mellin and Gaussian integrals

* **10.43.18**, **10.43.19**: the Mellin transform of `K_ν`.
* **10.43.23**, **10.43.24**: 10.22.51 and 10.22.52 with `b` replaced by `ib`; **10.43.25** by the
  connection formula 10.27.4 (and continuity at `ν = 0`).
* **10.43.28** for complex `a`, `b` (`integral_gauss_JJ_complex` is 10.22.67 for complex `a`, `b`), and
  **10.43.29** as the limit `ν → 0` of `(I_{−ν}² − I_ν²)/sin νπ`.

DLMF assumes only `ℜp² > 0`. The powers of `p` need the branch `ℜp > 0`, and complex `a`, `b` need
`ℜ(a/p) > 0`, `ℜ(b/p) > 0`, which hold for `a, b > 0`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### DLMF 10.43.18 and 10.43.19 -/

/-- **DLMF 10.43.19** (`|ℜν| < ℜμ`): `∫₀^∞ t^{μ−1}K_ν(t)dt = 2^{μ−2}Γ(½μ − ½ν)Γ(½μ + ½ν)`. -/
theorem dlmf_10_43_19 {μ ν : ℂ} (h : |ν.re| < μ.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * besselK ν t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * besselK ν t =
      2 ^ (μ - 2) * Gamma (1 / 2 * μ - 1 / 2 * ν) * Gamma (1 / 2 * μ + 1 / 2 * ν) := by
  have h1 := integral_besselK_mellin h one_pos
  have e : ∀ t : ℝ, besselK ν ((1 : ℝ) * t) * (t : ℂ) ^ (μ - 1) = (t : ℂ) ^ (μ - 1) * besselK ν t :=
    fun t => by rw [ofReal_one, one_mul, mul_comm]
  simp only [e] at h1
  refine ⟨h1.1, ?_⟩
  rw [h1.2, show (((1 : ℝ) / 2 : ℝ) : ℂ) = 2⁻¹ by push_cast; ring, inv_cpow _ _ (by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
      exact Real.pi_pos.ne), cpow_neg, inv_inv,
    show μ - 2 = μ - ((2 : ℕ) : ℂ) by push_cast; rfl, cpow_sub _ _ two_ne_zero, cpow_natCast,
    show (μ + ν) / 2 = 1 / 2 * μ + 1 / 2 * ν by ring, show (μ - ν) / 2 = 1 / 2 * μ - 1 / 2 * ν by ring]
  ring

/-- **DLMF 10.43.18** (`|ℜν| < 1`): `∫₀^∞ K_ν(t)dt = ½π sec(½πν)`. -/
theorem dlmf_10_43_18 {ν : ℂ} (h : |ν.re| < 1) :
    IntegrableOn (fun t : ℝ => besselK ν t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), besselK ν t = 1 / 2 * π * (1 / Complex.cos (1 / 2 * π * ν)) := by
  have h1 := dlmf_10_43_19 (μ := 1) (ν := ν) (by simpa using h)
  simp only [sub_self, cpow_zero, one_mul] at h1
  refine ⟨h1.1, ?_⟩
  have hr := Complex.Gamma_mul_Gamma_one_sub (1 / 2 * 1 + 1 / 2 * ν)
  rw [show 1 - (1 / 2 * 1 + 1 / 2 * ν) = 1 / 2 * 1 - 1 / 2 * ν by ring,
    show (π : ℂ) * (1 / 2 * 1 + 1 / 2 * ν) = 1 / 2 * π * ν + π / 2 by ring, Complex.sin_add_pi_div_two] at hr
  rw [h1.2, mul_assoc, mul_comm (Gamma (1 / 2 * 1 - 1 / 2 * ν)), hr,
    show (1 : ℂ) - 2 = -1 by norm_num, cpow_neg_one]
  ring

/-! ### `I_ν(bt)` and `K_ν(bt)` on the positive axis -/

/-- `I_ν(bt)` is a constant times `J_ν(ibt)`. -/
theorem besselI_mul_ofReal (ν : ℂ) {b : ℂ} (hb : b ≠ 0) {t : ℝ} (ht : 0 < t) :
    besselI ν (b * t) = (1 / 2 * b) ^ ν / (1 / 2 * (I * b)) ^ ν * besselJ ν (I * b * t) := by
  have h0 : (1 / 2 * (I * b)) ^ ν ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero hb)))
  rw [besselI_eq_mul_besselE, besselJ_eq_mul_besselE,
    show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring,
    show 1 / 2 * (I * b * (t : ℂ)) = (t : ℂ) * (1 / 2 * (I * b)) by ring, ofReal_pos_mul_cpow ht,
    ofReal_pos_mul_cpow ht, mul_assoc I b]
  field_simp

/-- `‖J_ν(at)‖ ≤ At^{ℜν}e^{εt²}`. -/
theorem exists_norm_besselJ_le_rpow_exp_sq (ν a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → ‖besselJ ν (a * t)‖ ≤ A * (t ^ ν.re * Real.exp (ε * t ^ 2)) := by
  set ε' := min (1 / 4) (ε / (‖a‖ ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselE_le_exp_sq ‖ν‖ hε'0 (min_le_left _ _)
  refine ⟨‖(1 / 2 * a) ^ ν‖ * C, by positivity, fun t ht => ?_⟩
  rw [besselJ_eq_mul_besselE, show 1 / 2 * (a * (t : ℂ)) = (t : ℂ) * (1 / 2 * a) by ring,
    ofReal_pos_mul_cpow ht, norm_mul, norm_mul, norm_cpow_ofReal_pos ht]
  have h3 : ‖besselE ν (a * t)‖ ≤ C * Real.exp (ε * t ^ 2) := by
    refine (hC ν le_rfl _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have h5 : ε' * (‖a‖ * t) ^ 2 ≤ ε * t ^ 2 := by
      calc ε' * (‖a‖ * t) ^ 2 ≤ ε / (‖a‖ ^ 2 + 1) * (‖a‖ * t) ^ 2 := by gcongr; exact min_le_right _ _
        _ = ε * t ^ 2 * (‖a‖ ^ 2 / (‖a‖ ^ 2 + 1)) := by ring
        _ ≤ ε * t ^ 2 * 1 := by
            gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) hC0
  calc _ ≤ t ^ ν.re * ‖(1 / 2 * a) ^ ν‖ * (C * Real.exp (ε * t ^ 2)) := by gcongr
    _ = _ := by ring

theorem continuousOn_besselI_mul_ofReal (ν : ℂ) {b : ℂ} (hb : b ≠ 0) :
    ContinuousOn (fun t : ℝ => besselI ν (b * t)) (Ioi 0) :=
  (continuousOn_const.mul (continuousOn_besselJ_mul_ofReal ν (mul_ne_zero I_ne_zero hb))).congr
    fun _ ht => besselI_mul_ofReal ν hb ht

/-- `‖I_l(bt)‖ ≤ C(t^{1/2} + t^{−1/2})e^{εt²}` uniformly for `‖l‖ ≤ ½`. -/
theorem exists_norm_besselI_small_le {b : ℂ} (hb : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, ‖l‖ ≤ 1 / 2 → ∀ t : ℝ, 0 < t →
      ‖besselI l (b * t)‖ ≤ C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * Real.exp (ε * t ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_le_exp_sq (mul_ne_zero I_ne_zero hb) (1 / 2) (1 / 2) hε
  have hbh : 1 / 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hbh' : 1 / 2 * (I * b) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero hb)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun l => (1 / 2 * b) ^ l / (1 / 2 * (I * b)) ^ l)
    (((continuous_id.const_cpow (Or.inl hbh)).div (continuous_id.const_cpow (Or.inl hbh'))
      fun l => cpow_ne_zero_iff.2 (Or.inl hbh')).continuousOn)
  refine ⟨max A 0 * C, by positivity, fun l hl t ht => ?_⟩
  rw [besselI_mul_ofReal l hb ht, norm_mul, mul_assoc (max A 0)]
  have h1 := (hA l (mem_closedBall_zero_iff.2 hl)).trans (le_max_left A 0)
  gcongr
  exact hC l hl ((abs_re_le_norm l).trans hl) t ht

/-- `‖K_l(bt)‖ ≤ C(t^{1/2} + t^{−1/2})e^{εt²}` uniformly for `‖l‖ ≤ ½`. -/
theorem exists_norm_besselK_small_le {b : ℂ} (hb : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℂ, ‖l‖ ≤ 1 / 2 → ∀ t : ℝ, 0 < t →
      ‖besselK l (b * t)‖ ≤ C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * Real.exp (ε * t ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselI_small_le hb hε
  have hni : ∀ μ : ℂ, ‖μ‖ = 1 / 2 → ∀ n : ℤ, μ ≠ n := fun μ hμ n e => by
    rw [e, Complex.norm_intCast] at hμ
    have h2 : ((2 * |n| : ℤ) : ℝ) = 1 := by push_cast; rw [hμ]; norm_num
    have h3 : 2 * |n| = 1 := by exact_mod_cast h2
    omega
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun l : ℂ => π / 2 / Complex.sin (l * π)) (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun l hl => (sin_mul_pi_ne_zero_iff l).2 (hni l (by simpa using hl)))
  refine ⟨max A 0 * (2 * C), by positivity, fun l hl t ht => ?_⟩
  have hz : b * (t : ℂ) ≠ 0 := mul_ne_zero hb (ofReal_ne_zero.2 ht.ne')
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) (1 / 2))
    Metric.isBounded_ball (besselK_entire_nu hz).diffContOnCl (fun μ hμ => ?_)
      (by rw [closure_ball _ (by norm_num)]; simpa using hl)
  rw [frontier_ball _ (by norm_num), mem_sphere_iff_norm, sub_zero] at hμ
  have h1 := (hA μ (by simpa using hμ)).trans (le_max_left A 0)
  have h2 := hC μ hμ.le t ht
  have h3 := hC (-μ) (by rw [norm_neg]; exact hμ.le) t ht
  rw [dlmf_10_27_4 (hni μ hμ), mul_div_right_comm, norm_mul]
  set X := (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * Real.exp (ε * t ^ 2)
  calc _ ≤ max A 0 * (C * X + C * X) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h3 h2)
    _ = _ := by ring

/-! ### DLMF 10.43.23 -/

/-- **DLMF 10.43.23** (`ℜν > −1`, `ℜp² > 0`):
`∫₀^∞ t^{ν+1}I_ν(bt)e^{−p²t²}dt = b^ν/(2p²)^{ν+1}·e^{b²/(4p²)}`. -/
theorem dlmf_10_43_23 {ν p : ℂ} (hν : -1 < ν.re) (hp : 0 < (p ^ 2).re) (b : ℂ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ν + 1) * besselI ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      b ^ ν / (2 * p ^ 2) ^ (ν + 1) * cexp (b ^ 2 / (4 * p ^ 2)) := by
  by_cases hb : b = 0
  · subst hb
    have h := dlmf_10_22_51 hν hp 0
    have e : besselI ν 0 = besselJ ν 0 := by
      rw [besselI_eq_mul_besselE, besselJ_eq_mul_besselE, mul_zero I]
    simp only [zero_mul] at h ⊢
    rw [e]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero] at h ⊢
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hIb := mul_ne_zero I_ne_zero hb
  have h := dlmf_10_22_51 hν hp (I * b)
  set κ := (1 / 2 * b) ^ ν / (1 / 2 * (I * b)) ^ ν with hκ
  have e : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (ν + 1) * besselI ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      κ * (besselJ ν (I * b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (ν + 1)) := fun t ht => by
    rw [besselI_mul_ofReal ν hb ht]; ring
  have hh : ∀ x : ℂ, (1 / 2 * x) ^ ν = ((1 / 2 : ℝ) : ℂ) ^ ν * x ^ ν := fun x => by
    rw [show 1 / 2 * x = ((1 / 2 : ℝ) : ℂ) * x by push_cast; ring, ofReal_pos_mul_cpow (by norm_num)]
  have h2 : ((1 / 2 : ℝ) : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 (by norm_num)))
  have h3 : (I * b) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hIb)
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h, hκ, hh, hh,
    show -((I * b) ^ 2 / (4 * p ^ 2)) = b ^ 2 / (4 * p ^ 2) by rw [mul_pow, I_sq]; ring]
  field_simp

/-! ### DLMF 10.43.24 -/

/-- `e^xI_κ(x) = (½x)^κ ∑_n (2x)ⁿ(κ + ½)_n/(n! Γ(κ + 1)(2κ + 1)_n)`, `ℜκ > −½`. -/
theorem hasSum_exp_mul_besselI {κ : ℂ} (hκ : -1 < (2 * κ).re) {x : ℂ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ => (1 / 2 * x) ^ κ * ((2 * x) ^ n * riseProd (κ + 1 / 2) n /
      (n ! * Gamma (κ + 1) * riseProd (2 * κ + 1) n))) (cexp x * besselI κ x) := by
  have h0 : (1 / 2 * -x) ^ κ ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) (neg_ne_zero.2 hx)))
  have hE : besselE κ (I * -x) = besselE κ (I * x) := by
    simp only [besselE]; congr 1; funext k; congr 2; ring
  have h := (hasSum_exp_neg_mul_besselI hκ (-x)).mul_left ((1 / 2 * x) ^ κ / (1 / 2 * -x) ^ κ)
  rw [neg_neg, besselI_eq_mul_besselE κ (-x), hE] at h
  rw [besselI_eq_mul_besselE κ x]
  refine hasSum_of_eq h (fun n => ?_) ?_
  · rw [show -(2 * -x) = 2 * x by ring, ← mul_assoc, div_mul_cancel₀ _ h0]
  · generalize (1 / 2 * -x) ^ κ = X at h0 ⊢
    generalize (1 / 2 * x) ^ κ = Y
    field_simp

/-- **DLMF 10.43.24** (`ℜν > −1`, `ℜp² > 0`, branch `ℜp > 0`, `ℜ(b/p) > 0`):
`∫₀^∞ I_ν(bt)e^{−p²t²}dt = (√π/(2p))e^{b²/(8p²)}I_{ν/2}(b²/(8p²))`. -/
theorem dlmf_10_43_24 {ν b p : ℂ} (hν : -1 < ν.re) (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselI ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      (√π : ℝ) / (2 * p) * cexp (b ^ 2 / (8 * p ^ 2)) * besselI (ν / 2) (b ^ 2 / (8 * p ^ 2)) := by
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hb : b ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hbp; exact lt_irrefl _ hbp
  have hx : b ^ 2 / (8 * p ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hb) (mul_ne_zero (by norm_num) (pow_ne_zero _ hp0))
  have hs := (hasSum_integral_gauss (ν := ν) (s := 1) (by simp; linarith) hp2 (I * b)).mul_left
    ((1 / 2 * b) ^ ν / (1 / 2 * (I * b)) ^ ν)
  simp only [sub_self, cpow_zero, mul_one] at hs
  have hI := (hasSum_exp_mul_besselI (κ := ν / 2) (by
    rw [show 2 * (ν / 2) = ν by ring]; exact hν) hx).mul_left ((√π : ℝ) / (2 * p) : ℂ)
  have hIb : (1 / 2 * (I * b)) ^ ν ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero hb)))
  have e : ∀ t ∈ Ioi (0 : ℝ), besselI ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      (1 / 2 * b) ^ ν / (1 / 2 * (I * b)) ^ ν *
        (besselJ ν (I * b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2))) := fun t ht => by
    rw [besselI_mul_ofReal ν hb ht, mul_assoc]
  rw [mul_assoc, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  refine hs.unique (hI.congr_fun fun k => ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hIb]
  have hpc : ∀ c : ℂ, p ^ c ≠ 0 := fun c => by simp [cpow_eq_zero_iff, hp0]
  have hbp2 : 0 < (1 / 4 * (b / p)).re := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; positivity
  have h2n : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  -- the powers
  have c1 : (1 / 2 * (b ^ 2 / (8 * p ^ 2))) ^ (ν / 2) = (1 / 2 * b / p) ^ ν * ((2 : ℂ) ^ ν)⁻¹ := by
    rw [show 1 / 2 * (b ^ 2 / (8 * p ^ 2)) = (1 / 4 * (b / p)) ^ 2 by field_simp; ring,
      sq_cpow hbp2, show 2 * (ν / 2) = ν by ring,
      show 1 / 4 * (b / p) = ((1 / 2 : ℝ) : ℂ) * (1 / 2 * b / p) by push_cast; ring,
      ofReal_pos_mul_cpow (by norm_num)]
    push_cast
    rw [one_div, inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)]
    ring
  have hG1 : 0 < ((1 + ν) / 2).re := by
    rw [show (1 + ν) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + ν) by push_cast; ring, re_ofReal_mul]
    simp; linarith
  have hG2 : 0 < (ν + 1).re := by simp; linarith
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 + ν) / 2)
  rw [show (1 + ν) / 2 + 1 / 2 = ν / 2 + 1 by ring, show 2 * ((1 + ν) / 2) = ν + 1 by ring,
    show 1 - (ν + 1) = -ν by ring, cpow_neg] at hdup
  have g1 := Gamma_ne_zero_of_re_pos hG1
  have g2 := Gamma_ne_zero_of_re_pos hG2
  have g3 : Gamma (ν / 2 + 1) ≠ 0 := by
    intro e; rw [e, mul_zero] at hdup
    have hπ : ((√π : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
    exact mul_ne_zero (mul_ne_zero g2 (inv_ne_zero h2n)) hπ hdup.symm
  have r1 := riseProd_ne_zero hG2 k
  rw [c1, half_cpow_split hp hbp, sq_cpow hp,
    show 2 * -((1 + ν) / 2 + (k : ℂ)) = -(ν + 1) - ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_sub _ _ hp0, cpow_neg, cpow_natCast, cpow_add _ _ hp0, cpow_one, besselC,
    show ν + (k : ℂ) + 1 = ν + 1 + k by ring, Gamma_add_nat_eq_riseProd hG1,
    Gamma_add_nat_eq_riseProd hG2, show ν / 2 + 1 / 2 = (1 + ν) / 2 by ring,
    show 2 * (ν / 2) + 1 = ν + 1 by ring,
    show 2 * (b ^ 2 / (8 * p ^ 2)) = (1 / 4 * b ^ 2) * (p ^ 2)⁻¹ by field_simp; ring,
    show 1 / 4 * (I * b) ^ 2 = (-1) * (1 / 4 * b ^ 2) by rw [mul_pow, I_sq]; ring,
    mul_pow (1 / 4 * b ^ 2), mul_pow (-1 : ℂ), pow_mul, inv_pow]
  have hsg : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h41 : (p ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 := hpc ν
  generalize (1 / 4 * b ^ 2) ^ k = X at *
  have hd' : Gamma ((1 + ν) / 2) * Gamma (ν / 2 + 1) * (2 : ℂ) ^ ν = Gamma (ν + 1) * (√π : ℝ) := by
    rw [hdup]; field_simp
  generalize Gamma (ν / 2 + 1) = G3 at hd' g3 ⊢
  generalize Gamma ((1 + ν) / 2) = G1 at hd' g1 ⊢
  generalize Gamma (ν + 1) = G2 at hd' g2 ⊢
  generalize (1 / 2 * b / p) ^ ν = Y
  generalize riseProd ((1 + ν) / 2) k = R
  field_simp
  linear_combination (Y * X * R) * hd' + (Y * X * G1 * R * 2 ^ ν * G3) * hsg

/-! ### DLMF 10.43.25 -/

theorem integrableOn_besselI_gauss {ν q b : ℂ} (hb : b ≠ 0) (hν : |ν.re| < 1) (hq : 0 < q.re) :
    IntegrableOn (fun t : ℝ => besselI ν (b * t) * cexp (-(q * (t : ℂ) ^ 2))) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => (1 / 2 * b) ^ ν / (1 / 2 * (I * b)) ^ ν *
      (besselJ ν (I * b * t) * cexp (-(q * (t : ℂ) ^ 2)))) (Ioi 0) :=
    (integrableOn_besselJ_gauss (mul_ne_zero I_ne_zero hb) hν hq).const_mul _
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only
  rw [besselI_mul_ofReal ν hb ht]; ring

theorem ne_int_of_abs_re_lt {ν : ℂ} (hν : |ν.re| < 1) (h0 : ν ≠ 0) (n : ℤ) : ν ≠ n := fun e => by
  have h1 := congrArg re e
  rw [intCast_re] at h1
  rw [h1] at hν
  have h2 : |n| < 1 := by exact_mod_cast hν
  rw [Int.abs_lt_one_iff] at h2
  rw [h2, Int.cast_zero] at e
  exact h0 e

theorem dlmf_10_43_25_of_ne_zero {ν b p : ℂ} (hν : |ν.re| < 1) (h0 : ν ≠ 0)
    (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re) (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselK ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      (√π : ℝ) / (4 * p) * (1 / Complex.cos (1 / 2 * π * ν)) * cexp (b ^ 2 / (8 * p ^ 2)) *
        besselK (ν / 2) (b ^ 2 / (8 * p ^ 2)) := by
  have hb : b ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hbp; exact lt_irrefl _ hbp
  have hni := ne_int_of_abs_re_lt hν h0
  have hhr : (ν / 2).re = ν.re / 2 := by
    rw [show ν / 2 = ((1 / 2 : ℝ) : ℂ) * ν by push_cast; ring, re_ofReal_mul]; ring
  have hni2 := ne_int_of_abs_re_lt (ν := ν / 2) (by
    rw [hhr, abs_div, abs_two]; linarith [abs_nonneg ν.re]) (div_ne_zero h0 two_ne_zero)
  have hν' : |(-ν).re| < 1 := by rwa [neg_re, abs_neg]
  have e : ∀ t : ℝ, besselK ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      π / 2 / Complex.sin (ν * π) * (besselI (-ν) (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) -
        besselI ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2))) := fun t => by
    rw [dlmf_10_27_4 hni]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (integrableOn_besselI_gauss hb hν' hp2)
    (integrableOn_besselI_gauss hb hν hp2), dlmf_10_43_24 (abs_lt.1 hν).1 hp2 hp hbp,
    dlmf_10_43_24 (abs_lt.1 hν').1 hp2 hp hbp, dlmf_10_27_4 hni2, neg_div]
  have hs := (sin_mul_pi_ne_zero_iff ν).2 hni
  have hs2 := (sin_mul_pi_ne_zero_iff (ν / 2)).2 hni2
  have hd := Complex.sin_two_mul (ν / 2 * π)
  rw [show 2 * (ν / 2 * (π : ℂ)) = ν * π by ring] at hd
  rw [hd] at hs ⊢
  have hc : Complex.cos (ν / 2 * π) ≠ 0 := right_ne_zero_of_mul hs
  rw [show 1 / 2 * (π : ℂ) * ν = ν / 2 * π by ring]
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  generalize besselI (ν / 2) _ = X
  generalize besselI (-(ν / 2)) _ = Y
  generalize cexp _ = W
  generalize Complex.sin (ν / 2 * π) = P at *
  generalize Complex.cos (ν / 2 * π) = Q at *
  field_simp
  ring

/-- **DLMF 10.43.25** (`|ℜν| < 1`, `ℜp² > 0`, branch `ℜp > 0`, `ℜ(b/p) > 0`):
`∫₀^∞ K_ν(bt)e^{−p²t²}dt = (√π/(4p)) sec(½πν)e^{b²/(8p²)}K_{ν/2}(b²/(8p²))`. -/
theorem dlmf_10_43_25 {ν b p : ℂ} (hν : |ν.re| < 1) (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselK ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      (√π : ℝ) / (4 * p) * (1 / Complex.cos (1 / 2 * π * ν)) * cexp (b ^ 2 / (8 * p ^ 2)) *
        besselK (ν / 2) (b ^ 2 / (8 * p ^ 2)) := by
  by_cases h0 : ν = 0
  swap
  · exact dlmf_10_43_25_of_ne_zero hν h0 hp2 hp hbp
  subst h0
  have hb : b ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hbp; exact lt_irrefl _ hbp
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hx0 : b ^ 2 / (8 * p ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hb) (mul_ne_zero (by norm_num) (pow_ne_zero _ hp0))
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselK_small_le hb (half_pos hp2)
  have hball : ∀ᶠ ν : ℂ in 𝓝[≠] 0, ‖ν‖ ≤ 1 / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with ν h using by simpa using h
  have hL : Tendsto (fun ν : ℂ => ∫ t in Ioi (0 : ℝ), besselK ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)))
      (𝓝[≠] 0) (𝓝 (∫ t in Ioi (0 : ℝ), besselK 0 (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * Real.exp (-((p ^ 2).re / 2) * t ^ 2)))
      ?_ ?_ ((integrableOn_gauss_dom (δ := 1 / 2) (by rw [abs_lt]; norm_num) (half_pos hp2)).const_mul _) ?_
    · filter_upwards [hball, self_mem_nhdsWithin] with ν h1 h2
      refine (ContinuousOn.mul (((continuousOn_besselI_mul_ofReal (-ν) hb).sub
        (continuousOn_besselI_mul_ofReal ν hb)).const_smul (π / 2 / Complex.sin (ν * π)) |>.congr
          fun t _ => ?_) (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [dlmf_10_27_4 (ne_int_of_abs_re_lt (((abs_re_le_norm ν).trans h1).trans_lt (by norm_num)) h2)]
      ring
    · filter_upwards [hball] with ν h1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cexp_neg_mul_ofReal_sq]
      calc _ ≤ C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * Real.exp ((p ^ 2).re / 2 * t ^ 2)) *
            Real.exp (-(p ^ 2).re * t ^ 2) := by gcongr; exact hC ν h1 t ht
        _ = C * ((t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) * (Real.exp ((p ^ 2).re / 2 * t ^ 2) *
              Real.exp (-(p ^ 2).re * t ^ 2))) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ((besselK_entire_nu (mul_ne_zero hb (ofReal_ne_zero.2 (ne_of_gt ht)))).continuous.tendsto
        0).mono_left nhdsWithin_le_nhds |>.mul_const _
  have hR : ContinuousAt (fun ν : ℂ => (√π : ℝ) / (4 * p) * (1 / Complex.cos (1 / 2 * π * ν)) *
      cexp (b ^ 2 / (8 * p ^ 2)) * besselK (ν / 2) (b ^ 2 / (8 * p ^ 2))) 0 := by
    have h1 : ContinuousAt (fun ν : ℂ => 1 / Complex.cos (1 / 2 * π * ν)) 0 :=
      continuousAt_const.div (by fun_prop) (by simp)
    exact ((continuousAt_const.mul h1).mul continuousAt_const).mul
      ((besselK_entire_nu hx0).continuous.comp (by fun_prop : Continuous fun ν : ℂ => ν / 2)).continuousAt
  refine tendsto_nhds_unique hL ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [hball, self_mem_nhdsWithin] with ν h1 h2
  exact (dlmf_10_43_25_of_ne_zero (((abs_re_le_norm ν).trans h1).trans_lt (by norm_num)) h2 hp2 hp hbp).symm

/-! ### DLMF 10.43.28 -/

theorem integral_gauss_term_complex (a : ℂ) {ν q : ℂ} (hν : -1 < ν.re) (hq : 0 < q.re)
    (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * cexp (-(q * (t : ℂ) ^ 2)) *
        (t : ℂ) ^ ((ν + 2 * k + 2) - 1) =
      (1 / 2 * a) ^ ν * (1 / 2) * q ^ (-(ν + 1)) * (q ^ k)⁻¹ * Gamma (ν + 1 + k) *
        (cexp (-(a ^ 2 / (4 * q))) * kummerMReg (-(k : ℂ)) (ν + 1) (a ^ 2 / (4 * q))) := by
  have hq0 : q ≠ 0 := by intro e; rw [e, zero_re] at hq; exact lt_irrefl _ hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h := hasSum_integral_gauss (ν := ν) (s := ν + 2 * k + 2) (q := q)
    (by simp; linarith) hq a
  rw [← h.tsum_eq, show -(k : ℂ) = (ν + 1) - (ν + 1 + k) by ring, exp_neg_mul_kummerMReg,
    kummerMReg, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hG : Gamma (ν + 1 + k + j) = Gamma (ν + 1 + k) * riseProd (ν + 1 + k) j :=
    Gamma_add_nat_eq_riseProd (by simp; linarith) j
  have e1 : (ν + 2 * k + 2 + ν) / 2 + (j : ℂ) = ν + 1 + k + j := by ring
  have e2 : q ^ (-(ν + 1 + k + j : ℂ)) = q ^ (-(ν + 1)) * (q ^ k)⁻¹ * (q ^ j)⁻¹ := by
    rw [show -(ν + 1 + k + j : ℂ) = -(ν + 1) - ((k + j : ℕ) : ℂ) by push_cast; ring,
      cpow_sub _ _ hq0, cpow_natCast, pow_add, div_eq_mul_inv, mul_inv]; ring
  have e3 : (-(a ^ 2 / (4 * q))) ^ j = (-1) ^ j * (1 / 4 * a ^ 2) ^ j * (q ^ j)⁻¹ := by
    rw [← inv_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp
  rw [e1, hG, e2, e3, besselC, show ν + (j : ℂ) + 1 = ν + 1 + j by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- 10.22.67 for complex `a`, `b ≠ 0`, before the powers are combined. -/
theorem integral_gauss_JJ_complex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {ν q : ℂ} (hν : -1 < ν.re)
    (hq : 0 < q.re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(q * (t : ℂ) ^ 2)) * besselJ ν (a * t) * besselJ ν (b * t) =
      (1 / 2 * a) ^ ν * (1 / 2 * b) ^ ν * (1 / (2 * q) * q ^ (-ν) *
        cexp (-((a ^ 2 + b ^ 2) / (4 * q))) *
          ∑' s : ℕ, (b ^ 2 / (4 * q) * (a ^ 2 / (4 * q))) ^ s / (s ! * Gamma (ν + 1 + s))) := by
  have hq0 : q ≠ 0 := by intro e; rw [e, zero_re] at hq; exact lt_irrefl _ hq
  set F : ℕ → ℝ → ℂ := fun k t => (1 / 2 * b) ^ ν * (besselC ν k * (1 / 4 * b ^ 2) ^ k) *
    (besselJ ν (a * t) * cexp (-(q * (t : ℂ) ^ 2)) * (t : ℂ) ^ ((ν + 2 * k + 2) - 1)) with hF
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_le_rpow_exp_sq ν a (half_pos hq)
  set G : ℕ → ℝ → ℝ := fun k t => ‖(1 / 2 * b) ^ ν‖ * (‖besselC ν k‖ * ‖(1 / 4 * b ^ 2)‖ ^ k) *
    A * (t ^ (2 * ν.re + 2 * k + 1) * Real.exp (-(q.re / 2) * t ^ (2 : ℝ))) with hG
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hq2 := half_pos hq
  have hFG : ∀ k, ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ ≤ G k t := fun k t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have h1 : t ^ (2 * ν.re + 2 * k + 1) = t ^ ν.re * t ^ (ν.re + 2 * k + 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : Real.exp (-(q.re / 2) * t ^ (2 : ℝ)) =
        Real.exp (q.re / 2 * t ^ 2) * Real.exp (-q.re * t ^ 2) := by
      rw [← Real.exp_add, Real.rpow_two]; congr 1; ring
    simp only [hF, hG]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_cpow_ofReal_pos ht0,
      norm_cexp_neg_mul_ofReal_sq, h1, h2,
      show (ν + 2 * k + 2 - 1).re = ν.re + 2 * k + 1 by simp; ring]
    have := hA t ht0
    calc _ ≤ ‖(1 / 2 * b) ^ ν‖ * (‖besselC ν k‖ * ‖(1 / 4 * b ^ 2)‖ ^ k) *
          (A * (t ^ ν.re * Real.exp (q.re / 2 * t ^ 2)) * Real.exp (-q.re * t ^ 2) *
            t ^ (ν.re + 2 * k + 1)) := by gcongr
      _ = _ := by ring
  have hGi1 : ∀ k : ℕ, IntegrableOn (fun t : ℝ => t ^ (2 * ν.re + 2 * k + 1) *
      Real.exp (-(q.re / 2) * t ^ (2 : ℝ))) (Ioi 0) := fun k =>
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [hk0 k]) (by norm_num) hq2
  have hGi : ∀ k, IntegrableOn (G k) (Ioi 0) := fun k => (hGi1 k).const_mul _
  have hFi : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (hGi k).mono' ((continuousOn_const.mul (((continuousOn_besselJ_mul_ofReal ν ha).mul
      (by fun_prop)).mul (ws_continuousOn_cpow _))).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (hFG k))
  have hGv : ∀ k, ∫ t in Ioi (0 : ℝ), G k t = ‖(1 / 2 * b) ^ ν‖ * A * (1 / 2) *
      ((q.re / 2) ^ (-(ν.re + 1)) * (‖besselC ν k‖ * Real.Gamma (ν.re + 1 + k) *
        (‖(1 / 4 * b ^ 2)‖ / (q.re / 2)) ^ k)) := fun k => by
    simp only [hG]
    rw [integral_const_mul,
      _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith [hk0 k]) hq2,
      show (2 * ν.re + 2 * k + 1 + 1) / 2 = ν.re + 1 + k by ring,
      show -(2 * ν.re + 2 * k + 1 + 1) / 2 = -(ν.re + 1) - k by ring,
      Real.rpow_sub hq2, Real.rpow_natCast, div_pow ‖(1 / 4 * b ^ 2)‖]
    simp only [div_eq_mul_inv]; ring
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => setIntegral_mono_on (hFi k).norm (hGi k) measurableSet_Ioi (hFG k)) ?_
    simp only [hGv]
    exact ((summable_norm_besselC_mul_Gamma ν (by linarith) (by positivity)).mul_left _).mul_left _
  have hH := hasSum_integral_of_summable_integral_norm hFi hsum
  have hL : ∫ t in Ioi (0 : ℝ), ∑' k, F k t = ∫ t in Ioi (0 : ℝ), t * cexp (-(q * (t : ℂ) ^ 2)) *
      besselJ ν (a * t) * besselJ ν (b * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e : ∀ k : ℕ, F k t = (1 / 2 * b) ^ ν * (t : ℂ) ^ (ν + 1) *
        (besselJ ν (a * t) * cexp (-(q * (t : ℂ) ^ 2))) *
          (besselC ν k * (1 / 4 * (b * t) ^ 2) ^ k) := fun k => by
      simp only [hF]
      rw [show ν + 2 * (k : ℂ) + 2 - 1 = (ν + 1) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ ht0, cpow_natCast, pow_mul, show 1 / 4 * (b * (t : ℂ)) ^ 2 =
          1 / 4 * b ^ 2 * (t : ℂ) ^ 2 by ring, mul_pow (1 / 4 * b ^ 2)]
      ring
    simp only [e]
    rw [tsum_mul_left, besselJ_eq_mul_besselE ν (b * t), besselE,
      show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring, ofReal_pos_mul_cpow ht,
      cpow_add _ _ ht0, cpow_one]
    ring
  rw [hL] at hH
  have hR := (hasSum_weber_cauchy (ν + 1) (b ^ 2 / (4 * q)) (a ^ 2 / (4 * q))).mul_left
    ((1 / 2 * a) ^ ν * (1 / 2 * b) ^ ν * (1 / 2) * q ^ (-(ν + 1)) *
      cexp (-(a ^ 2 / (4 * q))))
  have hEq := hH.unique (hR.congr_fun fun k => by
    simp only [hF]
    rw [integral_const_mul, integral_gauss_term_complex a hν hq, besselC,
      show ν + (k : ℂ) + 1 = ν + 1 + k by ring]
    have hG0 : Gamma (ν + 1 + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith [hk0 k])
    have e3 : (-(b ^ 2 / (4 * q))) ^ k = (-1) ^ k * (1 / 4 * b ^ 2) ^ k * (q ^ k)⁻¹ := by
      rw [← inv_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp
    rw [e3]
    generalize kummerMReg _ _ _ = M
    field_simp)
  rw [hEq, show -(ν + 1) = -ν - 1 by ring, cpow_sub _ _ hq0, cpow_one,
    add_div, neg_add, Complex.exp_add]
  field_simp


/-- 10.43.28 for complex `a`, `b ≠ 0`, before the powers are combined. -/
theorem integral_gauss_II_complex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {ν q : ℂ} (hν : -1 < ν.re)
    (hq : 0 < q.re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(q * (t : ℂ) ^ 2)) * besselI ν (a * t) * besselI ν (b * t) =
      (1 / 2 * a) ^ ν * (1 / 2 * b) ^ ν * (1 / (2 * q) * q ^ (-ν) *
        cexp ((a ^ 2 + b ^ 2) / (4 * q)) *
          ∑' s : ℕ, (b ^ 2 / (4 * q) * (a ^ 2 / (4 * q))) ^ s / (s ! * Gamma (ν + 1 + s))) := by
  have hIa := mul_ne_zero I_ne_zero ha
  have hIb := mul_ne_zero I_ne_zero hb
  have h := integral_gauss_JJ_complex hIa hIb hν hq
  have ka : (1 / 2 * (I * a)) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) hIa))
  have kb : (1 / 2 * (I * b)) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) hIb))
  have e : ∀ t ∈ Ioi (0 : ℝ), t * cexp (-(q * (t : ℂ) ^ 2)) * besselI ν (a * t) * besselI ν (b * t) =
      (1 / 2 * a) ^ ν / (1 / 2 * (I * a)) ^ ν * ((1 / 2 * b) ^ ν / (1 / 2 * (I * b)) ^ ν) *
        (t * cexp (-(q * (t : ℂ) ^ 2)) * besselJ ν (I * a * t) * besselJ ν (I * b * t)) := fun t ht => by
    rw [besselI_mul_ofReal ν ha ht, besselI_mul_ofReal ν hb ht]; ring
  have e1 : -(((I * a) ^ 2 + (I * b) ^ 2) / (4 * q)) = (a ^ 2 + b ^ 2) / (4 * q) := by
    rw [mul_pow, mul_pow, I_sq]; ring
  have e2 : (I * b) ^ 2 / (4 * q) * ((I * a) ^ 2 / (4 * q)) = b ^ 2 / (4 * q) * (a ^ 2 / (4 * q)) := by
    rw [mul_pow, mul_pow, I_sq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h, e1, e2]
  generalize (1 / 2 * (I * a)) ^ ν = X at ka ⊢
  generalize (1 / 2 * (I * b)) ^ ν = Y at kb ⊢
  field_simp

/-- `I_ν(ab/(2p²))` with the powers split, when `ℜp`, `ℜ(a/p)`, `ℜ(b/p) > 0`. -/
theorem besselI_scaled_complex {a b p : ℂ} (hp : 0 < p.re) (ha : 0 < (a / p).re) (hb : 0 < (b / p).re)
    (ν : ℂ) :
    besselI ν (a * b / (2 * p ^ 2)) = (1 / 2 * a) ^ ν * (1 / 2 * b) ^ ν * (p ^ 2) ^ (-ν) *
      ∑' s : ℕ, (b ^ 2 / (4 * p ^ 2) * (a ^ 2 / (4 * p ^ 2))) ^ s / (s ! * Gamma (ν + 1 + s)) := by
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hh : ∀ x : ℂ, 0 < (x / p).re → 0 < (1 / 2 * x / p).re := fun x hx => by
    rw [show 1 / 2 * x / p = ((1 / 2 : ℝ) : ℂ) * (x / p) by push_cast; ring, re_ofReal_mul]
    positivity
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hh a ha)))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hh b hb)))
  have hpn : p ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hp0)
  rw [besselI]
  congr 1
  · rw [show 1 / 2 * (a * b / (2 * p ^ 2)) = (1 / 2 * a / p) * (1 / 2 * b / p) by field_simp,
      mul_cpow ⟨by linarith, by linarith⟩, half_cpow_split hp ha, half_cpow_split hp hb, sq_cpow hp,
      show 2 * -ν = -ν + -ν by ring, cpow_add _ _ hp0, cpow_neg]
    field_simp
  · refine tsum_congr fun s => ?_
    rw [show ν + (s : ℂ) + 1 = ν + 1 + s by ring]
    congr 2; field_simp; ring

/-- **DLMF 10.43.28** (`ℜν > −1`, `ℜp² > 0`; complex `a`, `b` with the branches `ℜp > 0`, `ℜ(a/p) > 0`,
`ℜ(b/p) > 0`):
`∫₀^∞ te^{−p²t²}I_ν(at)I_ν(bt)dt = (2p²)^{−1}e^{(a²+b²)/(4p²)}I_ν(ab/(2p²))`. -/
theorem dlmf_10_43_28_complex {ν a b p : ℂ} (hν : -1 < ν.re) (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hap : 0 < (a / p).re) (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * besselI ν (a * t) * besselI ν (b * t) =
      1 / (2 * p ^ 2) * cexp ((a ^ 2 + b ^ 2) / (4 * p ^ 2)) * besselI ν (a * b / (2 * p ^ 2)) := by
  have ha : a ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hap; exact lt_irrefl _ hap
  have hb : b ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hbp; exact lt_irrefl _ hbp
  rw [integral_gauss_II_complex ha hb hν hp2, besselI_scaled_complex hp hap hbp]
  ring

/-- For `ℜp² > 0` one of `±p` has positive real part. -/
theorem exists_sq_eq_re_pos {p : ℂ} (hp2 : 0 < (p ^ 2).re) : ∃ r : ℂ, 0 < r.re ∧ r ^ 2 = p ^ 2 := by
  have h : p.re ≠ 0 := by
    intro e; rw [sq, mul_re, e] at hp2; nlinarith [mul_self_nonneg p.im]
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨-p, by rw [neg_re]; linarith, by ring⟩
  · exact ⟨p, h, rfl⟩

theorem ofReal_div_re_pos {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : 0 < p.re) : 0 < ((a : ℂ) / p).re := by
  have h0 : 0 < normSq p := normSq_pos.2 (by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp)
  rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
  positivity

/-- **DLMF 10.43.28** (`ℜν > −1`, `ℜp² > 0`, `a, b > 0`):
`∫₀^∞ te^{−p²t²}I_ν(at)I_ν(bt)dt = (2p²)^{−1}e^{(a²+b²)/(4p²)}I_ν(ab/(2p²))`. -/
theorem dlmf_10_43_28 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν p : ℂ} (hν : -1 < ν.re)
    (hp2 : 0 < (p ^ 2).re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * besselI ν (a * t) * besselI ν (b * t) =
      1 / (2 * p ^ 2) * cexp ((a ^ 2 + b ^ 2) / (4 * p ^ 2)) * besselI ν (a * b / (2 * p ^ 2)) := by
  obtain ⟨r, hr, e⟩ := exists_sq_eq_re_pos hp2
  rw [← e] at hp2 ⊢
  exact dlmf_10_43_28_complex hν hp2 hr (ofReal_div_re_pos ha hr) (ofReal_div_re_pos hb hr)

/-! ### DLMF 10.43.29 -/

theorem integrableOn_gauss_II {a q ν : ℂ} (ha : a ≠ 0) (hν : -1 < ν.re) (hq : 0 < q.re) :
    IntegrableOn (fun t : ℝ => t * cexp (-(q * (t : ℂ) ^ 2)) * besselI ν (a * t) * besselI ν (a * t))
      (Ioi 0) := by
  have hq4 : 0 < q.re / 4 := by positivity
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_le_rpow_exp_sq ν (I * a) hq4
  have hc := continuousOn_besselI_mul_ofReal ν ha
  set κ := ‖(1 / 2 * a) ^ ν / (1 / 2 * (I * a)) ^ ν‖
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * ν.re + 1) (by linarith)
    (by norm_num) (half_pos hq)
  refine Integrable.mono' (hi.const_mul ((κ * A) ^ 2)) (((ContinuousOn.mul (by fun_prop) hc).mul
    hc).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have h1 : ‖besselI ν (a * t)‖ ≤ κ * (A * (t ^ ν.re * Real.exp (q.re / 4 * t ^ 2))) := by
    rw [besselI_mul_ofReal ν ha ht, norm_mul]; gcongr; exact hA t ht0
  have h2 : t ^ (2 * ν.re + 1) = t * (t ^ ν.re * t ^ ν.re) := by
    rw [Real.rpow_add ht0, Real.rpow_one, two_mul, Real.rpow_add ht0]; ring
  have h3 : Real.exp (-(q.re / 2) * t ^ (2 : ℝ)) = Real.exp (-q.re * t ^ 2) *
      (Real.exp (q.re / 4 * t ^ 2) * Real.exp (q.re / 4 * t ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.rpow_two]; congr 1; ring
  rw [norm_mul, norm_mul, norm_mul, norm_cexp_neg_mul_ofReal_sq, norm_real,
    Real.norm_of_nonneg ht0.le, h2, h3]
  calc _ ≤ t * Real.exp (-q.re * t ^ 2) * (κ * (A * (t ^ ν.re * Real.exp (q.re / 4 * t ^ 2)))) *
        (κ * (A * (t ^ ν.re * Real.exp (q.re / 4 * t ^ 2)))) := by gcongr
    _ = _ := by ring

/-- **DLMF 10.43.29** (`ℜp² > 0`; complex `a` with the branches `ℜp > 0`, `ℜ(a/p) > 0`):
`∫₀^∞ te^{−p²t²}I₀(at)K₀(at)dt = (4p²)^{−1}e^{a²/(2p²)}K₀(a²/(2p²))`. -/
theorem dlmf_10_43_29_complex {a p : ℂ} (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hap : 0 < (a / p).re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * besselI 0 (a * t) * besselK 0 (a * t) =
      1 / (4 * p ^ 2) * cexp (a ^ 2 / (2 * p ^ 2)) * besselK 0 (a ^ 2 / (2 * p ^ 2)) := by
  have ha : a ≠ 0 := by intro e; rw [e, zero_div, zero_re] at hap; exact lt_irrefl _ hap
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set q := p ^ 2 with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp0
  set z := a ^ 2 / (2 * q) with hz
  have hz0 : z ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (mul_ne_zero two_ne_zero hq0)
  set G : ℂ → ℝ → ℂ := fun s t => t * cexp (-(q * (t : ℂ) ^ 2)) *
    (besselI s (a * t) + besselI (-s) (a * t)) * besselK s (a * t) with hG
  have hball : ∀ᶠ ν : ℂ in 𝓝[≠] 0, ‖ν‖ ≤ 1 / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with ν h using by simpa using h
  have hval : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → s ≠ 0 → ∫ t in Ioi (0 : ℝ), G s t =
      1 / (2 * q) * cexp z * besselK s z := fun s h1 h2 => by
    have hr := ((abs_re_le_norm s).trans h1).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have hni := ne_int_of_abs_re_lt hr h2
    have c1 : -1 < s.re := (abs_lt.1 hr).1
    have c2 : -1 < (-s).re := by rw [neg_re]; linarith [(abs_lt.1 hr).2]
    have e : ∀ t : ℝ, G s t = π / 2 / Complex.sin (s * π) *
        (t * cexp (-(q * (t : ℂ) ^ 2)) * besselI (-s) (a * t) * besselI (-s) (a * t) -
          t * cexp (-(q * (t : ℂ) ^ 2)) * besselI s (a * t) * besselI s (a * t)) := fun t => by
      simp only [hG]
      rw [dlmf_10_27_4 hni]; ring
    simp only [e]
    rw [integral_const_mul, integral_sub (integrableOn_gauss_II ha c2 hp2)
      (integrableOn_gauss_II ha c1 hp2), hq, dlmf_10_43_28_complex c1 hp2 hp hap hap,
      dlmf_10_43_28_complex c2 hp2 hp hap hap, ← hq, dlmf_10_27_4 hni,
      show (a ^ 2 + a ^ 2) / (4 * q) = z by rw [hz]; field_simp; ring,
      show a * a / (2 * q) = z by rw [hz]; ring]
    ring
  have hq4 : 0 < q.re / 4 := by positivity
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselI_small_le ha hq4
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselK_small_le ha hq4
  have hL : Tendsto (fun s => ∫ t in Ioi (0 : ℝ), G s t) (𝓝[≠] 0) (𝓝 (∫ t in Ioi (0 : ℝ), G 0 t)) := by
    have i1 := integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hp2) (s := 0) (by norm_num)
    have i2 := integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hp2) (s := 2) (by norm_num)
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((i1.add i2).const_mul (4 * (A * B))) ?_
    · filter_upwards [hball, self_mem_nhdsWithin] with ν h1 h2
      have hni := ne_int_of_abs_re_lt (((abs_re_le_norm ν).trans h1).trans_lt (by norm_num)) h2
      have c1 := continuousOn_besselI_mul_ofReal ν ha
      have c2 := continuousOn_besselI_mul_ofReal (-ν) ha
      have c3 : ContinuousOn (fun t : ℝ => besselK ν (a * t)) (Ioi 0) := by
        refine ((continuousOn_const (c := (π / 2 / Complex.sin (ν * π) : ℂ))).mul (c2.sub c1)).congr
          fun t _ => ?_
        rw [dlmf_10_27_4 hni]
        simp only [Pi.mul_apply, Pi.sub_apply]
        ring
      exact ((ContinuousOn.mul (by fun_prop) (c1.add c2)).mul c3).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hball] with ν h1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have b1 := hA ν h1 t ht0
      have b2 := hA (-ν) (by rwa [norm_neg]) t ht0
      have b3 := hB ν h1 t ht0
      set y := t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ) with hy
      have hy0 : 0 < y := by positivity
      have hyy : t * (y * y) ≤ 2 * (1 + t ^ 2) := by
        have m1 : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
          rw [← Real.rpow_add ht0]; norm_num
        have m2 : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) = 1 := by
          rw [← Real.rpow_add ht0]; norm_num
        have m3 : t * (t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) = 1 := by
          rw [← Real.rpow_add ht0, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num,
            Real.rpow_neg_one, mul_inv_cancel₀ ht0.ne']
        have : t * (y * y) = t ^ 2 + 2 * t + 1 := by
          rw [hy]; linear_combination t * m1 + 2 * t * m2 + m3
        nlinarith [sq_nonneg (t - 1)]
      have h3 : Real.exp (-(q.re / 2) * t ^ 2) = Real.exp (-q.re * t ^ 2) *
          (Real.exp (q.re / 4 * t ^ 2) * Real.exp (q.re / 4 * t ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simp only [hG, Pi.add_apply, Real.rpow_zero, Real.rpow_two]
      rw [norm_mul, norm_mul, norm_mul, norm_cexp_neg_mul_ofReal_sq, norm_real,
        Real.norm_of_nonneg ht0.le, h3]
      set E := Real.exp (q.re / 4 * t ^ 2)
      have hE : 0 < E := Real.exp_pos _
      have hE1 := Real.exp_pos (-q.re * t ^ 2)
      calc _ ≤ t * Real.exp (-q.re * t ^ 2) * (A * (y * E) + A * (y * E)) * (B * (y * E)) := by
            gcongr
            exact (norm_add_le _ _).trans (add_le_add b1 b2)
        _ = 2 * (A * B) * (Real.exp (-q.re * t ^ 2) * (E * E)) * (t * (y * y)) := by ring
        _ ≤ 2 * (A * B) * (Real.exp (-q.re * t ^ 2) * (E * E)) * (2 * (1 + t ^ 2)) := by gcongr
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hat := mul_ne_zero ha (ofReal_ne_zero.2 (ne_of_gt ht))
      have cI := (differentiable_besselI_nu hat).continuous
      have cK := (besselK_entire_nu hat).continuous
      exact ((by fun_prop : Continuous fun s => G s t).tendsto 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun s => 1 / (2 * q) * cexp z * besselK s z) (𝓝[≠] 0)
      (𝓝 (1 / (2 * q) * cexp z * besselK 0 z)) :=
    (((besselK_entire_nu hz0).continuous.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul _
  have hE := tendsto_nhds_unique hL (hR.congr' (by
    filter_upwards [hball, self_mem_nhdsWithin] with s h1 h2 using (hval s h1 h2).symm))
  have e2 : ∀ t : ℝ, G 0 t = 2 * (t * cexp (-(q * (t : ℂ) ^ 2)) * besselI 0 (a * t) * besselK 0 (a * t)) :=
    fun t => by simp only [hG, neg_zero]; ring
  simp only [e2] at hE
  rw [integral_const_mul] at hE
  linear_combination (1 / 2 : ℂ) * hE

/-- **DLMF 10.43.29** (`ℜp² > 0`, `a > 0`):
`∫₀^∞ te^{−p²t²}I₀(at)K₀(at)dt = (4p²)^{−1}e^{a²/(2p²)}K₀(a²/(2p²))`. -/
theorem dlmf_10_43_29 {a : ℝ} (ha : 0 < a) {p : ℂ} (hp2 : 0 < (p ^ 2).re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * besselI 0 (a * t) * besselK 0 (a * t) =
      1 / (4 * p ^ 2) * cexp (a ^ 2 / (2 * p ^ 2)) * besselK 0 (a ^ 2 / (2 * p ^ 2)) := by
  obtain ⟨r, hr, e⟩ := exists_sq_eq_re_pos hp2
  rw [← e] at hp2 ⊢
  exact dlmf_10_43_29_complex hp2 hr (ofReal_div_re_pos ha hr)

end Azurite.DLMF
