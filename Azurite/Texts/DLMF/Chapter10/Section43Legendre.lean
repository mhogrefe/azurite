/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Trip
public import Azurite.Texts.DLMF.Chapter10.Section32MBProd
public import Azurite.Texts.DLMF.Chapter10.Section43KJ

@[expose] public section

/-!
# DLMF §10.43(iv): The Laplace transform of `t^{μ−1}K_ν(t)` (10.43.22)

At `a = 1` the integral is `√π2^{−μ}Γ(μ+ν)Γ(μ−ν)/Γ(μ+½)` (`integral_exp_neg_besselK`). Expanding
`e^{(1−a)t}` gives a series in `½(1 − a)` near `a = 1`; Euler's transformation (15.8.1) and analytic
continuation in `a` give, for `ℜa > −1`, `(½π)^{1/2}Γ(μ−ν)Γ(μ+ν)(1+a)^{½−μ}𝐅(½+ν, ½−ν; ½+μ; ½−½a)`
(`integral_laplace_besselK`). This is DLMF's right side in each of its forms:

* `dlmf_10_43_22`: `−1 < a < 1`, with the Ferrers function `𝖯` (14.3.1);
* `dlmf_10_43_22_legendre`: `ℜa > 0`, `a ∉ (0, 1]`, with `P` (14.3.6) and the principal value of
  `(a² − 1)^{−½μ+¼}`;
* `dlmf_10_43_22_legendre_split`: `ℜa > −1`, `a ∉ (−1, 1]`, with `(a² − 1)^{−½μ+¼}` read as
  `(a − 1)^{−½μ+¼}(a + 1)^{−½μ+¼}`. This includes the imaginary axis, on whose lower half the
  principal value of `(a² − 1)^{−½μ+¼}` jumps.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### The case `a = 1` -/

theorem norm_cosh_mul_ofReal_le (ν : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.cosh (ν * u)‖ ≤ Real.exp (|ν.re| * u) := by
  rw [Complex.cosh, norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_exp, norm_exp, neg_re, re_mul_ofReal]
  have h1 : Real.exp (ν.re * u) ≤ Real.exp (|ν.re| * u) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hu)
  have h2 : Real.exp (-(ν.re * u)) ≤ Real.exp (|ν.re| * u) :=
    Real.exp_le_exp.2 (by nlinarith [neg_abs_le ν.re])
  linarith

theorem integrableOn_cosh_mul_one_add_cosh (ν : ℂ) {σ : ℝ} (h : |ν.re| < σ) :
    IntegrableOn (fun u : ℝ => ‖Complex.cosh (ν * u)‖ * (1 + Real.cosh u) ^ (-σ)) (Ioi 0) := by
  have hi : IntegrableOn (fun u : ℝ => 2 ^ σ * Real.exp (-(σ - |ν.re|) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hc : Continuous fun u : ℝ => ‖Complex.cosh (ν * u)‖ * (1 + Real.cosh u) ^ (-σ) :=
    (by fun_prop : Continuous fun u : ℝ => ‖Complex.cosh (ν * u)‖).mul
      ((by fun_prop : Continuous fun u : ℝ => 1 + Real.cosh u).rpow_const
        fun u => Or.inl (by linarith [Real.cosh_pos u] : (0 : ℝ) < 1 + Real.cosh u).ne')
  refine Integrable.mono' hi hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) < u := hu
  have h1 : Real.exp u / 2 ≤ 1 + Real.cosh u := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have h0 : 0 ≤ σ := (abs_nonneg _).trans h.le
  have hp : 0 < 1 + Real.cosh u := by linarith [Real.cosh_pos u]
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ Real.exp (|ν.re| * u) * (Real.exp u / 2) ^ (-σ) := by
        gcongr ?_ * ?_
        · exact norm_cosh_mul_ofReal_le ν hu0.le
        · exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = _ := by
        rw [Real.div_rpow (Real.exp_pos _).le two_pos.le, ← Real.exp_mul, Real.rpow_neg two_pos.le,
          div_inv_eq_mul, ← mul_assoc, ← Real.exp_add, mul_comm]
        congr 2; ring

/-- `∫₀^∞ cosh(νu)(1 + cosh u)^{−s}du = 2^{s−1}Γ(s+ν)Γ(s−ν)/Γ(2s)`, `ℜs > |ℜν|`. -/
theorem integral_cosh_mul_one_add_cosh {s ν : ℂ} (h : |ν.re| < s.re) :
    ∫ u in Ioi (0 : ℝ), Complex.cosh (ν * u) * ((1 + Real.cosh u : ℝ) : ℂ) ^ (-s) =
      2 ^ s / 2 * (Gamma (s + ν) * Gamma (s - ν) / Gamma (2 * s)) := by
  have h1 := integral_cosh_mul_two_cosh_cpow (t := s) (d := 2 * ν) (by
    have : (2 * ν).re = 2 * ν.re := by simp
    rw [this, abs_mul, abs_two]; linarith)
  have h2 := integral_comp_mul_left_Ioi (fun u : ℝ => Complex.cosh (ν * u) *
    ((1 + Real.cosh u : ℝ) : ℂ) ^ (-s)) 0 (b := 2) two_pos
  rw [mul_zero] at h2
  have e : ∀ v : ℝ, Complex.cosh (ν * ((2 * v : ℝ) : ℂ)) * ((1 + Real.cosh (2 * v) : ℝ) : ℂ) ^ (-s) =
      2 ^ s * (Complex.cosh (2 * ν * v) * ((2 * Real.cosh v : ℝ) : ℂ) ^ (-2 * s)) := fun v => by
    have hc := Real.cosh_pos v
    have e1 : 1 + Real.cosh (2 * v) = 2⁻¹ * (2 * Real.cosh v) ^ 2 := by
      rw [Real.cosh_two_mul, Real.sinh_sq]; ring
    have e2 : (((2 * Real.cosh v) ^ 2 : ℝ) : ℂ) ^ (-s) = ((2 * Real.cosh v : ℝ) : ℂ) ^ (-2 * s) := by
      rw [ofReal_pow, sq_cpow (by rw [ofReal_re]; positivity)]; congr 1; ring
    rw [e1, ofReal_mul 2⁻¹, mul_cpow_ofReal_nonneg (by norm_num) (by positivity), e2, ofReal_inv,
      ofReal_ofNat, inv_cpow _ _ (by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
        exact Real.pi_pos.ne), cpow_neg 2, inv_inv]
    push_cast
    rw [show ν * (2 * (v : ℂ)) = 2 * ν * v by ring]; ring
  simp only [e] at h2
  rw [integral_const_mul, h1, real_smul, ofReal_inv, ofReal_ofNat] at h2
  rw [mul_div_cancel_left₀ ν two_ne_zero] at h2
  linear_combination (-2 : ℂ) * h2

/-- `∫₀^∞ t^{s−1}e^{−t}K_ν(t)dt = √π2^{−s}Γ(s+ν)Γ(s−ν)/Γ(s+½)`, `ℜs > |ℜν|`. -/
theorem integral_exp_neg_besselK {s ν : ℂ} (h : |ν.re| < s.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-t) * besselK ν t =
      (√π : ℝ) * 2 ^ (-s) * (Gamma (s + ν) * Gamma (s - ν) / Gamma (s + 1 / 2)) := by
  have hs : 0 < s.re := (abs_nonneg _).trans_lt h
  set f : ℝ → ℝ → ℂ := fun u t => Complex.cosh (ν * u) *
    ((t : ℂ) ^ (s - 1) * cexp (-(((1 + Real.cosh u : ℝ) : ℂ) * t))) with hf
  have hm : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ => (p.2 : ℂ) ^ (s - 1) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2 : ℂ)).pow_const _
    have h2 : Measurable fun p : ℝ × ℝ => Complex.cosh (ν * p.1) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.cosh (ν * p.1)).measurable
    have h3 : Measurable fun p : ℝ × ℝ => cexp (-(((1 + Real.cosh p.1 : ℝ) : ℂ) * p.2)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (-(((1 + Real.cosh p.1 : ℝ) : ℂ) * p.2))).measurable
    exact h2.mul (h1.mul h3)
  have hpos : ∀ u : ℝ, 0 < 1 + Real.cosh u := fun u => by linarith [Real.cosh_pos u]
  have hn : ∀ u : ℝ, ∀ t ∈ Ioi (0 : ℝ), ‖f u t‖ =
      ‖Complex.cosh (ν * u)‖ * (t ^ (s.re - 1) * Real.exp (-((1 + Real.cosh u) * t))) := fun u t ht => by
    simp only [hf]
    rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht, norm_exp, sub_re, one_re, neg_re, re_ofReal_mul,
      ofReal_re]
  have hti : ∀ u : ℝ, IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-((1 + Real.cosh u) * t)))
      (Ioi 0) := fun u => by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (by linarith) one_pos (hpos u)
    simpa only [Real.rpow_one, neg_mul] using this
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    constructor
    · filter_upwards with u
      refine Integrable.mono' ((hti u).const_mul ‖Complex.cosh (ν * u)‖)
        (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hn u t ht).le
    · refine ((integrableOn_cosh_mul_one_add_cosh ν h).const_mul (Real.Gamma s.re)).congr ?_
      filter_upwards with u
      simp only [Function.uncurry]
      rw [setIntegral_congr_fun measurableSet_Ioi (hn u), integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hs (hpos u), one_div, Real.inv_rpow (hpos u).le,
        ← Real.rpow_neg (hpos u).le]
      ring
  have hsw := integral_integral_swap hint
  have e1 : ∀ u : ℝ, ∫ t in Ioi (0 : ℝ), f u t =
      Gamma s * (Complex.cosh (ν * u) * ((1 + Real.cosh u : ℝ) : ℂ) ^ (-s)) := fun u => by
    simp only [hf]
    rw [integral_const_mul, integral_cpow_mul_cexp_neg hs (by rw [ofReal_re]; exact hpos u)]; ring
  have e2 : ∀ t ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f u t =
      (t : ℂ) ^ (s - 1) * cexp (-t) * besselK ν t := fun t ht => by
    rw [dlmf_10_32_9 ν (show 0 < (t : ℂ).re by rw [ofReal_re]; exact ht), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hf]
    rw [show -(((1 + Real.cosh u : ℝ) : ℂ) * t) = -t + -(t * Real.cosh u) by push_cast; ring,
      Complex.exp_add]
    ring
  simp only [e1] at hsw
  rw [integral_const_mul, integral_cosh_mul_one_add_cosh h, setIntegral_congr_fun measurableSet_Ioi e2] at hsw
  rw [← hsw]
  have hd := Complex.Gamma_mul_Gamma_add_half s
  have g1 := Gamma_ne_zero_of_re_pos hs
  have g2 : Gamma (s + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g3 : Gamma (2 * s) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hs)
  have p2 : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  rw [show (1 : ℂ) - 2 * s = 1 + (-s + -s) by ring, cpow_add _ _ two_ne_zero, cpow_add _ _ two_ne_zero,
    cpow_one, cpow_neg] at hd
  rw [cpow_neg]
  generalize Gamma (s + ν) * Gamma (s - ν) = W
  generalize Gamma (s + 1 / 2) = G2 at *
  generalize Gamma (2 * s) = G3 at *
  generalize Gamma s = G1 at *
  generalize (2 : ℂ) ^ s = T at *
  field_simp at hd ⊢
  linear_combination W * hd

/-! ### Euler's transformation near `0` -/

/-- **DLMF 15.8.1** (third form) for small `z`: `𝐅(a, b; c; z) = (1 − z)^{c−a−b}𝐅(c − a, c − b; c; z)`. -/
theorem hypRegSeries_euler_near_zero (a b c : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∀ z : ℂ, ‖z‖ < ρ →
    hypRegSeries a b c z = (1 - z) ^ (c - a - b) * hypRegSeries (c - a) (c - b) c z := by
  obtain ⟨r, hr0, hr1, hr⟩ := pfaff_near_zero a b c
  obtain ⟨q, hq0, hq1, hq⟩ := pfaff_near_zero (c - b) a c
  refine ⟨min r (q / 2), lt_min hr0 (by positivity), (min_le_left _ _).trans hr1, fun z hz => ?_⟩
  have h1 : ‖z‖ < r := hz.trans_le (min_le_left _ _)
  have h2 : ‖z‖ < q / 2 := hz.trans_le (min_le_right _ _)
  have hre : 0 < (1 - z).re := by
    have := (abs_le.1 (abs_re_le_norm z)).2
    rw [sub_re, one_re]; linarith
  have hz1 : 1 - z ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  have hz2 : z - 1 ≠ 0 := by intro e; apply hz1; linear_combination -e
  have hw : ‖z / (z - 1)‖ < q := by
    have h3 : 1 / 2 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have e1 : 1 - z / (z - 1) = (1 - z)⁻¹ := by field_simp; ring
  have e2 : z / (z - 1) / (z / (z - 1) - 1) = z := by
    have : z / (z - 1) - 1 = (z - 1)⁻¹ := by field_simp; ring
    rw [this]; field_simp
  have harg : (1 - z).arg ≠ π := by
    have := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    intro e; linarith [Real.pi_pos, this.2]
  rw [hr z h1, hypRegSeries_comm a (c - b), hq _ hw, e1, e2, inv_cpow _ _ harg, cpow_neg _ (c - b),
    inv_inv, ← mul_assoc, ← cpow_add _ _ hz1, hypRegSeries_comm (c - b)]
  congr 2; ring

/-! ### The Laplace transform -/

/-- `t^{μ−1}e^{−at}K_ν(t)`. -/
noncomputable def laplaceK (μ ν a : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t

theorem continuousOn_besselK_ofReal (ν : ℂ) : ContinuousOn (fun t : ℝ => besselK ν t) (Ioi 0) := by
  simpa using continuousOn_besselK_scaled ν (z := 1) (by simp)

theorem continuousOn_laplaceK (μ ν a : ℂ) : ContinuousOn (laplaceK μ ν a) (Ioi 0) :=
  ((ws_continuousOn_cpow (μ - 1)).mul (by fun_prop)).mul (continuousOn_besselK_ofReal ν)

theorem exists_laplaceK_dom {μ ν : ℂ} (h : |ν.re| < μ.re) {A : ℝ} (hA : -1 < A) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ a : ℂ, A ≤ a.re → ∀ t ∈ Ioi (0 : ℝ), ‖laplaceK μ ν a t‖ ≤ g t := by
  set B := min A 0 with hB
  have hB0 : B ≤ 0 := min_le_right _ _
  have hB1 : -1 < B := lt_min hA (by norm_num)
  have hδ : 0 < 1 + B := by linarith
  have m1 := (integral_besselK_mellin (s := μ) (ν := (ν.re : ℂ)) (by simpa using h) hδ).1.norm
  refine ⟨_, m1, fun a ha t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have h1 := norm_besselK_le_exp ν (w := (t : ℂ)) (β := -B * t) (ρ := (1 + B) * t) (by nlinarith)
    (by positivity) (by rw [ofReal_re]; linarith)
  rw [ofReal_mul] at h1
  have h2 : Real.exp (-(a.re * t)) ≤ Real.exp (-(B * t)) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left A 0])
  rw [laplaceK, norm_mul, norm_mul, norm_mul (besselK _ _), norm_exp, neg_re, re_mul_ofReal]
  calc _ ≤ ‖(t : ℂ) ^ (μ - 1)‖ * Real.exp (-(B * t)) *
        (Real.exp (-(-B * t)) * ‖besselK (ν.re : ℂ) ((1 + B : ℝ) * t)‖) := by gcongr
    _ = (Real.exp (-(B * t)) * Real.exp (-(-B * t))) * (‖besselK (ν.re : ℂ) ((1 + B : ℝ) * t)‖ *
          ‖(t : ℂ) ^ (μ - 1)‖) := by ring
    _ = _ := by
        rw [← Real.exp_add, show -(B * t) + -(-B * t) = 0 by ring, Real.exp_zero, one_mul]

theorem integrableOn_laplaceK {μ ν a : ℂ} (h : |ν.re| < μ.re) (ha : -1 < a.re) :
    IntegrableOn (laplaceK μ ν a) (Ioi 0) := by
  obtain ⟨g, hg, hgb⟩ := exists_laplaceK_dom h ha
  exact Integrable.mono' hg ((continuousOn_laplaceK μ ν a).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hgb a le_rfl t ht)

theorem differentiableOn_integral_laplaceK {μ ν : ℂ} (h : |ν.re| < μ.re) :
    DifferentiableOn ℂ (fun a => ∫ t in Ioi (0 : ℝ), laplaceK μ ν a t) {a | -1 < a.re} := by
  refine differentiableOn_integral_of_holo (F := fun a (t : ℝ) => laplaceK μ ν a t)
    (F' := fun a (t : ℝ) => -(t : ℂ) * laplaceK μ ν a t)
    (fun a _ => (continuousOn_laplaceK μ ν a).aestronglyMeasurable measurableSet_Ioi)
    (fun a _ => ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).continuousOn.mul
      (continuousOn_laplaceK μ ν a)).aestronglyMeasurable measurableSet_Ioi) ?_
  intro a₀ ha₀
  have ha₀' : -1 < a₀.re := ha₀
  set r := (a₀.re + 1) / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hre : ∀ a ∈ Metric.closedBall a₀ (2 * r), -1 + 2 * r ≤ a.re := fun a ha => by
    have h1 := (abs_le.1 (abs_re_le_norm (a - a₀))).1
    rw [mem_closedBall_iff_norm] at ha
    rw [sub_re] at h1
    linarith
  obtain ⟨g, hg, hgb⟩ := exists_laplaceK_dom h (A := -1 + 2 * r) (by linarith)
  refine ⟨r, hr0, fun a ha => ?_, g, hg, ?_, ?_⟩
  · have := hre a (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) ha)
    change -1 < a.re; linarith
  · filter_upwards with t a _
    have h1 : HasDerivAt (fun a : ℂ => cexp (-(a * t))) (cexp (-(a * t)) * -(t : ℂ)) a := by
      have : HasDerivAt (fun a : ℂ => -(a * (t : ℂ))) (-(t : ℂ)) a := by
        have h2 : HasDerivAt (fun a : ℂ => a * (t : ℂ)) (t : ℂ) a := by
          simpa using (hasDerivAt_id a).mul_const (t : ℂ)
        exact h2.neg
      exact this.cexp
    refine ((h1.const_mul ((t : ℂ) ^ (μ - 1))).mul_const (besselK ν t)).congr_deriv ?_
    rw [laplaceK]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht a ha
    exact hgb a (hre a ha) t ht

/-- The expansion at `a = 1`. -/
theorem integral_laplaceK_near_one {μ ν a : ℂ} (h : |ν.re| < μ.re) (ha : ‖1 - a‖ < 1) :
    ∫ t in Ioi (0 : ℝ), laplaceK μ ν a t = (√π : ℝ) * 2 ^ (-μ) * (Gamma (μ + ν) * Gamma (μ - ν)) *
      hypRegSeries (μ + ν) (μ - ν) (μ + 1 / 2) (1 / 2 - 1 / 2 * a) := by
  have h' := abs_lt.1 h
  set F : ℕ → ℝ → ℂ := fun k t => (1 - a) ^ k / k ! *
    ((t : ℂ) ^ ((μ + k) - 1) * cexp (-t) * besselK ν t) with hF
  have eF : ∀ t ∈ Ioi (0 : ℝ), ∀ k, F k t =
      ((1 - a) * t) ^ k / k ! * laplaceK μ ν 1 t := fun t ht k => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    simp only [hF]
    rw [show μ + (k : ℂ) - 1 = (μ - 1) + k by ring, cpow_add _ _ ht0, cpow_natCast, laplaceK, one_mul,
      mul_pow]
    ring
  have hlim : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun k => F k t) (laplaceK μ ν a t) := fun t ht => by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((1 - a) * t)).mul_right (laplaceK μ ν 1 t)
    rw [← Complex.exp_eq_exp_ℂ] at h1
    have e : cexp ((1 - a) * t) * laplaceK μ ν 1 t = laplaceK μ ν a t := by
      rw [laplaceK, laplaceK, show -(a * (t : ℂ)) = (1 - a) * t + -(1 * t) by ring, Complex.exp_add]
      ring
    rw [e] at h1
    exact h1.congr_fun fun k => eF t ht k
  have hnlim : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun k => ‖F k t‖)
      (Real.exp (‖1 - a‖ * t) * ‖laplaceK μ ν 1 t‖) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    refine ((hasSum_exp_real (‖1 - a‖ * t)).mul_right ‖laplaceK μ ν 1 t‖).congr_fun fun k => ?_
    rw [eF t ht k, norm_mul, norm_div, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg ht0.le,
      Complex.norm_natCast]
  have hH := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (f := laplaceK μ ν a) (fun k t => ‖F k t‖) (fun k => by
      refine (continuousOn_const.mul (((ws_continuousOn_cpow _).mul (by fun_prop)).mul
        (continuousOn_besselK_ofReal ν))).aestronglyMeasurable measurableSet_Ioi)
    (fun k => Eventually.of_forall fun t => le_rfl)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hnlim t ht).summable) (by
      have hi := (integrableOn_laplaceK (a := ((1 - ‖1 - a‖ : ℝ) : ℂ)) h (by
        rw [ofReal_re]; linarith)).norm
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [(hnlim t ht).tsum_eq, laplaceK, laplaceK, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp,
        norm_exp, neg_re, neg_re, re_ofReal_mul, one_mul, ofReal_re,
        show -((1 - ‖1 - a‖) * t) = ‖1 - a‖ * t + -t by ring, Real.exp_add]
      ring)
    (ae_restrict_of_forall_mem measurableSet_Ioi hlim)
  rw [← hH.tsum_eq, hypRegSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [hF]
  rw [integral_const_mul, integral_exp_neg_besselK (by simp; linarith), hypRegCoeff,
    show μ + (k : ℂ) + ν = μ + ν + k by ring, show μ + (k : ℂ) - ν = μ - ν + k by ring,
    Gamma_add_nat_eq_riseProd (by rw [add_re]; linarith), Gamma_add_nat_eq_riseProd (by rw [sub_re]; linarith),
    show μ + (k : ℂ) + 1 / 2 = μ + 1 / 2 + k by ring, neg_add, cpow_add _ _ two_ne_zero, cpow_neg 2 (k : ℂ),
    cpow_natCast, show 1 / 2 - 1 / 2 * a = (1 - a) * 2⁻¹ by ring, mul_pow, inv_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **10.43.22 before the powers are combined**, `|ℜν| < ℜμ`, `ℜa > −1`:
`∫₀^∞ t^{μ−1}e^{−at}K_ν(t)dt = (½π)^{1/2}Γ(μ−ν)Γ(μ+ν)(1+a)^{½−μ}𝐅(ν+½, ½−ν; μ+½; ½−½a)`. -/
theorem integral_laplace_besselK {μ ν a : ℂ} (h : |ν.re| < μ.re) (ha : -1 < a.re) :
    ∫ t in Ioi (0 : ℝ), laplaceK μ ν a t = (√(π / 2) : ℝ) * Gamma (μ - ν) * Gamma (μ + ν) *
      (1 + a) ^ (1 / 2 - μ) * hyp2F1Reg (ν + 1 / 2) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 - 1 / 2 * a) := by
  have hU : IsOpen {a : ℂ | -1 < a.re} := isOpen_lt continuous_const continuous_re
  have hsl : ∀ a ∈ {a : ℂ | -1 < a.re}, 1 + a ∈ slitPlane := fun a ha => by
    have ha' : -1 < a.re := ha
    rw [mem_slitPlane_iff]; left; rw [add_re, one_re]; linarith
  have hcut : ∀ a ∈ {a : ℂ | -1 < a.re}, 1 / 2 - 1 / 2 * a ∈ cutOne := fun a ha => by
    have ha' : -1 < a.re := ha
    change 1 - (1 / 2 - 1 / 2 * a) ∈ slitPlane
    rw [mem_slitPlane_iff]; left
    rw [show 1 - (1 / 2 - 1 / 2 * a) = ((1 / 2 : ℝ) : ℂ) * (1 + a) by push_cast; ring, re_ofReal_mul,
      add_re, one_re]
    linarith
  set RHS : ℂ → ℂ := fun a => (√(π / 2) : ℝ) * Gamma (μ - ν) * Gamma (μ + ν) *
      (1 + a) ^ (1 / 2 - μ) * hyp2F1Reg (ν + 1 / 2) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 - 1 / 2 * a) with hR
  have hd : DifferentiableOn ℂ RHS {a : ℂ | -1 < a.re} := by
    refine DifferentiableOn.mul (DifferentiableOn.const_mul (fun a ha => ?_) _)
      ((differentiableOn_hyp2F1Reg _ _ _).comp (by fun_prop) hcut)
    exact ((by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1 + a) a).cpow_const
      (hsl a ha)).differentiableWithinAt
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hypRegSeries_euler_near_zero (μ + ν) (μ - ν) (μ + 1 / 2)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := (1 : ℂ))
    ((differentiableOn_integral_laplaceK h).analyticOnNhd hU) (hd.analyticOnNhd hU)
    (convex_halfSpace_re_gt (-1)).isPreconnected (show (-1 : ℝ) < (1 : ℂ).re by norm_num) ?_ ha
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hρ0] with a ha
  rw [mem_ball_iff_norm, norm_sub_rev] at ha
  have hz : ‖1 / 2 - 1 / 2 * a‖ < ρ := by
    rw [show 1 / 2 - 1 / 2 * a = 1 / 2 * (1 - a) by ring, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith [norm_nonneg (1 - a)]
  simp only [hR]
  rw [integral_laplaceK_near_one h (by linarith), hρ _ hz, hyp2F1Reg_eq_series _ _ _ (by linarith),
    show μ + 1 / 2 - (μ + ν) - (μ - ν) = 1 / 2 - μ by ring,
    show μ + 1 / 2 - (μ + ν) = 1 / 2 - ν by ring, show μ + 1 / 2 - (μ - ν) = ν + 1 / 2 by ring,
    hypRegSeries_comm (1 / 2 - ν),
    show 1 - (1 / 2 - 1 / 2 * a) = ((1 / 2 : ℝ) : ℂ) * (1 + a) by push_cast; ring,
    ofReal_pos_mul_cpow (by norm_num)]
  have hc : ((√π : ℝ) : ℂ) * 2 ^ (-μ) * ((1 / 2 : ℝ) : ℂ) ^ (1 / 2 - μ) = (√(π / 2) : ℝ) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = 2⁻¹ by push_cast; ring, inv_cpow _ _ (by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
        exact Real.pi_pos.ne), ← cpow_neg, mul_assoc, ← cpow_add _ _ two_ne_zero,
      show -μ + -(1 / 2 - μ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow two_pos.le, ← ofReal_mul,
      Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
    rfl
  rw [← hc]; ring

/-! ### DLMF 10.43.22 -/

/-- **DLMF 10.43.22** (`ℜμ > |ℜν|`, `−1 < a < 1`): `∫₀^∞ t^{μ−1}e^{−at}K_ν(t)dt =
(½π)^{1/2}Γ(μ−ν)Γ(μ+ν)(1−a²)^{−½μ+¼}𝖯^{−μ+½}_{ν−½}(a)`. -/
theorem dlmf_10_43_22 {μ ν : ℂ} (h : |ν.re| < μ.re) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t =
      (√(π / 2) : ℝ) * Gamma (μ - ν) * Gamma (μ + ν) * ((1 - a ^ 2 : ℝ) : ℂ) ^ (-(1 / 2) * μ + 1 / 4) *
        ferrersP (-μ + 1 / 2) (ν - 1 / 2) a := by
  have ha : -1 < (a : ℂ).re := by simpa using h1
  refine ⟨integrableOn_laplaceK h ha, (integral_laplace_besselK h ha).trans ?_⟩
  have p1 : 0 < 1 + a := by linarith
  have p2 : 0 < 1 - a := by linarith
  have hz : ‖1 / 2 - 1 / 2 * (a : ℂ)‖ < 1 := by
    rw [show 1 / 2 - 1 / 2 * (a : ℂ) = ((1 / 2 - 1 / 2 * a : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hpow : (1 + (a : ℂ)) ^ (1 / 2 - μ) = ((1 - a ^ 2 : ℝ) : ℂ) ^ (-(1 / 2) * μ + 1 / 4) *
      (((1 + a) / (1 - a) : ℝ) : ℂ) ^ ((-μ + 1 / 2) / 2) := by
    rw [show (-μ + 1 / 2) / 2 = -(1 / 2) * μ + 1 / 4 by ring, ← mul_cpow_ofReal_nonneg (by nlinarith)
      (by positivity), ← ofReal_mul, show (1 - a ^ 2) * ((1 + a) / (1 - a)) = (1 + a) ^ 2 by
        field_simp; ring, ofReal_pow, sq_cpow (by rw [ofReal_re]; exact p1), ofReal_add, ofReal_one]
    congr 1; ring
  rw [hyp2F1Reg_eq_series _ _ _ hz, ferrersP, hpow, show ν - 1 / 2 + 1 = ν + 1 / 2 by ring,
    show -(ν - 1 / 2) = 1 / 2 - ν by ring, show 1 - (-μ + 1 / 2) = μ + 1 / 2 by ring,
    show ((1 / 2 - 1 / 2 * a : ℝ) : ℂ) = 1 / 2 - 1 / 2 * (a : ℂ) by push_cast; ring]
  ring

/-- **DLMF 14.3.6** (definition), for complex argument (§14.21(i)): the associated Legendre function of the
first kind, `P^μ_ν(z) = ((z+1)/(z−1))^{μ/2}𝐅(ν+1, −ν; 1−μ; ½ − ½z)`, principal branch, cut `(−∞, 1]`. -/
noncomputable def assocLegendreP (μ ν z : ℂ) : ℂ :=
  ((z + 1) / (z - 1)) ^ (μ / 2) * hyp2F1Reg (ν + 1) (-ν) (1 - μ) (1 / 2 - 1 / 2 * z)

theorem add_one_mem_slitPlane_of_sub {a : ℂ} (ha : a - 1 ∈ slitPlane) : a + 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at ha ⊢
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero] at ha ⊢
  rcases ha with h | h
  · left; linarith
  · right; exact h

/-- `((a+1)/(a−1))^e = (a+1)^e/(a−1)^e` off `(−∞, 1]`. -/
theorem div_cpow_legendre {a : ℂ} (ha : a - 1 ∈ slitPlane) (e : ℂ) :
    ((a + 1) / (a - 1)) ^ e = (a + 1) ^ e / (a - 1) ^ e := by
  have h2 := add_one_mem_slitPlane_of_sub ha
  have n1 := slitPlane_arg_ne_pi ha
  have i1 : (a - 1).im = a.im := by simp
  have i2 : (a + 1).im = a.im := by simp
  have hπ := Real.pi_pos
  have harg : (a + 1).arg + ((a - 1)⁻¹).arg ∈ Ioc (-π) π := by
    rw [arg_inv, ite_eq_right n1]
    have b1 := arg_mem_Ioc (a - 1)
    have b2 := arg_mem_Ioc (a + 1)
    rcases le_or_gt 0 a.im with h | h
    · have c1 := arg_nonneg_iff.2 (i1.symm ▸ h)
      have c2 := arg_nonneg_iff.2 (i2.symm ▸ h)
      have c3 := lt_of_le_of_ne b1.2 n1
      constructor <;> linarith [b2.2]
    · have c1 := arg_neg_iff.2 (i1.symm ▸ h)
      have c2 := arg_neg_iff.2 (i2.symm ▸ h)
      constructor <;> linarith [b1.1, b2.1]
  rw [div_eq_mul_inv, mul_cpow harg, inv_cpow _ _ n1, div_eq_mul_inv]

/-- `(a² − 1)^e = (a − 1)^e(a + 1)^e` for `ℜa > 0`, `a ∉ (0, 1]`. -/
theorem sq_sub_one_cpow {a : ℂ} (hr : 0 < a.re) (ha : a - 1 ∈ slitPlane) (e : ℂ) :
    (a ^ 2 - 1) ^ e = (a - 1) ^ e * (a + 1) ^ e := by
  have i1 : (a - 1).im = a.im := by simp
  have i2 : (a + 1).im = a.im := by simp
  have hπ := Real.pi_pos
  have b1 := arg_mem_Ioc (a - 1)
  have b2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp; linarith : 0 < (a + 1).re)))
  have hu : 0 < ‖a - 1‖ := norm_pos_iff.2 (slitPlane_ne_zero ha)
  have hv : 0 < ‖a + 1‖ := norm_pos_iff.2 (slitPlane_ne_zero (add_one_mem_slitPlane_of_sub ha))
  have hs : ‖a - 1‖ * ‖a + 1‖ * Real.sin ((a - 1).arg + (a + 1).arg) = 2 * a.re * a.im := by
    rw [Real.sin_add]
    have s1 := norm_mul_sin_arg (a - 1)
    have s2 := norm_mul_sin_arg (a + 1)
    have c1 := norm_mul_cos_arg (a - 1)
    have c2 := norm_mul_cos_arg (a + 1)
    calc _ = ‖a - 1‖ * Real.sin (a - 1).arg * (‖a + 1‖ * Real.cos (a + 1).arg) +
          ‖a - 1‖ * Real.cos (a - 1).arg * (‖a + 1‖ * Real.sin (a + 1).arg) := by ring
      _ = _ := by rw [s1, s2, c1, c2, i1, i2]; simp; ring
  have harg : (a - 1).arg + (a + 1).arg ∈ Ioc (-π) π := by
    rcases lt_trichotomy a.im 0 with h | h | h
    · have c1 := arg_neg_iff.2 (i1.symm ▸ h)
      have c2 := arg_neg_iff.2 (i2.symm ▸ h)
      refine ⟨?_, by linarith⟩
      by_contra hc
      have h3 : 0 ≤ Real.sin ((a - 1).arg + (a + 1).arg) := by
        rw [← Real.sin_add_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [b1.1]) (by linarith)
      have h4 : 0 ≤ ‖a - 1‖ * ‖a + 1‖ * Real.sin ((a - 1).arg + (a + 1).arg) := by positivity
      nlinarith
    · have h5 : 0 < (a - 1).re := by
        rw [mem_slitPlane_iff, i1, h] at ha; simpa using ha
      have c1 : (a - 1).arg = 0 := arg_eq_zero_iff.2 ⟨h5.le, by rw [i1, h]⟩
      rw [c1]; constructor <;> linarith
    · have c1 := arg_nonneg_iff.2 (i1.symm ▸ h.le)
      have c2 := arg_nonneg_iff.2 (i2.symm ▸ h.le)
      refine ⟨by linarith, ?_⟩
      by_contra hc
      have h3 : 0 ≤ -Real.sin ((a - 1).arg + (a + 1).arg) := by
        rw [← Real.sin_sub_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [b1.2])
      have h4 : 0 ≤ ‖a - 1‖ * ‖a + 1‖ * -Real.sin ((a - 1).arg + (a + 1).arg) := by positivity
      nlinarith
  rw [← mul_cpow harg]; congr 1; ring

/-- **DLMF 10.43.22**, second form, for `ℜa > −1`, `a ∉ (−1, 1]`, with `(a² − 1)^{−½μ+¼}` read as
`(a − 1)^{−½μ+¼}(a + 1)^{−½μ+¼}`. DLMF's range is `ℜa ≥ 0`. -/
theorem dlmf_10_43_22_legendre_split {μ ν a : ℂ} (h : |ν.re| < μ.re) (ha : -1 < a.re)
    (hc : a - 1 ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t =
      (√(π / 2) : ℝ) * Gamma (μ - ν) * Gamma (μ + ν) *
        ((a - 1) ^ (-(1 / 2) * μ + 1 / 4) * (a + 1) ^ (-(1 / 2) * μ + 1 / 4)) *
          assocLegendreP (-μ + 1 / 2) (ν - 1 / 2) a := by
  refine ⟨integrableOn_laplaceK h ha, (integral_laplace_besselK h ha).trans ?_⟩
  have n1 : (a - 1) ^ (-(1 / 2) * μ + 1 / 4) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hc))
  have hpow : (1 + a) ^ (1 / 2 - μ) =
      (a + 1) ^ (-(1 / 2) * μ + 1 / 4) * (a + 1) ^ (-(1 / 2) * μ + 1 / 4) := by
    rw [← cpow_add _ _ (slitPlane_ne_zero (add_one_mem_slitPlane_of_sub hc)), add_comm 1 a]; congr 1; ring
  rw [assocLegendreP, show (-μ + 1 / 2) / 2 = -(1 / 2) * μ + 1 / 4 by ring, div_cpow_legendre hc, hpow,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show -(ν - 1 / 2) = 1 / 2 - ν by ring,
    show 1 - (-μ + 1 / 2) = μ + 1 / 2 by ring]
  generalize (a - 1) ^ (-(1 / 2) * μ + 1 / 4) = X at n1 ⊢
  field_simp

/-- **DLMF 10.43.22**, second form (`ℜμ > |ℜν|`, `ℜa > 0`, `a ∉ (0, 1]`, principal values):
`∫₀^∞ t^{μ−1}e^{−at}K_ν(t)dt = (½π)^{1/2}Γ(μ−ν)Γ(μ+ν)(a²−1)^{−½μ+¼}P^{−μ+½}_{ν−½}(a)`. -/
theorem dlmf_10_43_22_legendre {μ ν a : ℂ} (h : |ν.re| < μ.re) (ha : 0 < a.re)
    (hc : a - 1 ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselK ν t =
      (√(π / 2) : ℝ) * Gamma (μ - ν) * Gamma (μ + ν) * (a ^ 2 - 1) ^ (-(1 / 2) * μ + 1 / 4) *
        assocLegendreP (-μ + 1 / 2) (ν - 1 / 2) a := by
  rw [sq_sub_one_cpow ha hc]
  exact dlmf_10_43_22_legendre_split h (by linarith) hc

end Azurite.DLMF
