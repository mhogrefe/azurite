/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransSector
public import Azurite.Texts.DLMF.Chapter10.Section19TransPL
public import Azurite.Texts.DLMF.Chapter10.Section9Sommerfeld

@[expose] public section

/-!
# 10.19.9 in the band `3π/8 ≤ ph ν ≤ 5π/8`

`f(L) = (H⁽¹⁾_ν(ν + aν^{1/3}) − T(L)) e^{(2n+1)L/3}`, `ν = e^L`, is holomorphic on the half-strip
(10.9.10: `H⁽¹⁾` is an integral holomorphic in `L` while `ℑ(ν + aν^{1/3}) > 0`,
`differentiableAt_hankelL`), grows at most like `exp(B e^{ℜL})` (`norm_hankelH1_band_le`), and is
bounded on the edges `ℑL = 3π/8`, `5π/8` by `transH1L_principal`, `transH1L_upper` (`δ = π/8`);
Phragmén–Lindelöf on the half-strip gives the bound inside (`transH1L_band`).
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace Azurite.DLMF

/-! ### The principal picture in the band -/

theorem abs_arg_le_pi_div_four {z : ℂ} (hre : 0 < z.re) (him : |z.im| ≤ z.re) :
    |arg z| ≤ π / 4 := by
  rw [arg_of_re_nonneg hre.le]
  have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hq : |z.im / ‖z‖| ≤ √2 / 2 := by
    refine (Real.abs_le_sqrt (y := (√2 / 2) ^ 2) ?_).trans (by rw [Real.sqrt_sq (by positivity)])
    rw [div_pow (√2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [div_pow, div_le_iff₀ (by positivity), h2]
    nlinarith [sq_abs z.im, abs_nonneg z.im]
  have hs : Real.arcsin (√2 / 2) = π / 4 := by
    rw [← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [abs_le] at hq ⊢
  constructor
  · have := Real.arcsin_le_arcsin hq.1; rwa [Real.arcsin_neg, hs] at this
  · have := Real.arcsin_le_arcsin hq.2; rwa [hs] at this

/-- On `|ℑL| ≤ 5π/8` with `|ae^{−2L/3}| ≤ ¼`: `w = log(e^L + ae^{L/3})` (principal). -/
theorem transW_band {L a : ℂ} (hL : |L.im| ≤ 5 * π / 8) (ha : ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 4) :
    transW L a = log (cexp L + a * cexp (L / 3)) ∧ cexp L + a * cexp (L / 3) ≠ 0 := by
  set u := a * cexp (-(2 * L / 3))
  have hre : 3 / 4 ≤ (1 + u).re := by
    have := Complex.abs_re_le_norm u
    rw [add_re, one_re]; linarith [neg_abs_le u.re]
  have him : |(1 + u).im| ≤ (1 + u).re := by
    rw [add_im, one_im, zero_add]; linarith [Complex.abs_im_le_norm u]
  have h1u : 1 + u ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
  have harg := abs_arg_le_pi_div_four (by linarith) him
  refine ⟨?_, by rw [← cexp_transW h1u]; exact Complex.exp_ne_zero _⟩
  rw [← cexp_transW h1u, Complex.log_exp]
  · rw [transW, add_im, log_im]
    have h := neg_abs_le (arg (1 + u)); have h' := neg_abs_le L.im
    simp only [u] at h harg; linarith [Real.pi_pos]
  · rw [transW, add_im, log_im]
    have h := le_abs_self (arg (1 + u)); have h' := le_abs_self L.im
    simp only [u] at h harg; linarith [Real.pi_pos]

/-! ### Holomorphy of the 10.9.10 integral in a parameter -/

/-- `L ↦ ∫ e^{iX(L) cosh t − N(L)t} dt` is holomorphic where `ℑX(L) > 0`. -/
theorem differentiableAt_hankelL {X N X' N' : ℂ → ℂ} (hX : ∀ L, HasDerivAt X (X' L) L)
    (hN : ∀ L, HasDerivAt N (N' L) L) (hX'c : Continuous X') (hN'c : Continuous N') {L₀ : ℂ}
    (h0 : 0 < (X L₀).im) :
    DifferentiableAt ℂ (fun L => ∫ t : ℝ, cexp (I * X L * Real.cosh t - N L * t)) L₀ := by
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun L => (hX L).continuousAt
  have hNc : Continuous N := continuous_iff_continuousAt.2 fun L => (hN L).continuousAt
  set ε := (X L₀).im / 2
  have hε : 0 < ε := by positivity
  set K := |(N L₀).re| + 1
  set K₁ := ‖X' L₀‖ + 1
  set K₂ := ‖N' L₀‖ + 1
  have hev : ∀ᶠ L in 𝓝 L₀, ε < (X L).im ∧ |(N L).re| < K ∧ ‖X' L‖ < K₁ ∧ ‖N' L‖ < K₂ := by
    refine (((continuous_im.comp hXc).continuousAt.eventually (lt_mem_nhds (by simp only [Function.comp_apply, ε]; linarith))).and
      (((continuous_abs.comp (continuous_re.comp hNc)).continuousAt.eventually
        (gt_mem_nhds (by simp [K]))).and
      (((continuous_norm.comp hX'c).continuousAt.eventually (gt_mem_nhds (by simp [K₁]))).and
        ((continuous_norm.comp hN'c).continuousAt.eventually (gt_mem_nhds (by simp [K₂]))))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun L t => cexp (I * X L * Real.cosh t - N L * t))
    (F' := fun L t => (I * X' L * Real.cosh t - N' L * t) * cexp (I * X L * Real.cosh t - N L * t))
    (bound := fun t => (K₁ + K₂) * Real.exp ((K + 1) * |t| - ε * Real.sinh |t|))
    (Metric.ball_mem_nhds L₀ hr)
    (Eventually.of_forall fun L => (by fun_prop : Continuous fun t : ℝ =>
      cexp (I * X L * Real.cosh t - N L * t)).aestronglyMeasurable)
    (integrable_hankel (N L₀) h0)
    ((by fun_prop : Continuous fun t : ℝ =>
      (I * X' L₀ * Real.cosh t - N' L₀ * t) * cexp (I * X L₀ * Real.cosh t - N L₀ * t)).aestronglyMeasurable)
    (Eventually.of_forall fun t L hL => by
      obtain ⟨h1, h2, h3, h4⟩ := hball L hL
      have hb := norm_cexp_hankel_le (X L) (N L) h1.le hε.le t
      have hb' : Real.exp (|(N L).re| * |t| - ε * Real.sinh |t|) ≤
          Real.exp (K * |t| - ε * Real.sinh |t|) := by
        gcongr
      have hc : Real.cosh t ≤ Real.exp |t| := by
        rw [← Real.cosh_abs, Real.cosh_eq]
        linarith [Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith [abs_nonneg t])]
      have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
      have hpre : ‖I * X' L * Real.cosh t - N' L * t‖ ≤ (K₁ + K₂) * Real.exp |t| := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
        nlinarith [norm_nonneg (X' L), norm_nonneg (N' L), Real.cosh_pos t, abs_nonneg t,
          mul_le_mul h3.le hc (Real.cosh_pos t).le (by positivity),
          mul_le_mul h4.le ht (abs_nonneg t) (by positivity)]
      rw [norm_mul]
      calc ‖I * X' L * Real.cosh t - N' L * t‖ * ‖cexp (I * X L * Real.cosh t - N L * t)‖
          ≤ ((K₁ + K₂) * Real.exp |t|) * Real.exp (K * |t| - ε * Real.sinh |t|) :=
            mul_le_mul hpre (hb.trans hb') (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf)
    ((integrable_exp_abs_sub_sinh_abs (K + 1) hε).const_mul _)
    (Eventually.of_forall fun t L _ => by
      have h1 : HasDerivAt (fun L => I * X L * (Real.cosh t : ℂ) - N L * t)
          (I * X' L * Real.cosh t - N' L * t) L :=
        (((hX L).const_mul I).mul_const _).sub ((hN L).mul_const _)
      exact h1.cexp.congr_deriv (by ring))
  exact hd.2.differentiableAt

/-! ### Growth -/

theorem abs_sub_half_sinh_le (t : ℝ) : |t| - Real.sinh |t| / 2 ≤ 1 := by
  have h := sinh_ge_cubic (abs_nonneg t)
  nlinarith [abs_nonneg t, sq_nonneg (|t| - 1), mul_nonneg (abs_nonneg t) (sq_nonneg (|t| - 1))]

/-- `|H⁽¹⁾_ν(z)| ≤ I₀/π · e^{(π/2 + 2)|ν|}` when `|ν| ≥ 1` and `ℑz ≥ |ν|/2`. -/
theorem norm_hankelH1_band_le {ν z : ℂ} (hr : 1 ≤ ‖ν‖) (hz : ‖ν‖ / 2 ≤ z.im) :
    ‖hankelH1 ν z‖ ≤ (∫ t : ℝ, Real.exp (1 * |t| - 1 / 2 * Real.sinh |t|)) / π *
      Real.exp ((π / 2 + 2) * ‖ν‖) := by
  set r := ‖ν‖
  have hzim : 0 < z.im := by linarith
  have hI0 := integrable_exp_abs_sub_sinh_abs 1 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [dlmf_10_9_10 ν hzim, norm_mul, norm_div, Complex.norm_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  have hpt : ∀ t : ℝ, ‖cexp (I * z * Real.cosh t - ν * t)‖ ≤
      Real.exp (2 * r) * Real.exp (1 * |t| - 1 / 2 * Real.sinh |t|) := fun t => by
    refine (norm_cexp_hankel_le z ν hz (by positivity) t).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : |ν.re| ≤ r := Complex.abs_re_le_norm ν
    have h2 := abs_sub_half_sinh_le t
    have h3 : 0 ≤ Real.sinh |t| := Real.sinh_nonneg_iff.2 (abs_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg t), abs_nonneg t,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ r - 1 by linarith)]
  have hint := norm_integral_le_of_norm_le (hI0.const_mul (Real.exp (2 * r)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hint
  have hre : (-(ν * π * I / 2)).re ≤ π / 2 * r := by
    have : (-(ν * π * I / 2)).re = π / 2 * ν.im := by simp; ring
    rw [this]; gcongr; exact (le_abs_self _).trans (Complex.abs_im_le_norm ν)
  calc Real.exp (-(ν * π * I / 2)).re / π * ‖∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t)‖
      ≤ Real.exp (π / 2 * r) / π * (Real.exp (2 * r) *
          ∫ t : ℝ, Real.exp (1 * |t| - 1 / 2 * Real.sinh |t|)) := by
        gcongr
    _ = _ := by rw [show (π / 2 + 2) * r = π / 2 * r + 2 * r by ring, Real.exp_add]; ring

theorem norm_div_cexp_le (x w : ℂ) (hw : 0 ≤ w.re) : ‖x / cexp w‖ ≤ ‖x‖ := by
  rw [norm_div, Complex.norm_exp]
  exact div_le_self (norm_nonneg _) (Real.one_le_exp hw)

/-- `T(L)` is bounded on `ℜL ≥ 0`. -/
theorem norm_transT1_le (a : ℂ) (n : ℕ) :
    ∃ T₀ : ℝ, ∀ L : ℂ, 0 ≤ L.re → ‖transT1 L a n‖ ≤ T₀ := by
  set c₁ := ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3))
  set c₂ := ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3)
  set A := airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  set D := airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)
  refine ⟨‖c₁‖ * ‖A‖ * ∑ k ∈ Finset.range n, ‖tlEval (transPq k) a‖ +
    ‖c₂‖ * ‖D‖ * ∑ k ∈ Finset.range n, ‖tlEval (transQq k) a‖, fun L hL => ?_⟩
  have hS : ∀ q : ℕ → QPoly, ‖∑ k ∈ Finset.range n, tlEval (q k) a / cexp (2 * k * L / 3)‖ ≤
      ∑ k ∈ Finset.range n, ‖tlEval (q k) a‖ := fun q =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_div_cexp_le _ _ (by
      rw [show (2 * (k : ℂ) * L / 3) = ((2 * k / 3 : ℝ) : ℂ) * L by push_cast; ring,
        re_ofReal_mul]; positivity))
  unfold transT1
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul]
    gcongr
    · exact norm_div_cexp_le _ _ (by simp; positivity)
    · exact hS _
  · rw [norm_mul, norm_mul]
    gcongr
    · exact norm_div_cexp_le _ _ hL
    · exact hS _

/-! ### The band -/

theorem sin_ge_of_band {y : ℝ} (h1 : π / 4 ≤ y) (h2 : y ≤ 3 * π / 4) : 7 / 10 ≤ Real.sin y := by
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs]
  have h : Real.cos (π / 4) ≤ Real.cos |y - π / 2| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [Real.cos_pi_div_four] at h
  have : (14 : ℝ) / 10 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- The size facts on the band: `|ae^{−2L/3}| ≤ ¼`, `ℑ(ν + aν^{1/3}) ≥ |ν|/2`, `|ν| ≥ 1`. -/
theorem band_facts (a : ℂ) {L : ℂ} (hL1 : π / 4 ≤ L.im) (hL2 : L.im ≤ 3 * π / 4)
    (hm : max 1 (5 * ‖a‖) ≤ ‖cexp (L / 3)‖) :
    ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 4 ∧ ‖cexp L‖ / 2 ≤ (cexp L + a * cexp (L / 3)).im ∧
      1 ≤ ‖cexp L‖ := by
  set m := ‖cexp (L / 3)‖
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hma : 5 * ‖a‖ ≤ m := (le_max_right _ _).trans hm
  have hm0 : 0 < m := by linarith
  have hr : ‖cexp L‖ = m ^ 3 := (norm_cexp_div_three L).symm
  have hm3 : m ≤ m ^ 3 := le_self_pow₀ hm1 (by norm_num)
  have hm2 : m ≤ m ^ 2 := le_self_pow₀ hm1 (by norm_num)
  refine ⟨?_, ?_, by rw [hr]; nlinarith⟩
  · rw [norm_mul, norm_cexp_neg_two_thirds]
    have hi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    have hi2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one (inv_nonneg.2 hm0.le) hi two_ne_zero
    have : ‖a‖ * m⁻¹ ≤ 1 / 5 := by rw [← div_eq_mul_inv, div_le_iff₀ hm0]; linarith
    nlinarith [norm_nonneg a]
  · have hs := sin_ge_of_band hL1 hL2
    have h1 : (cexp L).im = ‖cexp L‖ * Real.sin L.im := by
      rw [Complex.exp_im, Complex.norm_exp]
    have h2 : -(‖a‖ * m) ≤ (a * cexp (L / 3)).im := by
      have := Complex.abs_im_le_norm (a * cexp (L / 3))
      rw [norm_mul] at this; linarith [neg_abs_le (a * cexp (L / 3)).im]
    have h3 : ‖a‖ * m ≤ m ^ 3 / 5 := by nlinarith [norm_nonneg a]
    rw [add_im, h1, hr]
    nlinarith

/-- **10.19.9 (`H⁽¹⁾`) in the band `3π/8 ≤ ph ν ≤ 5π/8`** on the log surface (Phragmén–Lindelöf
between the principal and the upper sectors). -/
theorem transH1L_band (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 → R ≤ ‖cexp L‖ →
      ‖hankelH1L (cexp L) (transW L a) - transT1 L a n‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, R₁, h₁⟩ := transH1L_principal (δ := π / 8) (by positivity) (by linarith) a n
  obtain ⟨C₂, R₂, h₂⟩ := transH1L_upper (δ := π / 8) (by positivity) (by linarith) a n
  obtain ⟨T₀, hT₀⟩ := norm_transT1_le a n
  set m0 := max 1 (5 * ‖a‖)
  set R := max (max R₁ R₂) (m0 ^ 3)
  have hR1 : 1 ≤ R := le_trans (one_le_pow₀ (le_max_left _ _)) (le_max_right _ _)
  set ℓ := Real.log R
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hR1
  set s : ℝ := (2 * n + 1) / 3
  have hs0 : 0 ≤ s := by positivity
  set X : ℂ → ℂ := fun L => cexp L + a * cexp (L / 3)
  set f : ℂ → ℂ := fun L => (hankelH1 (cexp L) (X L) - transT1 L a n) * cexp (s * L)
  have hRL : ∀ L : ℂ, ℓ ≤ L.re → R ≤ ‖cexp L‖ := fun L hL => by
    rw [Complex.norm_exp]
    calc R = Real.exp ℓ := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp L.re := Real.exp_le_exp.2 hL
  have hfacts : ∀ L : ℂ, ℓ ≤ L.re → π / 4 ≤ L.im → L.im ≤ 3 * π / 4 →
      ‖a * cexp (-(2 * L / 3))‖ ≤ 1 / 4 ∧ ‖cexp L‖ / 2 ≤ (X L).im ∧ 1 ≤ ‖cexp L‖ := by
    intro L hL h1 h2
    have hm : m0 ≤ ‖cexp (L / 3)‖ := by
      by_contra hc; push Not at hc
      have := pow_lt_pow_left₀ hc (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)
      rw [norm_cexp_div_three] at this
      linarith [le_max_right (max R₁ R₂) (m0 ^ 3), hRL L hL]
    exact band_facts a h1 h2 hm
  have hbridge : ∀ L : ℂ, ℓ ≤ L.re → 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 →
      hankelH1L (cexp L) (transW L a) = hankelH1 (cexp L) (X L) := by
    intro L hL h1 h2
    obtain ⟨hsz, -, -⟩ := hfacts L hL (by linarith) (by linarith)
    obtain ⟨hw, hz⟩ := transW_band (abs_le.2 ⟨by linarith, by linarith⟩) hsz
    rw [hw, hankelH1L_log _ hz]
  have hwt : ∀ L : ℂ, ‖cexp (s * L)‖ * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) = 1 := fun L => by
    rw [Complex.norm_exp, Complex.norm_exp, re_ofReal_mul, ← Real.exp_mul, ← Real.exp_add,
      show s * L.re + L.re * (-(2 * n + 1 : ℝ) / 3) = 0 by simp only [s]; ring, Real.exp_zero]
  -- holomorphy
  have hXd : ∀ L, HasDerivAt X (cexp L + a * (cexp (L / 3) * (1 / 3))) L := fun L =>
    (Complex.hasDerivAt_exp L).add ((((hasDerivAt_id L).div_const 3).cexp).const_mul a)
  have hdiff : ∀ L : ℂ, ℓ ≤ L.re → π / 4 ≤ L.im → L.im ≤ 3 * π / 4 → DifferentiableAt ℂ f L := by
    intro L hL h1 h2
    obtain ⟨-, hXL, hr1⟩ := hfacts L hL h1 h2
    have hXpos : 0 < (X L).im := by linarith
    have hG := differentiableAt_hankelL hXd (fun L => Complex.hasDerivAt_exp L)
      (by fun_prop) Complex.continuous_exp hXpos
    have hXc : Continuous X := by fun_prop
    have hev : (fun L' => hankelH1 (cexp L') (X L')) =ᶠ[𝓝 L] fun L' =>
        cexp (-(cexp L' * π * I / 2)) / (π * I) *
          ∫ t : ℝ, cexp (I * X L' * Real.cosh t - cexp L' * t) := by
      have hopen : ∀ᶠ L' in 𝓝 L, 0 < (X L').im :=
        (continuous_im.comp hXc).continuousAt.eventually (lt_mem_nhds hXpos)
      filter_upwards [hopen] with L' hL'
      exact dlmf_10_9_10 (cexp L') hL'
    have hH : DifferentiableAt ℂ (fun L' => hankelH1 (cexp L') (X L')) L :=
      (((by fun_prop : DifferentiableAt ℂ (fun L' => cexp (-(cexp L' * π * I / 2))) L).div_const
        (π * I)).mul hG).congr_of_eventuallyEq hev
    have hT : DifferentiableAt ℂ (fun L => transT1 L a n) L := by
      unfold transT1
      fun_prop (disch := exact Complex.exp_ne_zero _)
    exact (hH.sub hT).mul (by fun_prop)
  have hab : (3 * π / 8 : ℝ) ≠ 5 * π / 8 := by intro h; linarith
  have hdcc : DiffContOnCl ℂ f (Ioi ℓ ×ℂ Ioo (3 * π / 8) (5 * π / 8)) := by
    refine DifferentiableOn.diffContOnCl fun L hL => ?_
    rw [closure_reProdIm, closure_Ioi, closure_Ioo hab] at hL
    exact (hdiff L hL.1 (by linarith [hL.2.1]) (by linarith [hL.2.2])).differentiableWithinAt
  -- growth
  set I₀ := ∫ t : ℝ, Real.exp (1 * |t| - 1 / 2 * Real.sinh |t|)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun t => (Real.exp_pos _).le
  have hgrowth : ∀ L : ℂ, ℓ < L.re → 3 * π / 8 < L.im → L.im < 5 * π / 8 →
      ‖f L‖ ≤ (I₀ / π + |T₀|) * Real.exp ((π / 2 + 2 + s) * Real.exp L.re) := by
    intro L hL h1 h2
    obtain ⟨-, hXL, hr1⟩ := hfacts L hL.le (by linarith) (by linarith)
    have hH := norm_hankelH1_band_le hr1 hXL
    rw [Complex.norm_exp] at hH
    have hT := (hT₀ L (by linarith)).trans (le_abs_self T₀)
    have he1 : 1 ≤ Real.exp ((π / 2 + 2) * Real.exp L.re) := Real.one_le_exp (by positivity)
    have hw : ‖cexp (s * L)‖ ≤ Real.exp (s * Real.exp L.re) := by
      rw [Complex.norm_exp, re_ofReal_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp L.re]) hs0)
    simp only [f]
    rw [norm_mul]
    calc ‖hankelH1 (cexp L) (X L) - transT1 L a n‖ * ‖cexp (s * L)‖
        ≤ ((I₀ / π + |T₀|) * Real.exp ((π / 2 + 2) * Real.exp L.re)) *
            Real.exp (s * Real.exp L.re) := by
          refine mul_le_mul ((norm_sub_le _ _).trans ?_) hw (norm_nonneg _) (by positivity)
          have : 0 ≤ I₀ / π := by positivity
          nlinarith [abs_nonneg T₀]
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  -- the edges
  have hfH : ∀ L : ℂ, ℓ ≤ L.re → 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 →
      ‖f L‖ = ‖hankelH1L (cexp L) (transW L a) - transT1 L a n‖ * ‖cexp (s * L)‖ := by
    intro L hL h1 h2; simp only [f]; rw [norm_mul, hbridge L hL h1 h2]
  set K := (fun y : ℝ => (ℓ : ℂ) + y * I) '' Icc (3 * π / 8) (5 * π / 8)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hfK : ContinuousOn f K := fun L hL => by
    obtain ⟨y, hy, rfl⟩ := hL
    exact (hdiff _ (by simp) (by simp; linarith [hy.1]) (by simp; linarith [hy.2])).continuousAt
      |>.continuousWithinAt
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn hfK
  set C := max C₁ (max C₂ C₃)
  have hbd : ∀ L : ℂ, ℓ ≤ L.re → 3 * π / 8 ≤ L.im → L.im ≤ 5 * π / 8 →
      (L.re = ℓ ∨ L.im = 3 * π / 8 ∨ L.im = 5 * π / 8) → ‖f L‖ ≤ C := by
    intro L hL h1 h2 hcase
    rcases hcase with he | he | he
    · refine (hC₃ L ⟨L.im, ⟨h1, h2⟩, ?_⟩).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      apply Complex.ext <;> simp [he]
    · have e := h₁ L (by rw [he, abs_of_pos (by positivity)]; linarith)
        ((le_max_left _ _).trans ((le_max_left _ _).trans (hRL L hL)))
      rw [hfH L hL h1 h2]
      calc _ ≤ C₁ * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) * ‖cexp (s * L)‖ :=
            mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = C₁ := by rw [mul_assoc, mul_comm (‖cexp L‖ ^ _), hwt, mul_one]
        _ ≤ C := le_max_left _ _
    · have e := h₂ L (by rw [he]; linarith) (by rw [he]; linarith)
        ((le_max_right _ _).trans ((le_max_left _ _).trans (hRL L hL)))
      rw [hfH L hL h1 h2]
      calc _ ≤ C₂ * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) * ‖cexp (s * L)‖ :=
            mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = C₂ := by rw [mul_assoc, mul_comm (‖cexp L‖ ^ _), hwt, mul_one]
        _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C, R, fun L h1 h2 hR => ?_⟩
  have hL : ℓ ≤ L.re := by
    rw [Real.log_le_iff_le_exp (by linarith)]; rwa [Complex.norm_exp] at hR
  have hPL := halfStrip_phragmenLindelof (f := f) (by linarith) (by linarith) hdcc hgrowth hbd
    hL h1 h2
  rw [hfH L hL h1 h2] at hPL
  have hpos : 0 < ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) _
  calc _ = ‖hankelH1L (cexp L) (transW L a) - transT1 L a n‖ * ‖cexp (s * L)‖ *
        ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by rw [mul_assoc, hwt, mul_one]
    _ ≤ C * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hPL hpos.le

/-! ### The full sector -/

/-- **DLMF 10.19.9 (`H⁽¹⁾`), `−½π + δ ≤ ph ν ≤ 3π/2 − δ`**, on the log surface: with `ν = e^L`,
`ν^{1/3} = e^{L/3}`, `ν^{2k/3} = e^{2kL/3}` and `ν + aν^{1/3} = e^{w}`, `w = L + log(1 + ae^{−2L/3})`
(`transW`),
`H⁽¹⁾_ν(ν + aν^{1/3}) = (2^{4/3}e^{−πi/3}/ν^{1/3}) Ai(e^{−πi/3}2^{1/3}a) ∑_{k<n} P_k(a)/ν^{2k/3}
  + (2^{5/3}e^{πi/3}/ν) Ai′(e^{−πi/3}2^{1/3}a) ∑_{k<n} Q_k(a)/ν^{2k/3} + O(|ν|^{−(2n+1)/3})`,
uniformly in the sector. -/
theorem dlmf_10_19_9_H1 {δ : ℝ} (hδ0 : 0 < δ) (_hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, -(π / 2) + δ ≤ L.im → L.im ≤ 3 * π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankelH1L (cexp L) (transW L a) -
          (((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / cexp (L / 3) *
              airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a / cexp (2 * k * L / 3) +
            ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / cexp L *
              airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a / cexp (2 * k * L / 3))‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  have hπ := Real.pi_pos
  set δ' := min δ (π / 8)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ π / 8 := min_le_right _ _
  obtain ⟨C₁, R₁, h₁⟩ := transH1L_principal hδ'0 (by linarith) a n
  obtain ⟨C₂, R₂, h₂⟩ := transH1L_band a n
  obtain ⟨C₃, R₃, h₃⟩ := transH1L_upper hδ'0 (by linarith) a n
  refine ⟨max C₁ (max C₂ C₃), max R₁ (max R₂ R₃), fun L h1 h2 hR => ?_⟩
  have hp : 0 ≤ ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by positivity
  show ‖hankelH1L (cexp L) (transW L a) - transT1 L a n‖ ≤ _
  by_cases hA : L.im ≤ 3 * π / 8
  · refine (h₁ L (abs_le.2 ⟨by linarith, by linarith⟩) ((le_max_left _ _).trans hR)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  by_cases hB : L.im ≤ 5 * π / 8
  · refine (h₂ L (by linarith) hB ((le_max_left _ _).trans ((le_max_right _ _).trans hR))).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hp
  · refine (h₃ L (by linarith) (by linarith)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR))).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp

end Azurite.DLMF
