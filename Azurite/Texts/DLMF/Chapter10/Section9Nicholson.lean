/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14CosSin
public import Azurite.Texts.DLMF.Chapter10.Section32Prod

@[expose] public section

/-!
# DLMF 10.9.30: Nicholson's integral

For `x > 0` and `|ℜ(μ − ν)| < 1` (`besselK_mul_boundary`)
`K_μ(ix)K_ν(−ix) = ∫_ℝ e^{−(μ+ν)t} e^{½πi(μ−ν)sgn t} K_{μ−ν}(2x|sinh t|) dt`.
This is the limit `θ → ½π` of the convolution formula for `K_μ(xe^{iθ})K_ν(xe^{−iθ})`
(`besselK_mul_eq_conv`), whose inner integral is `2(A/Ā)^{½(μ−ν)}K_{μ−ν}(2|A|)`, `A = x cosh(½u + iθ)`
(`integral_conv_theta`, from 10.9.15); the integrands are dominated by `e^{κ|t|}K_{ℜ(μ−ν)}(2x|sinh t|)`
(`integrable_nich`). For `μ = ν` the left side is `¼π²(J_ν²(x) + Y_ν²(x))`; **10.9.30** follows for `x > 0`, and by
continuation for `ℜz > 0`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `K_σ` on the positive axis -/

theorem norm_besselK_ofReal_le_exp (ν : ℂ) {y : ℝ} (hy : 1 ≤ y) :
    ‖besselK ν y‖ ≤ Real.exp (-(y - 1)) * ∫ t : ℝ, ‖besselKf 1 ν t‖ := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hy0 : 0 < (y : ℂ).re := by rw [ofReal_re]; linarith
  have hi := (integrable_besselKf h1 ν).norm
  have h := integral_besselKf hy0 ν
  have hb : ‖∫ t : ℝ, besselKf y ν t‖ ≤ ∫ t : ℝ, Real.exp (-(y - 1)) * ‖besselKf 1 ν t‖ := by
    refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun t => ?_)
    rw [besselKf, besselKf, norm_exp, norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hc := Real.one_le_cosh t
    simp only [sub_re, neg_re, one_mul, re_mul_ofReal, ofReal_re]
    nlinarith
  rw [h, norm_mul, RCLike.norm_ofNat, integral_const_mul] at hb
  linarith [norm_nonneg (besselK ν y)]

/-- `|K_ν(y)| ≤ C y^{−q}e^{−y/2}`, `y > 0`, for some `q < 1`, when `|ℜν| < 1`. -/
theorem exists_norm_besselK_ofReal_le {ν : ℂ} (hν : |ν.re| < 1) : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ y : ℝ, 0 < y → ‖besselK ν y‖ ≤ C * (y ^ (-q) * Real.exp (-(y / 2))) := by
  set δ := (1 - |ν.re|) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith [abs_nonneg ν.re]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_hankel_disk_le ν hδ0 hδ1
  set q := |ν.re| + δ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, hδ]; linarith
  set N := ∫ t : ℝ, ‖besselKf 1 ν t‖ with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  set E := ‖(π * I / 2 * cexp (ν * π * I / 2) : ℂ)‖ with hE
  refine ⟨E * C₁ * Real.exp (1 / 2) + Real.exp 1 * N, q, by positivity, hq0, hq1, fun y hy => ?_⟩
  have hP : 0 < y ^ (-q) * Real.exp (-(y / 2)) := by positivity
  rcases le_total y 1 with h | h
  · have h1 := (h₁ (I * y) (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hy.ne')) (by
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le]; exact h)).1
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le] at h1
    have h2 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h3 : 0 < y ^ (-q) := by positivity
    rw [besselK_eq_hankelH1 ν (by simpa using hy), norm_mul]
    calc _ ≤ E * (C₁ * y ^ (-q)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = E * C₁ * y ^ (-q) * 1 := by ring
      _ ≤ E * C₁ * y ^ (-q) * (Real.exp (1 / 2) * Real.exp (-(y / 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by
          have : 0 ≤ Real.exp 1 * N * (y ^ (-q) * Real.exp (-(y / 2))) := by positivity
          nlinarith
  · have h1 := norm_besselK_ofReal_le_exp ν h
    -- `e^{−(y−1)} ≤ e·y^{−q}e^{−y/2}`
    have h2 : Real.exp (-(y - 1)) ≤ Real.exp 1 * (y ^ (-q) * Real.exp (-(y / 2))) := by
      have h3 : y⁻¹ ≤ y ^ (-q) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
      have h4 : Real.exp (-(y / 2)) ≤ y⁻¹ := by
        rw [Real.exp_neg]
        refine inv_anti₀ hy ?_
        have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ y / 2)
        nlinarith [sq_nonneg (y / 2 - 1), sq_nonneg (y - 2)]
      calc Real.exp (-(y - 1)) = Real.exp 1 * (Real.exp (-(y / 2)) * Real.exp (-(y / 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h4.trans h3)
            (Real.exp_pos _).le) (Real.exp_pos _).le
    calc _ ≤ Real.exp (-(y - 1)) * N := h1
      _ ≤ Real.exp 1 * (y ^ (-q) * Real.exp (-(y / 2))) * N := mul_le_mul_of_nonneg_right h2 hN0
      _ ≤ _ := by
          have : 0 ≤ E * C₁ * Real.exp (1 / 2) * (y ^ (-q) * Real.exp (-(y / 2))) := by positivity
          nlinarith

/-- `e^{κ|t|}K_ν(2x|sinh t|)` is integrable over `ℝ` for `|ℜν| < 1`. -/
theorem integrable_nich {ν : ℂ} (hν : |ν.re| < 1) {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    Integrable fun t : ℝ => Real.exp (κ * |t|) * ‖besselK ν ((2 * x * |Real.sinh t| : ℝ) : ℂ)‖ := by
  obtain ⟨C, q, hC, hq0, hq1, h⟩ := exists_norm_besselK_ofReal_le hν
  obtain ⟨K, hK⟩ := exp_mul_sub_sinh_le κ hx
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (κ * |t|) *
      ‖besselK ν ((2 * x * |Real.sinh t| : ℝ) : ℂ)‖) (Ioi 0) := by
    have hg : IntegrableOn (fun t : ℝ => C * (2 * x) ^ (-q) * K * (t ^ (1 - q - 1) * Real.exp (-(1 * t))))
        (Ioi 0) := (integrableOn_rpow_mul_exp_neg' (β := 1 - q) (by linarith) one_pos).const_mul _
    have hc : ContinuousOn (fun t : ℝ => Real.exp (κ * |t|) *
        ‖besselK ν ((2 * x * |Real.sinh t| : ℝ) : ℂ)‖) (Ioi 0) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.norm ?_)
      refine (besselK_analytic ν).continuousOn.comp (by fun_prop) fun t ht => ?_
      have : 0 < |Real.sinh t| := abs_pos.2 (Real.sinh_pos_iff.2 ht).ne'
      exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    refine hg.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht0
    have hts : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht0.le
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos ht0, abs_of_pos hs]
    have h1 := h (2 * x * Real.sinh t) (by positivity)
    have h2 : (2 * x * Real.sinh t) ^ (-q) ≤ (2 * x) ^ (-q) * t ^ (-q) := by
      rw [← Real.mul_rpow (by positivity) ht0.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hts (by positivity)) (by linarith)
    have h3 := hK t ht0.le
    calc _ ≤ Real.exp (κ * t) * (C * (((2 * x) ^ (-q) * t ^ (-q)) *
          Real.exp (-(2 * x * Real.sinh t / 2)))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hC)) (Real.exp_pos _).le
      _ = C * (2 * x) ^ (-q) * t ^ (-q) * Real.exp (κ * t - x * Real.sinh t) := by
          rw [sub_eq_add_neg, Real.exp_add, show 2 * x * Real.sinh t / 2 = x * Real.sinh t by ring]; ring
      _ ≤ C * (2 * x) ^ (-q) * t ^ (-q) * (K * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [show 1 - q - 1 = -q by ring, one_mul]; ring
  refine integrable_of_halves hpos (hpos.congr_fun (fun t _ => ?_) measurableSet_Ioi)
  simp only [abs_neg, Real.sinh_neg]

/-! ### The convolution for `xe^{±iθ}` -/

/-- `∫_ℝ exp(−(Ae^b + Āe^{−b}) − λb) db = 2e^{iλ ph A}K_λ(2|A|)`, `ℜA > 0`. -/
theorem integral_exp_conj_pair (l : ℂ) {A : ℂ} (hA : 0 < A.re) :
    ∫ b : ℝ, cexp (-(A * Real.exp b + conj A * Real.exp (-b)) - l * b) =
      2 * cexp (I * l * arg A) * besselK l ((2 * ‖A‖ : ℝ) : ℂ) := by
  have hA0 : A ≠ 0 := fun h => by rw [h, zero_re] at hA; exact lt_irrefl _ hA
  have hn : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hA))
  have hπ := Real.pi_pos
  have hcA : arg (conj A) = -arg A := by
    rw [arg_conj, ite_eq_right (by intro h; rw [h] at harg; linarith [harg.2])]
  have hcA0 : conj A ≠ 0 := (map_ne_zero _).2 hA0
  have ha : 0 < (2 * I * A).im := by
    rw [show 2 * I * A = ((2 : ℝ) : ℂ) * (I * A) by push_cast; ring, im_ofReal_mul, I_mul_im]; positivity
  have hb : 0 < (2 * I * conj A).im := by
    rw [show 2 * I * conj A = ((2 : ℝ) : ℂ) * (I * conj A) by push_cast; ring, im_ofReal_mul, I_mul_im,
      conj_re]; positivity
  have h := integral_hankelAB_eq l ha hb
  have e : ∀ t : ℝ, hankelAB l (2 * I * A) (2 * I * conj A) t =
      cexp (-(A * Real.exp t + conj A * Real.exp (-t)) - l * t) := fun t => by
    rw [hankelAB]; congr 1
    linear_combination (A * Real.exp t + conj A * Real.exp (-t)) * I_sq
  simp only [e] at h
  rw [h]
  -- the logarithms
  have hlogA : log A = Real.log ‖A‖ + arg A * I := by
    refine Complex.ext ?_ ?_ <;> simp [log_re, log_im]
  have hlogcA : log (conj A) = Real.log ‖A‖ - arg A * I := by
    refine Complex.ext ?_ ?_ <;> simp [log_re, log_im, hcA]
  have hlog2I : ∀ w : ℂ, w ≠ 0 → |arg w| < π / 2 →
      log (2 * I * w) = Real.log 2 + (log w + π / 2 * I) := fun w hw hwa => by
    rw [show 2 * I * w = ((2 : ℝ) : ℂ) * (I * w) by push_cast; ring,
      log_ofReal_mul two_pos (mul_ne_zero I_ne_zero hw), log_I_mul_of_arg hw (abs_lt.1 hwa).2.le]
  have hprod : (2 * I * A) ^ (1 / 2 : ℂ) * (2 * I * conj A) ^ (1 / 2 : ℂ) = I * ((2 * ‖A‖ : ℝ) : ℂ) := by
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    rw [cpow_def_of_ne_zero (mul_ne_zero h2I hA0), cpow_def_of_ne_zero (mul_ne_zero h2I hcA0),
      hlog2I A hA0 (abs_lt.2 harg), hlog2I _ hcA0 (by rw [hcA, abs_neg]; exact abs_lt.2 harg), hlogA, hlogcA,
      ← Complex.exp_add,
      show ((Real.log 2 : ℂ) + (Real.log ‖A‖ + arg A * I + π / 2 * I)) * (1 / 2) +
        (Real.log 2 + (Real.log ‖A‖ - arg A * I + π / 2 * I)) * (1 / 2) =
        π / 2 * I + ((Real.log 2 + Real.log ‖A‖ : ℝ) : ℂ) by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I, ← ofReal_exp, ← Real.log_mul two_ne_zero hn.ne',
      Real.exp_log (by positivity)]
  have hquot : (2 * I * A / (2 * I * conj A)) ^ (l / 2) = cexp (I * l * arg A) := by
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have e1 : 2 * I * A / (2 * I * conj A) = cexp (2 * arg A * I) := by
      rw [mul_div_mul_left _ _ h2I]
      rw [show A / conj A = cexp (log A) / cexp (log (conj A)) by
        rw [Complex.exp_log hA0, Complex.exp_log hcA0], ← Complex.exp_sub, hlogA, hlogcA]; congr 1; ring
    rw [e1, cpow_def_of_ne_zero (Complex.exp_ne_zero _), log_exp (by simp; linarith [harg.1])
      (by simp; linarith [harg.2])]
    congr 1; ring
  rw [hprod, hquot, besselK_eq_hankelH1 l (by simpa using hn)]
  ring

theorem integral_conv_theta (μ ν : ℂ) {x θ : ℝ} (hx : 0 < x) (h1 : 0 < Real.cos θ) (t : ℝ) :
    ∫ s : ℝ, besselKf (x * cexp (θ * I)) μ s * besselKf (x * cexp (-(θ * I))) ν (2 * t - s) =
      2 * cexp (-((μ + ν) * t)) * (cexp (I * (μ - ν) * arg (x * Complex.cosh (t + θ * I))) *
        besselK (μ - ν) ((2 * ‖x * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ)) := by
  set A : ℂ := x * Complex.cosh (t + θ * I) with hA
  have hAre : 0 < A.re := by
    have hc : (Complex.cosh ((t : ℂ) + θ * I)).re = Real.cosh t * Real.cos θ := by
      rw [Complex.cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos,
        ← ofReal_sin]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_mul,
        sub_zero, add_zero, sub_self]
    rw [hA, re_ofReal_mul, hc]
    have := Real.cosh_pos t; positivity
  have hcA : conj A = x * Complex.cosh (t - θ * I) := by
    rw [hA, map_mul, conj_ofReal, ← Complex.cosh_conj, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    congr 2; ring
  have h := integral_exp_conj_pair (μ - ν) hAre
  rw [← integral_add_left_eq_self (fun s : ℝ => besselKf (x * cexp (θ * I)) μ s *
    besselKf (x * cexp (-(θ * I))) ν (2 * t - s)) t]
  have e : ∀ b : ℝ, besselKf (x * cexp (θ * I)) μ (t + b) * besselKf (x * cexp (-(θ * I))) ν (2 * t - (t + b)) =
      cexp (-((μ + ν) * t)) * cexp (-(A * Real.exp b + conj A * Real.exp (-b)) - (μ - ν) * b) := fun b => by
    rw [besselKf, besselKf, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hk : cexp (θ * I) * ((Real.cosh (t + b) : ℝ) : ℂ) + cexp (-(θ * I)) * ((Real.cosh (t - b) : ℝ) : ℂ) =
        Complex.cosh (t + θ * I) * Real.exp b + Complex.cosh (t - θ * I) * Real.exp (-b) := by
      push_cast
      simp only [Complex.cosh, neg_add, sub_eq_add_neg, Complex.exp_add, neg_neg]
      ring
    rw [hcA, hA, show 2 * t - (t + b) = t - b by ring]
    push_cast at hk ⊢
    linear_combination (-(x : ℂ)) * hk
  simp only [e]
  rw [integral_const_mul, h]; ring

theorem norm_cosh_add_sq (t θ : ℝ) :
    ‖Complex.cosh ((t : ℂ) + θ * I)‖ ^ 2 = Real.sinh t ^ 2 + Real.cos θ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, Complex.cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh,
    ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
    sub_zero, add_zero, sub_self, zero_add]
  have h1 := Real.cosh_sq t
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : Real.cosh t * Real.cos θ * (Real.cosh t * Real.cos θ) +
      Real.sinh t * Real.sin θ * (Real.sinh t * Real.sin θ) =
      Real.cosh t ^ 2 * Real.cos θ ^ 2 + Real.sinh t ^ 2 * Real.sin θ ^ 2 := by ring
  rw [h3, h1]; linear_combination Real.sinh t ^ 2 * h2

/-- The boundary integrand. -/
noncomputable def nichF (μ ν : ℂ) (x t : ℝ) : ℂ :=
  cexp (-((μ + ν) * t)) * (cexp (I * (μ - ν) * (if 0 < t then π / 2 else -(π / 2) : ℝ)) *
    besselK (μ - ν) ((2 * x * |Real.sinh t| : ℝ) : ℂ))

/-- `K_μ(ix)K_ν(−ix) = ∫_ℝ e^{−(μ+ν)t}e^{½πi(μ−ν)sgn t}K_{μ−ν}(2x|sinh t|) dt`, `x > 0`, `|ℜ(μ − ν)| < 1`. -/
theorem besselK_mul_boundary {μ ν : ℂ} (h : |(μ - ν).re| < 1) {x : ℝ} (hx : 0 < x) :
    besselK μ (I * x) * besselK ν (-I * x) = ∫ t : ℝ, nichF μ ν x t := by
  have hπ := Real.pi_pos
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  -- the formula for `θ < ½π`
  have hθ : ∀ θ : ℝ, 0 < Real.cos θ → besselK μ (x * cexp (θ * I)) * besselK ν (x * cexp (-(θ * I))) =
      ∫ t : ℝ, cexp (-((μ + ν) * t)) * (cexp (I * (μ - ν) * arg (x * Complex.cosh (t + θ * I))) *
        besselK (μ - ν) ((2 * ‖x * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ)) := fun θ hc => by
    have r1 : 0 < ((x : ℂ) * cexp (θ * I)).re := by
      rw [re_ofReal_mul, exp_ofReal_mul_I_re]; positivity
    have r2 : 0 < ((x : ℂ) * cexp (-(θ * I))).re := by
      rw [re_ofReal_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re,
        Real.cos_neg]; positivity
    obtain ⟨-, hv⟩ := besselK_mul_eq_conv r1 r2 μ ν
    have hs := Measure.integral_comp_mul_left (fun u : ℝ => ∫ s : ℝ, besselKf (x * cexp (θ * I)) μ s *
      besselKf (x * cexp (-(θ * I))) ν (u - s)) 2
    simp only [integral_conv_theta μ ν hx hc] at hs
    rw [hv, real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hs
    have e : ∀ t : ℝ, 2 * cexp (-((μ + ν) * t)) * (cexp (I * (μ - ν) * arg (x * Complex.cosh (t + θ * I))) *
        besselK (μ - ν) ((2 * ‖x * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ)) =
        2 * (cexp (-((μ + ν) * t)) * (cexp (I * (μ - ν) * arg (x * Complex.cosh (t + θ * I))) *
        besselK (μ - ν) ((2 * ‖x * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ))) := fun t => by ring
    simp only [e] at hs
    rw [integral_const_mul] at hs
    push_cast at hs ⊢
    linear_combination (-1 / 2 : ℂ) * hs
  -- the limit
  have hlt : ∀ᶠ θ in 𝓝[<] (π / 2), 0 < Real.cos θ := by
    filter_upwards [Ioo_mem_nhdsLT (show 0 < π / 2 by positivity)] with θ hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[<] (π / 2)) (𝓝 (π / 2)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hmI : ∀ {s : ℂ}, s.im ≠ 0 → s ∈ slitPlane := fun h => by rw [mem_slitPlane_iff]; right; exact h
  have eI : (x : ℂ) * cexp (((π / 2 : ℝ) : ℂ) * I) = I * x := by
    push_cast; rw [Complex.exp_pi_div_two_mul_I]; ring
  have eI' : (x : ℂ) * cexp (-(((π / 2 : ℝ) : ℂ) * I)) = -I * x := by
    push_cast; rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]; ring
  have hL : Tendsto (fun θ : ℝ => besselK μ (x * cexp (θ * I)) * besselK ν (x * cexp (-(θ * I))))
      (𝓝[<] (π / 2)) (𝓝 (besselK μ (I * x) * besselK ν (-I * x))) := by
    have c1 : Tendsto (fun θ : ℝ => (x : ℂ) * cexp (θ * I)) (𝓝[<] (π / 2)) (𝓝 (I * x)) := by
      rw [← eI]
      exact ((by fun_prop : Continuous fun θ : ℝ => (x : ℂ) * cexp (θ * I)).tendsto _).comp hid
    have c2 : Tendsto (fun θ : ℝ => (x : ℂ) * cexp (-(θ * I))) (𝓝[<] (π / 2)) (𝓝 (-I * x)) := by
      rw [← eI']
      exact ((by fun_prop : Continuous fun θ : ℝ => (x : ℂ) * cexp (-(θ * I))).tendsto _).comp hid
    exact (((besselK_analytic μ _ (hmI (by simp [hx.ne']))).continuousAt.tendsto).comp c1).mul
      (((besselK_analytic ν _ (hmI (by simp [hx.ne']))).continuousAt.tendsto).comp c2)
  set κ := |(μ + ν).re| with hκ
  set E := Real.exp (|(μ - ν).im| * π) with hE
  have hR : Tendsto (fun θ : ℝ => ∫ t : ℝ, cexp (-((μ + ν) * t)) *
      (cexp (I * (μ - ν) * arg (x * Complex.cosh (t + θ * I))) *
        besselK (μ - ν) ((2 * ‖x * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ))) (𝓝[<] (π / 2))
      (𝓝 (∫ t : ℝ, nichF μ ν x t)) := by
    have hKr : |(((μ - ν).re : ℝ) : ℂ).re| < 1 := by rwa [ofReal_re]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => E * (Real.exp (κ * |t|) * ‖besselK (((μ - ν).re : ℝ) : ℂ) ((2 * x * |Real.sinh t| : ℝ) : ℂ)‖))
      ?_ ?_ ((integrable_nich hKr hx κ).const_mul E) ?_
    · filter_upwards [hlt] with θ hc
      have hAc : Continuous fun t : ℝ => (x : ℂ) * Complex.cosh (t + θ * I) := by fun_prop
      have hAs : ∀ t : ℝ, (x : ℂ) * Complex.cosh (t + θ * I) ∈ slitPlane := fun t => by
        rw [mem_slitPlane_iff]; left
        rw [re_ofReal_mul, Complex.cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh,
          ← ofReal_cos, ← ofReal_sin]
        simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_mul,
          sub_zero, add_zero, sub_self]
        have := Real.cosh_pos t; positivity
      have c1 : Continuous fun t : ℝ => arg ((x : ℂ) * Complex.cosh (t + θ * I)) :=
        continuous_iff_continuousAt.2 fun t => (continuousAt_arg (hAs t)).comp
          (f := fun t : ℝ => (x : ℂ) * Complex.cosh (t + θ * I)) hAc.continuousAt
      have c2 : Continuous fun t : ℝ => besselK (μ - ν)
          ((2 * ‖(x : ℂ) * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ) :=
        (besselK_analytic (μ - ν)).continuousOn.comp_continuous (by fun_prop) fun t =>
          Complex.ofReal_mem_slitPlane.2 (by
            have := norm_pos_iff.2 (slitPlane_ne_zero (hAs t)); positivity)
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hlt] with θ hc
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
      have hs : 0 < |Real.sinh t| := abs_pos.2 (Real.sinh_ne_zero.2 ht)
      have hsle : |Real.sinh t| ≤ ‖Complex.cosh ((t : ℂ) + θ * I)‖ := by
        refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [norm_cosh_add_sq]; nlinarith [sq_nonneg (Real.cos θ)]
      have b1 : ‖cexp (-((μ + ν) * t))‖ ≤ Real.exp (κ * |t|) := by
        rw [norm_exp, neg_re, re_mul_ofReal]
        refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
        rw [abs_mul]
      have b2 : ‖cexp (I * (μ - ν) * arg (x * Complex.cosh (t + θ * I)))‖ ≤ E := by
        rw [norm_exp, re_mul_ofReal, I_mul_re, hE]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
      have b3 := norm_besselK_le (μ - ν) (w := ((2 * ‖(x : ℂ) * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ))
        (ρ := 2 * x * |Real.sinh t|) (by positivity) (by
          rw [ofReal_re, norm_mul, norm_real, Real.norm_of_nonneg hx.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsle hx.le) two_pos.le)
      rw [norm_mul, norm_mul]
      calc _ ≤ Real.exp (κ * |t|) * (E * ‖besselK (((μ - ν).re : ℝ) : ℂ) ((2 * x * |Real.sinh t| : ℝ) : ℂ)‖) :=
            mul_le_mul b1 (mul_le_mul b2 b3 (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
              (Real.exp_pos _).le
        _ = _ := by ring
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
      have ht0 : t ≠ 0 := ht
      have hs0 : Real.sinh t ≠ 0 := Real.sinh_ne_zero.2 ht0
      have hlimA : (x : ℂ) * Complex.cosh (t + ((π / 2 : ℝ) : ℂ) * I) = ((x * Real.sinh t : ℝ) : ℂ) * I := by
        rw [Complex.cosh_add, cosh_mul_I, sinh_mul_I]
        push_cast
        rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
      have hA : Tendsto (fun θ : ℝ => (x : ℂ) * Complex.cosh (t + θ * I)) (𝓝[<] (π / 2))
          (𝓝 (((x * Real.sinh t : ℝ) : ℂ) * I)) := by
        rw [← hlimA]
        exact ((by fun_prop : Continuous fun θ : ℝ => (x : ℂ) * Complex.cosh (t + θ * I)).tendsto _).comp hid
      have hxs : x * Real.sinh t ≠ 0 := mul_ne_zero hx.ne' hs0
      have harg : arg (((x * Real.sinh t : ℝ) : ℂ) * I) = (if 0 < t then π / 2 else -(π / 2) : ℝ) := by
        split_ifs with h0
        · have : 0 < x * Real.sinh t := mul_pos hx (Real.sinh_pos_iff.2 h0)
          rw [arg_ofReal_mul this I, arg_I]
        · have ht1 : t < 0 := lt_of_le_of_ne (not_lt.1 h0) ht0
          have : 0 < -(x * Real.sinh t) := by
            have := Real.sinh_neg_iff.2 ht1; nlinarith
          rw [show ((x * Real.sinh t : ℝ) : ℂ) * I = ((-(x * Real.sinh t) : ℝ) : ℂ) * -I by push_cast; ring,
            arg_ofReal_mul this _, arg_neg_I]
      have t1 : Tendsto (fun θ : ℝ => arg ((x : ℂ) * Complex.cosh (t + θ * I))) (𝓝[<] (π / 2))
          (𝓝 (if 0 < t then π / 2 else -(π / 2) : ℝ)) := by
        rw [← harg]
        exact ((continuousAt_arg (hmI (by simpa using ⟨hx.ne', hs0⟩))).tendsto).comp hA
      have t2 : Tendsto (fun θ : ℝ => ((2 * ‖(x : ℂ) * Complex.cosh (t + θ * I)‖ : ℝ) : ℂ)) (𝓝[<] (π / 2))
          (𝓝 ((2 * x * |Real.sinh t| : ℝ) : ℂ)) := by
        have hn : ‖((x * Real.sinh t : ℝ) : ℂ) * I‖ = x * |Real.sinh t| := by
          rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hx]
        have := (continuous_ofReal.tendsto _).comp ((hA.norm).const_mul 2)
        rw [hn, ← mul_assoc] at this
        exact this
      have hpos : 0 < 2 * x * |Real.sinh t| := by have := abs_pos.2 hs0; positivity
      have t3 := ((besselK_analytic (μ - ν) _
        (Complex.ofReal_mem_slitPlane.2 hpos)).continuousAt.tendsto).comp t2
      have t4 : Tendsto (fun θ : ℝ => cexp (I * (μ - ν) * arg ((x : ℂ) * Complex.cosh (t + θ * I))))
          (𝓝[<] (π / 2)) (𝓝 (cexp (I * (μ - ν) * (if 0 < t then π / 2 else -(π / 2) : ℝ)))) :=
        ((by fun_prop : Continuous fun r : ℝ => cexp (I * (μ - ν) * r)).tendsto _).comp t1
      exact (t4.mul t3).const_mul _
  refine tendsto_nhds_unique (hL.congr' ?_) hR
  filter_upwards [hlt] with θ hc using hθ θ hc

/-! ### 10.9.30 -/

theorem besselK_I_mul_pair (μ ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselK μ (I * x) = -(π * I / 2 * cexp (-(μ * π * I / 2)) * hankelH2 μ x) ∧
    besselK ν (-I * x) = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν x := by
  have hπ := Real.pi_pos
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have a1 : arg (-I * (x : ℂ)) ≤ π / 2 := by
    rw [mul_comm, arg_ofReal_mul hx _, arg_neg_I]; linarith
  have a2 : -(π / 2) < arg (I * (x : ℂ)) := by
    rw [mul_comm, arg_ofReal_mul hx _, arg_I]; linarith
  rw [(dlmf_10_27_8 μ (mul_ne_zero I_ne_zero hxc)).2 a2, (dlmf_10_27_8 ν (neg_I_mul_ne hxc)).1 a1,
    show -I * (I * (x : ℂ)) = x by linear_combination (-(x : ℂ)) * I_sq,
    show I * (-I * (x : ℂ)) = x by linear_combination (-(x : ℂ)) * I_sq]
  exact ⟨rfl, rfl⟩

theorem norm_cosh_le_exp (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.exp |w.re| := by
  rw [Complex.cosh, norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_exp, norm_exp, neg_re]
  linarith [Real.exp_le_exp.2 (le_abs_self w.re), Real.exp_le_exp.2 (neg_le_abs w.re)]

theorem integrableOn_nicholson (ν : ℂ) {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ =>
    Real.exp (2 * |ν.re| * |t|) * ‖besselK 0 ((2 * x * |Real.sinh t| : ℝ) : ℂ)‖) (Ioi 0) :=
  (integrable_nich (ν := 0) (by simp) hx _).integrableOn

/-- 10.9.30 for `z = x > 0`. -/
theorem nicholson_real (ν : ℂ) {x : ℝ} (hx : 0 < x) : besselJ ν x ^ 2 + besselY ν x ^ 2 =
    8 / π ^ 2 * ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * x * Real.sinh t) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := besselK_mul_boundary (μ := ν) (ν := ν) (by simp) hx
  obtain ⟨k1, k2⟩ := besselK_I_mul_pair ν ν hx
  have hF : ∀ t : ℝ, nichF ν ν x t = cexp (-(2 * ν * t)) * besselK 0 ((2 * x * |Real.sinh t| : ℝ) : ℂ) :=
    fun t => by rw [nichF, sub_self, mul_zero, zero_mul, Complex.exp_zero, one_mul]; congr 2; ring
  simp only [hF] at h
  have hi : Integrable fun t : ℝ => cexp (-(2 * ν * t)) * besselK 0 ((2 * x * |Real.sinh t| : ℝ) : ℂ) := by
    refine (integrable_nich (ν := 0) (by simp) hx (2 * |ν.re|)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · have hc : ContinuousOn (fun t : ℝ => cexp (-(2 * ν * t)) *
          besselK 0 ((2 * x * |Real.sinh t| : ℝ) : ℂ)) {0}ᶜ := by
        refine ContinuousOn.mul (by fun_prop) ((besselK_analytic 0).continuousOn.comp (by fun_prop) ?_)
        intro t ht
        have : 0 < |Real.sinh t| := abs_pos.2 (Real.sinh_ne_zero.2 ht)
        exact Complex.ofReal_mem_slitPlane.2 (by positivity)
      have := hc.aestronglyMeasurable (measurableSet_singleton (0 : ℝ)).compl (μ := volume)
      have hae : ∀ᵐ t : ℝ, t ∈ ({0}ᶜ : Set ℝ) := compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at this
    · rw [norm_mul, norm_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [show -(2 * ν * t) = ((-(2 * t) : ℝ) : ℂ) * ν by push_cast; ring, re_ofReal_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_two]; nlinarith
  rw [integral_eq_integral_Ioi_add_neg hi] at h
  have e2 : ∫ t in Ioi (0 : ℝ), (cexp (-(2 * ν * t)) * besselK 0 ((2 * x * |Real.sinh t| : ℝ) : ℂ) +
      cexp (-(2 * ν * ((-t : ℝ) : ℂ))) * besselK 0 ((2 * x * |Real.sinh (-t)| : ℝ) : ℂ)) =
      2 * ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * x * Real.sinh t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
    rw [Real.sinh_neg, abs_neg, abs_of_pos hs, Complex.cosh, ofReal_mul, ofReal_mul, ofReal_ofNat]
    push_cast; ring_nf
  rw [e2, k1, k2] at h
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hHH : hankelH2 ν x * hankelH1 ν x = besselJ ν x ^ 2 + besselY ν x ^ 2 := by
    rw [hankelH1, hankelH2]; linear_combination (-(besselY ν x ^ 2)) * I_sq
  generalize ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * x * Real.sinh t) = A at h ⊢
  rw [← hHH]
  generalize hankelH2 ν (x : ℂ) = H₂ at h ⊢
  generalize hankelH1 ν (x : ℂ) = H₁ at h ⊢
  have h3 : π ^ 2 / 4 * (H₂ * H₁) = 2 * A := by
    linear_combination h + (π ^ 2 / 4 * I ^ 2 * (H₂ * H₁)) * hE + (π ^ 2 / 4 * (H₂ * H₁)) * I_sq
  field_simp
  linear_combination 4 * h3

/-- The right side of 10.9.30 is holomorphic in `ℜz > 0`. -/
theorem differentiableOn_nicholson (ν : ℂ) : DifferentiableOn ℂ (fun z : ℂ =>
    ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * z * Real.sinh t)) {z | 0 < z.re} := by
  have hw : ∀ z : ℂ, 0 < z.re → ∀ t ∈ Ioi (0 : ℝ), 0 < (2 * z * Real.sinh t).re := fun z hz t ht => by
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
    rw [re_mul_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]; positivity
  have hmem : ∀ {w : ℂ}, 0 < w.re → w ∈ slitPlane := fun h => by rw [mem_slitPlane_iff]; left; exact h
  have hcomp : ∀ {φ : ℂ → ℂ}, ContinuousOn φ slitPlane → ∀ z : ℂ, 0 < z.re →
      ContinuousOn (fun t : ℝ => φ (2 * z * Real.sinh t)) (Ioi 0) := fun hφ z hz =>
    hφ.comp (by fun_prop) fun t ht => hmem (hw z hz t ht)
  refine differentiableOn_integral_of_holo
    (F := fun z (t : ℝ) => Complex.cosh (2 * ν * t) * besselK 0 (2 * z * Real.sinh t))
    (F' := fun z (t : ℝ) => Complex.cosh (2 * ν * t) *
      (deriv (besselK 0) (2 * z * Real.sinh t) * (2 * Real.sinh t)))
    (fun z hz => (ContinuousOn.mul (by fun_prop)
      (hcomp (besselK_analytic 0).continuousOn z hz)).aestronglyMeasurable measurableSet_Ioi)
    (fun z hz => (ContinuousOn.mul (by fun_prop) ((hcomp (besselK_analytic 0).deriv.continuousOn z hz).mul
      (by fun_prop))).aestronglyMeasurable measurableSet_Ioi) ?_
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), z₀.re / 2 ≤ z.re := fun z hz => by
    have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
    rw [mem_closedBall_iff_norm] at hz
    rw [sub_re] at h1; linarith
  refine ⟨z₀.re / 4, by positivity, fun z hz => ?_, _,
    integrableOn_nicholson ν (x := z₀.re / 2) (by positivity), ?_, ?_⟩
  · have := hre z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hz)
    change 0 < z.re; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hzr : 0 < z.re := by linarith [hre z hz]
    have h1 : HasDerivAt (fun z : ℂ => 2 * z * Real.sinh t) (2 * Real.sinh t) z := by
      simpa using ((hasDerivAt_id z).const_mul 2).mul_const ((Real.sinh t : ℝ) : ℂ)
    have h2 := ((besselK_analytic 0) _ (hmem (hw z hzr t ht))).differentiableAt.hasDerivAt
    exact (h2.comp z h1).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : (0 : ℝ) < t := ht
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht0
    have h1 : ‖Complex.cosh (2 * ν * t)‖ ≤ Real.exp (2 * |ν.re| * |t|) := by
      refine (norm_cosh_le_exp _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
      rw [show 2 * ν * t = ((2 * t : ℝ) : ℂ) * ν by push_cast; ring, re_ofReal_mul, abs_mul, abs_mul, abs_two]
      ring
    have h2 := norm_besselK_le 0 (w := 2 * z * Real.sinh t) (ρ := 2 * (z₀.re / 2) * |Real.sinh t|)
      (by rw [abs_of_pos hs]; positivity) (by
        rw [abs_of_pos hs, re_mul_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
        have := hre z hz
        exact mul_le_mul_of_nonneg_right (by linarith) hs.le)
    rw [zero_re, ofReal_zero] at h2
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le

/-- **DLMF 10.9.30** (Nicholson's integral): for `|ph z| < ½π`,
`J_ν²(z) + Y_ν²(z) = (8/π²)∫₀^∞ cosh(2νt)K₀(2z sinh t) dt`. -/
theorem dlmf_10_9_30 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : besselJ ν z ^ 2 + besselY ν z ^ 2 =
    8 / π ^ 2 * ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * z * Real.sinh t) := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hsl : ∀ z ∈ U, z ∈ slitPlane := fun z hz => by rw [mem_slitPlane_iff]; left; exact hz
  have hJ : DifferentiableOn ℂ (besselJ ν) U := fun z hz =>
    (dlmf_10_2_2_analytic ν z (hsl z hz)).differentiableAt.differentiableWithinAt
  have hY : DifferentiableOn ℂ (besselY ν) U := by
    have hH : DifferentiableOn ℂ (hankelH1 ν) U := fun z hz =>
      (analyticOnNhd_hankelH1 ν z (hsl z hz)).differentiableAt.differentiableWithinAt
    refine ((hH.sub hJ).const_mul (-I)).congr fun z _ => ?_
    simp only [Pi.sub_apply, hankelH1]; linear_combination besselY ν z * I_sq
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (((hJ.pow 2).add (hY.pow 2)).analyticOnNhd hUo)
    (((differentiableOn_nicholson ν).const_mul _).analyticOnNhd hUo)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [hU])
    (frequently_real_near_one fun x hx => nicholson_real ν hx) hz

end Azurite.DLMF
