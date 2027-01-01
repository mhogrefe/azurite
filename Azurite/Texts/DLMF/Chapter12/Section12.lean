/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section9Sectors
public import Azurite.Texts.DLMF.Chapter5.Section12

@[expose] public section

/-!
# DLMF 12.12.1

`E_a(t) = e^{−¼t²}U(a, t)` (`pcfE`) satisfies `E_a′ = −E_{a−1}` and is `O(e^{−¼t²})` for `t ≥ 0`.

* `gauss_fubini`: `∫₀^∞t^{m−1}∫₀^∞g(x)e^{−½t²Q(x)}dx dt = 2^{½m−1}Γ(½m)∫₀^∞g(x)Q(x)^{−½m}dx`.
* For `ℜa > −½`, 12.5.1 with `s = tx` and `gauss_fubini`, `Q = (1 + x)²`, reduce 12.12.1 to the Beta integral 5.12.3 (`pcfE_mellin_base`).
* The other `a` follow from `E_a′ = −E_{a−1}` and analytic continuation in `μ` (`dlmf_12_12_1`).
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `E_a(t) = e^{−¼t²}U(a, t)`. -/
noncomputable def pcfE (a : ℂ) (t : ℝ) : ℂ := cexp (-(1 / 4 * (t : ℂ) ^ 2)) * pcfU a t

theorem hasDerivAt_pcfE (a : ℂ) (t : ℝ) : HasDerivAt (pcfE a) (-pcfE (a - 1) t) t := by
  have h1 := (isPCFOn_pcfU a (t : ℂ) (mem_univ _)).1
  have h := ((hasDerivAt_exp_quarter (t : ℂ)).mul h1).comp_ofReal
  refine h.congr_deriv ?_
  rw [pcfE, pcfU_lower]; ring

theorem continuous_pcfE (a : ℂ) : Continuous (pcfE a) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_pcfE a t).continuousAt

theorem tendsto_rpow_gauss (s : ℝ) {b : ℝ} (hb : 0 < b) : Tendsto (fun t : ℝ => t ^ s * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
  refine (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb s).isBigO.trans_tendsto ?_
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num)).2 tendsto_id)

theorem exists_pcfE_bound (a : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖pcfE a t‖ ≤ C * Real.exp (-(1 / 4) * t ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pcfUN_le a (δ := π / 4) (by positivity)
  set N := |a.re| + 1 with hN
  -- `t^N ≤ C₂e^{¼t²}`
  have h2 : Tendsto (fun t : ℝ => t ^ N * Real.exp (-(1 / 4) * t ^ 2)) atTop (𝓝 0) := by
    exact tendsto_rpow_gauss N (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.eventually (ge_mem_nhds one_pos))
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 1)).exists_bound_of_continuousOn ((continuous_pcfE a).mul (by fun_prop : Continuous fun t : ℝ => ((Real.exp (1 / 4 * t ^ 2) : ℝ) : ℂ))).continuousOn
  refine ⟨C₁ + |C₂|, by positivity, fun t ht => ?_⟩
  have hE : 0 < Real.exp (-(1 / 4) * t ^ 2) := Real.exp_pos _
  have hEE : Real.exp (1 / 4 * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rcases le_or_gt t (max T 1) with h | h
  · have h3 := hC₂ t ⟨ht, h⟩
    simp only [Pi.mul_apply] at h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
    calc ‖pcfE a t‖ = ‖pcfE a t‖ * Real.exp (1 / 4 * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2) := by rw [mul_assoc, hEE, mul_one]
      _ ≤ (C₁ + |C₂|) * Real.exp (-(1 / 4) * t ^ 2) := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂]) hE.le
  · have ht1 : 1 < t := (le_max_right _ _).trans_lt h
    have ht0 : 0 < t := by linarith
    have hl : cexp (Real.log t : ℝ) = t := by rw [← ofReal_exp, Real.exp_log ht0]
    have h3 := h1 (Real.log t : ℝ) (by rw [ofReal_im, abs_zero]; linarith [Real.pi_pos]) (by rw [ofReal_re]; exact Real.log_nonneg ht1.le)
    have e := pcfU_eq_pcfUN a (Real.log t : ℝ)
    rw [hl] at e
    have n1 : ‖cexp (-(1 / 4 * (t : ℂ) ^ 2))‖ = Real.exp (-(1 / 4) * t ^ 2) := by
      rw [show (-(1 / 4 * (t : ℂ) ^ 2)) = ((-(1 / 4) * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real, Real.norm_of_nonneg hE.le]
    have n2 : ‖cexp (-((a + 1 / 2) * (Real.log t : ℝ)))‖ ≤ t ^ N := by
      rw [Complex.norm_exp, Real.rpow_def_of_pos ht0]
      refine Real.exp_le_exp.2 ?_
      rw [neg_re, re_mul_ofReal, add_re, mul_comm (Real.log t), ← neg_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg ht1.le)
      have := neg_abs_le a.re
      norm_num; rw [hN]; linarith
    have h4 := hT t ((le_max_left _ _).trans h.le)
    rw [pcfE, e, norm_mul, norm_mul, norm_mul, n1]
    calc Real.exp (-(1 / 4) * t ^ 2) * (Real.exp (-(1 / 4) * t ^ 2) * ‖cexp (-((a + 1 / 2) * (Real.log t : ℝ)))‖ * ‖pcfUN a (Real.log t : ℝ)‖) ≤
        Real.exp (-(1 / 4) * t ^ 2) * (Real.exp (-(1 / 4) * t ^ 2) * t ^ N * C₁) := by gcongr
      _ = (t ^ N * Real.exp (-(1 / 4) * t ^ 2)) * C₁ * Real.exp (-(1 / 4) * t ^ 2) := by ring
      _ ≤ (C₁ + |C₂|) * Real.exp (-(1 / 4) * t ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C₂]) hE.le

/-- `t^{μ−1}E_a(t)` is integrable for `ℜμ > 0`. -/
theorem integrableOn_pcfE {μ : ℂ} (hμ : 0 < μ.re) (a : ℂ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 1) * pcfE a t) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := exists_pcfE_bound a
  refine Integrable.mono' (integrableOn_pcfJ_bound hμ C) (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · exact ((hasDerivAt_cpow_ofReal (μ - 1) ht).continuousAt.mul (continuous_pcfE a).continuousAt).continuousWithinAt
  · have ht0 : 0 < t := ht
    rw [norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re]
    exact (mul_le_mul_of_nonneg_left (h t ht0.le) (by positivity)).trans_eq (by ring)

/-! ### The Gaussian double integral -/

theorem gauss_moment {m : ℂ} (hm : 0 < m.re) {q : ℝ} (hq : 0 < q) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (m - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * q))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (m - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * q)) = (q : ℂ) ^ (-(m / 2)) * (1 / 2 * Gamma (m / 2) * 2 ^ (m / 2)) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hs2 := Real.sq_sqrt hq.le
  have hint := integrableOn_pcfJ hm 0
  have e (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : (t : ℂ) ^ (m - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * q)) =
      ((√q : ℝ) : ℂ) ^ (-(m - 1)) * (((√q * t : ℝ) : ℂ) ^ (m - 1) * cexp (-(1 / 2 * ((√q * t : ℝ) : ℂ) ^ 2 + 0 * ((√q * t : ℝ) : ℂ)))) := by
    have ht0 : 0 < t := ht
    rw [ofReal_mul, Complex.ofReal_mul_cpow hs.le, cpow_neg]
    have : ((√q : ℝ) : ℂ) ^ (m - 1) ≠ 0 := fun h => (ofReal_ne_zero.2 hs.ne') ((cpow_eq_zero_iff _ _).1 h).1
    have h2 : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← ofReal_pow, hs2]
    rw [mul_pow, h2, zero_mul, add_zero, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
    ring_nf
  constructor
  · refine IntegrableOn.congr_fun (Integrable.const_mul ((integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t : ℂ) ^ (m - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + 0 * (t : ℂ)))) 0 hs).2 (by rwa [mul_zero])) (((√q : ℝ) : ℂ) ^ (-(m - 1)))) (fun t ht => (e t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_comp_mul_left_Ioi (fun t : ℝ => (t : ℂ) ^ (m - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + 0 * (t : ℂ)))) 0 hs, mul_zero]
    change _ * ((√q)⁻¹ • pcfJ m 0) = _
    rw [pcfJ_zero hm, Complex.real_smul, ofReal_inv]
    have h3 : (q : ℂ) ^ (-(m / 2)) = ((√q : ℝ) : ℂ) ^ (-m) := by
      nth_rw 1 [← hs2]
      rw [cpow_pos_eq (by positivity), cpow_pos_eq hs, Real.log_pow]; congr 1; push_cast; ring
    rw [h3, show -m = -(m - 1) + -1 by ring, cpow_add _ _ (ofReal_ne_zero.2 hs.ne'), cpow_neg_one]; ring

theorem gauss_fubini {m : ℂ} (hm : 0 < m.re) {g : ℝ → ℂ} {Q : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) (hQ : ContinuousOn Q (Ioi 0)) (hQ0 : ∀ x ∈ Ioi (0 : ℝ), 0 < Q x)
    (hint : IntegrableOn (fun x => ‖g x‖ * Q x ^ (-(m.re / 2))) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (m - 1) * ∫ x in Ioi (0 : ℝ), g x * cexp (-(1 / 2 * (t : ℂ) ^ 2 * Q x)) = 1 / 2 * Gamma (m / 2) * 2 ^ (m / 2) * ∫ x in Ioi (0 : ℝ), g x * (Q x : ℂ) ^ (-(m / 2)) := by
  set F : ℝ → ℝ → ℂ := fun t x => (t : ℂ) ^ (m - 1) * (g x * cexp (-(1 / 2 * (t : ℂ) ^ 2 * Q x))) with hF
  have hmr : 0 < ((m.re : ℝ) : ℂ).re := by rwa [ofReal_re]
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
    have c1 : ContinuousWithinAt (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) ^ (m - 1)) (Ioi 0 ×ˢ Ioi 0) p :=
      ((hasDerivAt_cpow_ofReal (m - 1) hp.1).continuousAt.comp (f := Prod.fst) continuousAt_fst).continuousWithinAt
    have c2 : ContinuousWithinAt (fun p : ℝ × ℝ => g p.2) (Ioi 0 ×ˢ Ioi 0) p := (hg p.2 hp.2).comp continuousWithinAt_snd fun q hq => hq.2
    have c3 : ContinuousWithinAt (fun p : ℝ × ℝ => Q p.2) (Ioi 0 ×ˢ Ioi 0) p := (hQ p.2 hp.2).comp continuousWithinAt_snd fun q hq => hq.2
    have c4 : ContinuousWithinAt (fun p : ℝ × ℝ => cexp (-(1 / 2 * ((p.1 : ℝ) : ℂ) ^ 2 * ((Q p.2 : ℝ) : ℂ)))) (Ioi 0 ×ˢ Ioi 0) p := by
      have c5 : ContinuousWithinAt (fun p : ℝ × ℝ => ((Q p.2 : ℝ) : ℂ)) (Ioi 0 ×ˢ Ioi 0) p := continuous_ofReal.continuousAt.comp_continuousWithinAt c3
      have c6 : ContinuousWithinAt (fun p : ℝ × ℝ => 1 / 2 * ((p.1 : ℝ) : ℂ) ^ 2) (Ioi 0 ×ˢ Ioi 0) p := by fun_prop
      exact continuous_exp.continuousAt.comp_continuousWithinAt (c6.mul c5).neg
    exact c1.mul (c2.mul c4)
  -- the norm of the integrand is the real integrand
  have hnorm (t x : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : ((‖F t x‖ : ℝ) : ℂ) = ((‖g x‖ : ℝ) : ℂ) * ((t : ℂ) ^ (((m.re : ℝ) : ℂ) - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * Q x))) := by
    have ht0 : 0 < t := ht
    simp only [hF]
    rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re, show (-(1 / 2 * (t : ℂ) ^ 2 * Q x)) = ((-(1 / 2 * t ^ 2 * Q x) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ofReal_mul, ofReal_mul, ofReal_cpow ht0.le]
    push_cast; ring
  have hprod : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hmeas).2 ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_), ?_⟩
    · refine ((gauss_moment hm (hQ0 x hx)).1.const_mul (g x)).congr (Eventually.of_forall fun t => ?_)
      simp only [hF, Function.uncurry]; ring
    · refine (hint.mul_const (‖(1 / 2 * Gamma (((m.re : ℝ) : ℂ) / 2) * 2 ^ (((m.re : ℝ) : ℂ) / 2) : ℂ)‖)).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
      have hx0 := hQ0 x hx
      have h1 : ((∫ t in Ioi (0 : ℝ), ‖F t x‖ : ℝ) : ℂ) = ((‖g x‖ : ℝ) : ℂ) * ((Q x : ℂ) ^ (-(((m.re : ℝ) : ℂ) / 2)) * (1 / 2 * Gamma (((m.re : ℝ) : ℂ) / 2) * 2 ^ (((m.re : ℝ) : ℂ) / 2))) := by
        have h0 : ((∫ t in Ioi (0 : ℝ), ‖F t x‖ : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), ((‖F t x‖ : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
        rw [h0, setIntegral_congr_fun measurableSet_Ioi fun t ht => hnorm t x ht, integral_const_mul, (gauss_moment hmr hx0).2]
      have h2 := congrArg norm h1
      rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), norm_mul, norm_mul, Complex.norm_real, norm_norm, norm_cpow_ofReal_pos hx0,
        show (-(((m.re : ℝ) : ℂ) / 2)).re = -(m.re / 2) by rw [show (-(((m.re : ℝ) : ℂ) / 2)) = ((-(m.re / 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re]] at h2
      show ‖g x‖ * Q x ^ (-(m.re / 2)) * _ = ∫ t in Ioi (0 : ℝ), ‖F t x‖
      rw [h2]; ring
  have hswap := integral_integral_swap hprod
  calc _ = ∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), F t x := by simp only [hF, integral_const_mul]
    _ = ∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F t x := hswap
    _ = ∫ x in Ioi (0 : ℝ), 1 / 2 * Gamma (m / 2) * 2 ^ (m / 2) * (g x * (Q x : ℂ) ^ (-(m / 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have : ∀ t : ℝ, F t x = g x * ((t : ℂ) ^ (m - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * Q x))) := fun t => by simp only [hF]; ring
      simp only [this]
      rw [integral_const_mul, (gauss_moment hm (hQ0 x hx)).2]; ring
    _ = _ := by rw [integral_const_mul]

/-- `J_c(t) = t^c∫₀^∞x^{c−1}e^{−t²(½x² + x)}dx`, `t > 0`. -/
theorem pcfJ_scale (c : ℂ) {t : ℝ} (ht : 0 < t) : pcfJ c t = (t : ℂ) ^ c * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x))) := by
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => (s : ℂ) ^ (c - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + t * s))) 0 ht
  rw [mul_zero] at h
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h2 : pcfJ c t = t * ∫ x in Ioi (0 : ℝ), ((t * x : ℝ) : ℂ) ^ (c - 1) * cexp (-(1 / 2 * ((t * x : ℝ) : ℂ) ^ 2 + t * ((t * x : ℝ) : ℂ))) := by
    rw [h, Complex.real_smul, ofReal_inv, pcfJ]; field_simp
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have hc1 : (t : ℂ) ^ c = (t : ℂ) ^ (c - 1) * t := by nth_rw 1 [show c = (c - 1) + 1 by ring]; rw [cpow_add _ _ ht', cpow_one]
  rw [ofReal_mul, Complex.ofReal_mul_cpow ht.le, hc1]
  ring_nf

theorem pcfE_mellin_base {a μ : ℂ} (ha : -1 / 2 < a.re) (hμ : 0 < μ.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * pcfE a t = √π * 2 ^ (-(1 / 2 * (μ + a + 1 / 2))) * Gamma μ / Gamma (1 / 2 * (μ + a + 3 / 2)) := by
  set c := a + 1 / 2 with hc
  have hcr : 0 < c.re := by rw [hc, add_re]; norm_num; linarith
  have hm : 0 < (μ + c).re := by rw [add_re]; linarith
  have hGc := Complex.Gamma_ne_zero_of_re_pos hcr
  have e (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : (t : ℂ) ^ (μ - 1) * pcfE a t = 1 / Gamma c * ((t : ℂ) ^ (μ + c - 1) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * (((1 + x) ^ 2 : ℝ) : ℂ)))) := by
    have ht0 : 0 < t := ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have h1 : pcfU a t = cexp (-(1 / 4 * (t : ℂ) ^ 2)) / Gamma c * pcfJ c t := by
      rw [dlmf_12_5_1 ha, pcfJ, hc, show a + 1 / 2 - 1 = a - 1 / 2 by ring, add_comm (1 / 2) a]
    have h2 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * (((1 + x) ^ 2 : ℝ) : ℂ))) = cexp (-(1 / 2 * (t : ℂ) ^ 2)) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have h5 : (t : ℂ) ^ (μ + c - 1) = (t : ℂ) ^ (μ - 1) * (t : ℂ) ^ c := by rw [← cpow_add _ _ ht']; congr 1; ring
    rw [pcfE, h1, pcfJ_scale c ht0, h2, h5, show (-(1 / 2 * (t : ℂ) ^ 2)) = -(1 / 4 * (t : ℂ) ^ 2) + -(1 / 4 * (t : ℂ) ^ 2) by ring, Complex.exp_add]
    generalize (t : ℂ) ^ c = u
    generalize Gamma c = v
    ring
  have hB := integrableOn_beta_Ioi hcr hμ
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, gauss_fubini hm (g := fun x : ℝ => (x : ℂ) ^ (c - 1)) (Q := fun x => (1 + x) ^ 2)
    (fun x hx => (hasDerivAt_cpow_ofReal (c - 1) hx).continuousAt.continuousWithinAt) (by fun_prop) (fun x hx => by have : 0 < x := hx; positivity) ?_]
  · have h3 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c - 1) * (((1 + x) ^ 2 : ℝ) : ℂ) ^ (-((μ + c) / 2)) = dlmfBeta c μ := by
      rw [← dlmf_5_12_3 hcr hμ]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx1 : 0 < 1 + x := by have : 0 < x := hx; linarith
      rw [show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; rfl, cpow_pos_eq (by positivity : 0 < (1 + x) ^ 2), Real.log_pow, div_eq_mul_inv ((x : ℂ) ^ (c - 1)), ← cpow_neg, cpow_pos_eq hx1]
      congr 2; push_cast; ring
    have hdup := Complex.Gamma_mul_Gamma_add_half ((μ + c) / 2)
    have hG2 : Gamma ((μ + c) / 2 + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      rw [show (μ + c) / 2 + 1 / 2 = ((1 / 2 : ℝ) : ℂ) * (μ + c) + ((1 / 2 : ℝ) : ℂ) by push_cast; ring, add_re, re_ofReal_mul, ofReal_re]; linarith)
    have hG3 : Gamma (μ + c) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hm
    rw [h3, dlmfBeta, add_comm c μ, show 1 / 2 * (μ + a + 3 / 2) = (μ + c) / 2 + 1 / 2 by rw [hc]; ring, show -(1 / 2 * (μ + a + 1 / 2)) = -((μ + c) / 2) by rw [hc]; ring]
    rw [show 2 * ((μ + c) / 2) = μ + c by ring, show (1 - (μ + c) : ℂ) = 1 + (-((μ + c) / 2) + -((μ + c) / 2)) by ring, cpow_add _ _ two_ne_zero, cpow_add _ _ two_ne_zero, cpow_one] at hdup
    have h4 : (2 : ℂ) ^ ((μ + c) / 2) * 2 ^ (-((μ + c) / 2)) = 1 := by rw [← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
    generalize (2 : ℂ) ^ ((μ + c) / 2) = p at h4 ⊢
    generalize (2 : ℂ) ^ (-((μ + c) / 2)) = q at h4 hdup ⊢
    generalize Gamma ((μ + c) / 2) = g₁ at hdup ⊢
    generalize Gamma ((μ + c) / 2 + 1 / 2) = g₂ at hdup hG2 ⊢
    field_simp
    linear_combination Gamma μ * p * hdup + 2 * Gamma μ * Gamma (μ + c) * q * (√π : ℝ) * h4
  · refine IntegrableOn.congr_fun (f := fun x : ℝ => ‖(x : ℂ) ^ (c - 1) / (1 + (x : ℂ)) ^ (c + μ)‖) hB.norm (fun x hx => ?_) measurableSet_Ioi
    have hx1 : 0 < 1 + x := by have : 0 < x := hx; linarith
    simp only
    rw [norm_div, show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; rfl, norm_cpow_ofReal_pos hx1, ← Real.rpow_natCast, ← Real.rpow_mul hx1.le, div_eq_mul_inv, ← Real.rpow_neg hx1.le, add_comm c μ]
    congr 2; push_cast; ring

/-- **DLMF 12.12.1**: `∫₀^∞e^{−¼t²}t^{μ−1}U(a, t)dt = √π2^{−½(μ+a+½)}Γ(μ)/Γ(½(μ + a + 3/2))`, `ℜμ > 0`, every `a`. -/
theorem dlmf_12_12_1 (a : ℂ) {μ : ℂ} (hμ : 0 < μ.re) : IntegrableOn (fun t : ℝ => cexp (-(1 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (μ - 1) * pcfU a t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(1 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (μ - 1) * pcfU a t = √π * 2 ^ (-(1 / 2 * (μ + a + 1 / 2))) * Gamma μ / Gamma (1 / 2 * (μ + a + 3 / 2)) := by
  have e (t : ℝ) : cexp (-(1 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (μ - 1) * pcfU a t = (t : ℂ) ^ (μ - 1) * pcfE a t := by rw [pcfE]; ring
  simp only [e]
  refine ⟨integrableOn_pcfE hμ a, ?_⟩
  have key : ∀ n : ℕ, ∀ a : ℂ, -1 / 2 - n < a.re → ∀ μ : ℂ, 0 < μ.re →
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * pcfE a t = √π * 2 ^ (-(1 / 2 * (μ + a + 1 / 2))) * Gamma μ / Gamma (1 / 2 * (μ + a + 3 / 2)) := by
    intro n
    induction n with
    | zero => intro a ha μ hμ; exact pcfE_mellin_base (by simpa using ha) hμ
    | succ n ih =>
      intro a ha μ hμ
      have ih' := ih (a + 1) (by rw [add_re, one_re]; push_cast at ha; linarith)
      -- `ℜμ > 1`
      have big (μ : ℂ) (hμ : 1 < μ.re) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * pcfE a t = √π * 2 ^ (-(1 / 2 * (μ + a + 1 / 2))) * Gamma μ / Gamma (1 / 2 * (μ + a + 3 / 2)) := by
        have hμ1 : 0 < (μ - 1).re := by rw [sub_re, one_re]; linarith
        have hμne : μ - 1 ≠ 0 := fun h => by rw [h, zero_re] at hμ1; exact lt_irrefl _ hμ1
        have i1 := integrableOn_pcfE hμ1 (a + 1)
        have i2 := integrableOn_pcfE (by linarith : 0 < μ.re) a
        have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (μ - 1) * pcfE (a + 1) t) ((μ - 1) * ((t : ℂ) ^ (μ - 1 - 1) * pcfE (a + 1) t) - (t : ℂ) ^ (μ - 1) * pcfE a t) t := by
          refine ((hasDerivAt_cpow_ofReal (μ - 1) ht).mul (hasDerivAt_pcfE (a + 1) t)).congr_deriv ?_
          rw [add_sub_cancel_right]; ring
        obtain ⟨C, hC, hb⟩ := exists_pcfE_bound (a + 1)
        have hnb (t : ℝ) (ht : 0 < t) : ‖(t : ℂ) ^ (μ - 1) * pcfE (a + 1) t‖ ≤ C * (t ^ (μ.re - 1) * Real.exp (-(1 / 4) * t ^ 2)) := by
          rw [norm_mul, norm_cpow_ofReal_pos ht, sub_re, one_re]; exact (mul_le_mul_of_nonneg_left (hb t ht.le) (by positivity)).trans_eq (by ring)
        have l0 : Tendsto (fun t : ℝ => (t : ℂ) ^ (μ - 1) * pcfE (a + 1) t) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => C * (t ^ (μ.re - 1) * Real.exp (-(1 / 4) * t ^ 2))) (𝓝[>] 0) (𝓝 0) := by
            have c1 : ContinuousAt (fun t : ℝ => C * (t ^ (μ.re - 1) * Real.exp (-(1 / 4) * t ^ 2))) 0 :=
              continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).mul (by fun_prop))
            have h2 := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            rwa [Real.zero_rpow (by linarith), zero_mul, mul_zero] at h2
          exact squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with t ht using hnb t ht) h1
        have l1 : Tendsto (fun t : ℝ => (t : ℂ) ^ (μ - 1) * pcfE (a + 1) t) atTop (𝓝 0) := by
          have h1 := (tendsto_rpow_gauss (μ.re - 1) (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
          rw [mul_zero] at h1
          exact squeeze_zero_norm' (by filter_upwards [eventually_gt_atTop 0] with t ht using hnb t ht) h1
        have hf0 : ((0 : ℝ) : ℂ) ^ (μ - 1) * pcfE (a + 1) 0 = 0 := by rw [ofReal_zero, zero_cpow hμne, zero_mul]
        have hc0 : ContinuousWithinAt (fun t : ℝ => (t : ℂ) ^ (μ - 1) * pcfE (a + 1) t) (Ici 0) 0 := by
          refine continuousWithinAt_Ioi_iff_Ici.1 ?_
          show Tendsto _ _ (𝓝 (((0 : ℝ) : ℂ) ^ (μ - 1) * pcfE (a + 1) 0)); rw [hf0]; exact l0
        have h3 := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hd ((i1.const_mul (μ - 1)).sub i2) l1
        rw [hf0] at h3
        rw [integral_sub (i1.const_mul (μ - 1)) i2, integral_const_mul, ih' (μ - 1) hμ1, sub_zero, sub_eq_zero] at h3
        rw [← h3, show μ - 1 + (a + 1) + 1 / 2 = μ + a + 1 / 2 by ring, show μ - 1 + (a + 1) + 3 / 2 = μ + a + 3 / 2 by ring]
        have hG := Complex.Gamma_add_one (μ - 1) hμne
        rw [sub_add_cancel] at hG
        rw [hG]; ring
      -- continuation
      have hR : IsOpen {μ : ℂ | 0 < μ.re} := isOpen_lt continuous_const continuous_re
      have d1 : DifferentiableOn ℂ (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * pcfE a t) {μ : ℂ | 0 < μ.re} := fun μ hμ => by
        obtain ⟨C, hC, hb⟩ := exists_pcfE_bound a
        have := mellin_differentiableAt_of_isBigO_rpow_exp (a := 1 / 4) (b := 0) (f := pcfE a) (s := μ) (by norm_num) ((continuous_pcfE a).locallyIntegrable.locallyIntegrableOn _) ?_ ?_ hμ
        · exact this.differentiableWithinAt
        · refine Asymptotics.IsBigO.of_bound C ?_
          filter_upwards [eventually_ge_atTop 1] with t ht
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (hb t (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC)
        · refine Asymptotics.IsBigO.of_bound C ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := ht
          rw [neg_zero, Real.rpow_zero, norm_one]
          exact (hb t ht0.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])) hC)
      have d2 : DifferentiableOn ℂ (fun μ : ℂ => √π * 2 ^ (-(1 / 2 * (μ + a + 1 / 2))) * Gamma μ / Gamma (1 / 2 * (μ + a + 3 / 2))) {μ : ℂ | 0 < μ.re} := fun μ hμ => by
        have g1 : DifferentiableAt ℂ Gamma μ := differentiableAt_Gamma _ fun m h => by
          have hμ' : 0 < μ.re := hμ
          rw [h, neg_re, natCast_re] at hμ'; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
        have g2 : DifferentiableAt ℂ (fun μ : ℂ => (Gamma (1 / 2 * (μ + a + 3 / 2)))⁻¹) μ := (differentiable_one_div_Gamma _).comp μ (by fun_prop)
        have g3 : DifferentiableAt ℂ (fun μ : ℂ => (2 : ℂ) ^ (-(1 / 2 * (μ + a + 1 / 2)))) μ := DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
        simp only [div_eq_mul_inv]
        simp only [div_eq_mul_inv] at g2 g3
        exact (((g3.const_mul _).mul g1).mul g2).differentiableWithinAt
      have hpre : IsPreconnected {μ : ℂ | 0 < μ.re} := (convex_halfSpace_re_gt 0).isPreconnected
      refine (d1.analyticOnNhd hR).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd hR) hpre (show (2 : ℂ) ∈ {μ : ℂ | 0 < μ.re} by simp) ?_ hμ
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with μ hμ using big μ hμ
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
  exact key n a (by linarith) μ hμ

end Azurite.DLMF
