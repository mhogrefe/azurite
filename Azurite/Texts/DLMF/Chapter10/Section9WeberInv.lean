/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14LaplaceInversion
public import Azurite.Texts.DLMF.Chapter10.Section22GaussY
public import Azurite.Texts.DLMF.Chapter10.Section22Weber
public import Azurite.Texts.DLMF.Chapter10.Section32MBProd

@[expose] public section

/-!
# DLMF 10.9.28

`J_ν(z)J_ν(ζ) = (2πi)⁻¹∫_{c−i∞}^{c+i∞} exp(½t − (z²+ζ²)/(2t)) I_ν(zζ/t) dt/t`, `ℜν > −1`, `c > 0`.

With `J_ν(z) = (½z)^νP(¼z²)` (`P` entire), Weber's second integral 10.22.67 is the Laplace transform of
`f(u) = u^νP(¼z²u)P(¼ζ²u)`: `ℒf(s) = s^{−ν−1}exp(−(z²+ζ²)/(4s))E_ν(izζ/(2s))` (`laplace_weberF`), continued from
`z, ζ > 0` to all `z, ζ`. The formula is Laplace inversion (1.14.20) at `u = 1`, `s = ½t`; the integral is the
limit of `∫_{c−iT}^{c+iT}` (it converges absolutely only for `ℜν > 0`). `I_ν(zζ/t)` must be taken with
`ph(zζ/t) = ph z + ph ζ − ph t` (`dlmf_10_9_28`); this is the principal value on the whole line when
`|ph z + ph ζ| ≤ ½π` (`dlmf_10_9_28_principal`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `P(¼z²u)`, so that `E_ν(z√u) = P(¼z²u)`. -/
noncomputable def weberP (ν z u : ℂ) : ℂ := pseries (besselC ν) (1 / 4 * z ^ 2 * u)

theorem weberP_eq (ν z w : ℂ) : weberP ν z (w ^ 2) = besselE ν (z * w) := by
  rw [weberP, besselE, pseries]; congr 1; funext k; ring

theorem differentiable_weberP_z (ν u : ℂ) : Differentiable ℂ fun z => weberP ν z u :=
  (differentiable_pseries_besselC ν).comp (by fun_prop : Differentiable ℂ fun z : ℂ => 1 / 4 * z ^ 2 * u)

theorem differentiable_weberP_u (ν z : ℂ) : Differentiable ℂ (weberP ν z) :=
  (differentiable_pseries_besselC ν).comp (by fun_prop : Differentiable ℂ fun u : ℂ => 1 / 4 * z ^ 2 * u)

/-- `f(u) = u^νP(¼z²u)P(¼ζ²u)`. -/
noncomputable def weberF (ν z ζ : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ ν * (weberP ν z u * weberP ν ζ u)

theorem measurable_weberF (ν z ζ : ℂ) : Measurable (weberF ν z ζ) := by
  have h1 := (differentiable_weberP_u ν z).continuous.measurable
  have h2 := (differentiable_weberP_u ν ζ).continuous.measurable
  unfold weberF; fun_prop

theorem exists_norm_weberF_le (ν : ℂ) {s : ℂ} (hs : 0 < s.re) {R : ℝ} (hR : 0 < R) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ z ζ : ℂ, ‖z‖ ≤ R → ‖ζ‖ ≤ R → ∀ u : ℝ, 0 < u →
      ‖cexp (-(s * u)) * weberF ν z ζ u‖ ≤ K * (u ^ ν.re * Real.exp (-(s.re / 2 * u))) := by
  set ε := min (1 / 4) (s.re / (4 * R ^ 2)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨C, hC, h⟩ := exists_norm_besselE_le_exp_sq ‖ν‖ hε0 (min_le_left _ _)
  have hεR : 2 * (ε * R ^ 2) ≤ s.re / 2 := by
    have h1 : ε ≤ s.re / (4 * R ^ 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ R ^ 2)
    have h3 : s.re / (4 * R ^ 2) * R ^ 2 = s.re / 4 := by field_simp
    linarith
  refine ⟨C * C, by positivity, fun z ζ hz hζ u hu => ?_⟩
  have key : ∀ z : ℂ, ‖z‖ ≤ R → ‖weberP ν z u‖ ≤ C * Real.exp (ε * R ^ 2 * u) := fun z hz => by
    have e : (u : ℂ) = ((√u : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt hu.le]
    rw [e, weberP_eq]
    refine (h ν le_rfl _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u), mul_pow, Real.sq_sqrt hu.le]
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have h1 := mul_le_mul_of_nonneg_right this hu.le
    calc ε * (‖z‖ ^ 2 * u) ≤ ε * (R ^ 2 * u) := mul_le_mul_of_nonneg_left h1 hε0.le
      _ = _ := by ring
  rw [weberF, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, norm_exp, neg_re, re_mul_ofReal]
  calc _ ≤ Real.exp (-(s.re * u)) * (u ^ ν.re * ((C * Real.exp (ε * R ^ 2 * u)) *
        (C * Real.exp (ε * R ^ 2 * u)))) := by
        gcongr
        · exact key z hz
        · exact key ζ hζ
    _ = C * C * (u ^ ν.re * (Real.exp (-(s.re * u)) * Real.exp (ε * R ^ 2 * u) *
          Real.exp (ε * R ^ 2 * u))) := by ring
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (by positivity)) (by positivity)
        nlinarith

theorem integrableOn_rpow_exp_half {ν s : ℂ} (hν : -1 < ν.re) (hs : 0 < s.re) (K : ℝ) :
    IntegrableOn (fun u : ℝ => K * (u ^ ν.re * Real.exp (-(s.re / 2 * u)))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg' (β := ν.re + 1) (by linarith) (half_pos hs)
  rw [add_sub_cancel_right] at this
  exact this.const_mul K

theorem integrableOn_weberF {ν : ℂ} (hν : -1 < ν.re) (z ζ : ℂ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => cexp (-(s * u)) * weberF ν z ζ u) (Ioi 0) := by
  obtain ⟨K, _, h⟩ := exists_norm_weberF_le ν hs (R := ‖z‖ + ‖ζ‖ + 1) (by positivity)
  have hm := measurable_weberF ν z ζ
  refine (integrableOn_rpow_exp_half hν hs K).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact h z ζ (by linarith [norm_nonneg ζ]) (by linarith [norm_nonneg z]) u hu

/-- The Laplace transform for `z, ζ > 0`: 10.22.67. -/
theorem laplace_weberF_pos {ν : ℂ} (hν : -1 < ν.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℂ}
    (hs : 0 < s.re) : laplace (weberF ν a b) s =
      s ^ (-ν - 1) * cexp (-(((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / (4 * s))) * besselE ν (I * (a * b / (2 * s))) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl _ hs
  have hssl : s ∈ slitPlane := by rw [mem_slitPlane_iff]; left; exact hs
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  set p := s ^ (1 / 2 : ℂ) with hp
  have hp2 : p ^ 2 = s := by rw [hp, sq, ← cpow_add _ _ hs0]; norm_num
  have h := dlmf_10_22_67 ha hb hν (p := p) (by rw [hp2]; exact hs)
  rw [hp2] at h
  set A : ℂ := (1 / 2 * a) ^ ν * (1 / 2 * b) ^ ν with hA
  have hA0 : A ≠ 0 := mul_ne_zero (half_cpow_ne_zero hac ν) (half_cpow_ne_zero hbc ν)
  -- the substitution `u = t²`
  have hsub := integral_comp_rpow_Ioi_of_pos (g := fun u : ℝ => cexp (-(s * u)) * weberF ν a b u)
    (p := 2) two_pos
  have e1 : ∀ t ∈ Ioi (0 : ℝ), A * ((2 * t ^ ((2 : ℝ) - 1)) • (cexp (-(s * ((t ^ (2 : ℝ) : ℝ) : ℂ))) *
      weberF ν a b (t ^ (2 : ℝ)))) =
      2 * (t * cexp (-(s * (t : ℂ) ^ 2)) * besselJ ν (a * t) * besselJ ν (b * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    have hpow : ∀ c : ℝ, 0 < c → besselJ ν (c * t) = (1 / 2 * c) ^ ν * (t : ℂ) ^ ν * besselE ν (c * t) :=
      fun c hc => by
        rw [besselJ_eq_mul_besselE, show (1 / 2 * (c * t) : ℂ) = (t : ℂ) * (1 / 2 * c) by ring,
          ofReal_mul_cpow_of_pos ht' (half_mul_ne_zero (ofReal_ne_zero.2 hc.ne'))]
        ring
    have ht2 : ((t ^ 2 : ℝ) : ℂ) ^ ν = (t : ℂ) ^ ν * (t : ℂ) ^ ν := by
      rw [sq, ofReal_mul, mul_cpow_ofReal_nonneg ht'.le ht'.le]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, weberF, hpow a ha, hpow b hb, ht2,
      real_smul]
    simp only [ofReal_pow, weberP_eq]
    push_cast; ring
  have e2 : A * laplace (weberF ν a b) s = 2 * ∫ t in Ioi (0 : ℝ),
      t * cexp (-(s * (t : ℂ) ^ 2)) * besselJ ν (a * t) * besselJ ν (b * t) := by
    rw [laplace, ← hsub, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi e1
  have hab : 0 < 1 / 2 * a * (1 / 2 * b) := by positivity
  have hI : besselI ν (a * b / (2 * s)) = A * s ^ (-ν) * besselE ν (I * (a * b / (2 * s))) := by
    rw [besselI_eq_mul_besselE]
    congr 1
    rw [show (1 / 2 * (a * b / (2 * s)) : ℂ) = ((1 / 2 * a * (1 / 2 * b) : ℝ) : ℂ) * s⁻¹ by
      push_cast; field_simp, ofReal_mul_cpow_of_pos hab (inv_ne_zero hs0),
      inv_cpow _ _ (mem_slitPlane_iff_arg.1 hssl).1, ← cpow_neg, hA, ofReal_mul,
      mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    push_cast; ring
  rw [h, hI] at e2
  refine mul_left_cancel₀ hA0 (e2.trans ?_)
  rw [cpow_sub _ _ hs0, cpow_one]
  field_simp

/-- `ℒf(s) = s^{−ν−1}exp(−(z²+ζ²)/(4s))E_ν(izζ/(2s))` for all `z`, `ζ`. -/
theorem laplace_weberF {ν : ℂ} (hν : -1 < ν.re) (z ζ : ℂ) {s : ℂ} (hs : 0 < s.re) :
    laplace (weberF ν z ζ) s =
      s ^ (-ν - 1) * cexp (-((z ^ 2 + ζ ^ 2) / (4 * s))) * besselE ν (I * (z * ζ / (2 * s))) := by
  have hE : Differentiable ℂ (besselE ν) := by
    have : besselE ν = fun z => weberP ν z 1 := funext fun z => by
      have := weberP_eq ν z 1; rw [one_pow, mul_one] at this; exact this.symm
    rw [this]; exact differentiable_weberP_z ν 1
  have hL : ∀ ζ : ℂ, Differentiable ℂ fun z => laplace (weberF ν z ζ) s := fun ζ => by
    rw [← differentiableOn_univ]
    unfold laplace
    refine differentiableOn_param_integral (F := fun z (u : ℝ) => cexp (-(s * u)) * weberF ν z ζ u)
      measurableSet_Ioi isOpen_univ (fun z => ?_) (fun u _ => ?_) fun z₀ _ => ?_
    · have := measurable_weberF ν z ζ
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · unfold weberF
      exact (((differentiable_weberP_z ν u).mul_const _).const_mul _).const_mul _
    · obtain ⟨K, _, h⟩ := exists_norm_weberF_le ν hs (R := ‖z₀‖ + 1 + ‖ζ‖) (by positivity)
      refine ⟨1, one_pos, _, integrableOn_rpow_exp_half hν hs K, fun z hz u hu =>
        h z ζ ?_ (by linarith [norm_nonneg z₀]) u hu⟩
      have := norm_le_insert' z z₀
      linarith [norm_nonneg ζ]
  have hR : ∀ ζ : ℂ, Differentiable ℂ fun z => s ^ (-ν - 1) * cexp (-((z ^ 2 + ζ ^ 2) / (4 * s))) *
      besselE ν (I * (z * ζ / (2 * s))) := fun ζ =>
    (by fun_prop : Differentiable ℂ fun z : ℂ => s ^ (-ν - 1) * cexp (-((z ^ 2 + ζ ^ 2) / (4 * s)))).mul
      (hE.comp (by fun_prop : Differentiable ℂ fun z : ℂ => I * (z * ζ / (2 * s))))
  have cont : ∀ {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
      (∀ x : ℝ, 0 < x → f x = g x) → ∀ z, f z = g z := fun hf hg h z =>
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.differentiableOn.analyticOnNhd isOpen_univ)
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (1 : ℂ))
      (frequently_real_near_one h) (mem_univ z)
  have hsymF : ∀ z ζ : ℂ, weberF ν z ζ = weberF ν ζ z := fun z ζ => funext fun u => by
    rw [weberF, weberF, mul_comm (weberP ν z u)]
  have step1 : ∀ b : ℝ, 0 < b → ∀ z : ℂ, laplace (weberF ν z b) s =
      s ^ (-ν - 1) * cexp (-((z ^ 2 + (b : ℂ) ^ 2) / (4 * s))) * besselE ν (I * (z * b / (2 * s))) :=
    fun b hb => cont (hL b) (hR b) fun a ha => laplace_weberF_pos hν ha hb hs
  have := cont (hL z) (hR z) (fun b hb => by
    rw [hsymF, step1 b hb z, add_comm (z ^ 2), mul_comm z]) ζ
  rw [hsymF, this, add_comm (ζ ^ 2), mul_comm ζ]

/-- **DLMF 10.9.28**: for `ℜν > −1`, `c > 0`, `z, ζ ≠ 0`,
`J_ν(z)J_ν(ζ) = (2πi)⁻¹∫_{c−i∞}^{c+i∞} exp(½t − (z²+ζ²)/(2t)) I_ν(zζ/t) dt/t` (limit of `∫_{c−iT}^{c+iT}`), with
`ph(zζ/t) = ph z + ph ζ − ph t`, `|ph t| < ½π`. -/
theorem dlmf_10_9_28 {ν : ℂ} (hν : -1 < ν.re) {z ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ≠ 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => 1 / (2 * π * I) * (I * ∫ τ in (-T)..T,
      cexp (1 / 2 * (c + τ * I) - (z ^ 2 + ζ ^ 2) / (2 * (c + τ * I))) *
        besselIL ν (log z + log ζ - log (c + τ * I)) / (c + τ * I))) atTop
      (𝓝 (besselJ ν z * besselJ ν ζ)) := by
  have hσ : 0 < c / 2 := by positivity
  have hI := I_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- regularity of `f` near `1`
  have hsm : ContDiffOn ℝ 1 (weberF ν z ζ) (Icc (1 - 1 / 2) (1 + 1 / 2)) := by
    have h1 : DifferentiableOn ℂ (fun u : ℂ => u ^ ν * (weberP ν z u * weberP ν ζ u)) slitPlane :=
      fun u hu => ((differentiableAt_id.cpow_const hu).mul ((differentiable_weberP_u ν z u).mul
        (differentiable_weberP_u ν ζ u))).differentiableWithinAt
    have h2 : ContDiffOn ℂ 1 (fun u : ℂ => u ^ ν * (weberP ν z u * weberP ν ζ u)) slitPlane :=
      h1.contDiffOn isOpen_slitPlane
    exact (h2.restrict_scalars ℝ).comp ofRealCLM.contDiff.contDiffOn fun u hu =>
      Complex.ofReal_mem_slitPlane.2 (by linarith [hu.1])
  have hbv : BoundedVariationOn (weberF ν z ζ) (Icc (1 - 1 / 2) (1 + 1 / 2)) := by
    obtain ⟨K, hK⟩ := hsm.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    have := hK.locallyBoundedVariationOn (1 - 1 / 2) (1 + 1 / 2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rwa [inter_self] at this
  have hcont : ContinuousAt (weberF ν z ζ) 1 :=
    hsm.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hinv := dlmf_1_14_20_bv' (σ := c / 2) (f := weberF ν z ζ) (t := 1) (δ := 1 / 2)
    (integrableOn_weberF hν z ζ (s := ((c / 2 : ℝ) : ℂ)) (by simpa using hσ)) (by norm_num) (by norm_num)
    hbv (hcont.tendsto.mono_left nhdsWithin_le_nhds) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [add_self_div_two] at hinv
  have hf1 : (1 / 2 * z) ^ ν * (1 / 2 * ζ) ^ ν * weberF ν z ζ 1 = besselJ ν z * besselJ ν ζ := by
    have e : ∀ w : ℂ, weberP ν w ((1 : ℝ) : ℂ) = besselE ν w := fun w => by
      have := weberP_eq ν w 1; rwa [one_pow, mul_one, ← ofReal_one] at this
    rw [weberF, e, e, ofReal_one, one_cpow, besselJ_eq_mul_besselE, besselJ_eq_mul_besselE]; ring
  rw [← hf1]
  have hT : Tendsto (fun T : ℝ => T / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  refine ((hinv.comp hT).const_mul ((1 / 2 * z) ^ ν * (1 / 2 * ζ) ^ ν)).congr fun T => ?_
  set Φ : ℝ → ℂ := fun y => cexp ((((c / 2 : ℝ) : ℂ) + y * I) * ((1 : ℝ) : ℂ)) *
    laplace (weberF ν z ζ) (((c / 2 : ℝ) : ℂ) + y * I) with hΦ
  have hsub := intervalIntegral.integral_comp_div (a := -T) (b := T) Φ (two_ne_zero (α := ℝ))
  have key : ∀ τ : ℝ, cexp (1 / 2 * (c + τ * I) - (z ^ 2 + ζ ^ 2) / (2 * (c + τ * I))) *
      besselIL ν (log z + log ζ - log (c + τ * I)) / (c + τ * I) =
      (1 / 2 * z) ^ ν * (1 / 2 * ζ) ^ ν * (1 / 2) * Φ (τ / 2) := fun τ => by
    set t : ℂ := c + τ * I with ht
    have htre : 0 < t.re := by simpa [ht] using hc
    have ht0 : t ≠ 0 := fun h => by rw [h, zero_re] at htre; exact lt_irrefl _ htre
    have hst : ((c / 2 : ℝ) : ℂ) + ((τ / 2 : ℝ) : ℂ) * I = ((1 / 2 : ℝ) : ℂ) * t := by
      rw [ht]; push_cast; ring
    have hsre : 0 < (((1 / 2 : ℝ) : ℂ) * t).re := by rw [re_ofReal_mul]; positivity
    have hs0 : ((1 / 2 : ℝ) : ℂ) * t ≠ 0 := fun h => by rw [h, zero_re] at hsre; exact lt_irrefl _ hsre
    have hl2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog : ∀ w : ℂ, w ≠ 0 → log (((1 / 2 : ℝ) : ℂ) * w) = log w - Real.log 2 := fun w hw => by
      rw [log_ofReal_mul (by norm_num) hw, hl2]; push_cast; ring
    have hhalf : ∀ w : ℂ, w ≠ 0 → (1 / 2 * w) ^ ν = cexp (ν * (log w - Real.log 2)) := fun w hw => by
      rw [show (1 / 2 : ℂ) * w = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring,
        cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hw), hlog w hw, mul_comm]
    have hexp : cexp (log z + log ζ - log t) = z * ζ / t := by
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hz, Complex.exp_log hζ, Complex.exp_log ht0]
    simp only [hΦ]
    rw [hst, laplace_weberF hν z ζ hsre, besselIL, hexp, hhalf z hz, hhalf ζ hζ, cpow_sub _ _ hs0, cpow_one,
      cpow_def_of_ne_zero hs0, hlog t ht0, ofReal_one, mul_one,
      show z * ζ / (2 * (((1 / 2 : ℝ) : ℂ) * t)) = z * ζ / t by push_cast; field_simp]
    have a1 : cexp (1 / 2 * t - (z ^ 2 + ζ ^ 2) / (2 * t)) =
        cexp (((1 / 2 : ℝ) : ℂ) * t) * cexp (-((z ^ 2 + ζ ^ 2) / (4 * (((1 / 2 : ℝ) : ℂ) * t)))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    have a2 : cexp (ν * (log z + log ζ - log t - Real.log 2)) = cexp (ν * (log z - Real.log 2)) *
        cexp (ν * (log ζ - Real.log 2)) * cexp ((log t - Real.log 2) * -ν) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [a1, a2]
    push_cast
    field_simp
  simp only [key]
  rw [intervalIntegral.integral_const_mul, hsub, real_smul]
  simp only [Function.comp]
  rw [neg_div]
  generalize ∫ y in -(T / 2)..(T / 2), Φ y = J
  push_cast
  field_simp

/-- 10.9.28 with the principal value of `I_ν(zζ/t)`, for `|ph z + ph ζ| ≤ ½π`. -/
theorem dlmf_10_9_28_principal {ν : ℂ} (hν : -1 < ν.re) {z ζ : ℂ} (hz : z ≠ 0) (hζ : ζ ≠ 0)
    (h : |arg z + arg ζ| ≤ π / 2) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => 1 / (2 * π * I) * (I * ∫ τ in (-T)..T,
      cexp (1 / 2 * (c + τ * I) - (z ^ 2 + ζ ^ 2) / (2 * (c + τ * I))) *
        besselI ν (z * ζ / (c + τ * I)) / (c + τ * I))) atTop (𝓝 (besselJ ν z * besselJ ν ζ)) := by
  refine (dlmf_10_9_28 hν hz hζ hc).congr fun T => ?_
  congr 2
  refine intervalIntegral.integral_congr fun τ _ => ?_
  set t : ℂ := c + τ * I with ht
  have htre : 0 < t.re := by simpa [ht] using hc
  have ht0 : t ≠ 0 := fun h => by rw [h, zero_re] at htre; exact lt_irrefl _ htre
  have hta := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl htre))
  have h' := abs_le.1 h
  have hexp : cexp (log z + log ζ - log t) = z * ζ / t := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hz, Complex.exp_log hζ, Complex.exp_log ht0]
  have hl : log (z * ζ / t) = log z + log ζ - log t := by
    rw [← hexp]
    refine log_exp ?_ ?_ <;> simp only [sub_im, add_im, log_im] <;> linarith [hta.1, hta.2, h'.1, h'.2]
  rw [← hl, besselIL_log ν (div_ne_zero (mul_ne_zero hz hζ) ht0)]

end Azurite.DLMF
