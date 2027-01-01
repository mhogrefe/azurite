/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Olver
public import Azurite.Texts.DLMF.Chapter10.Section19OscU

@[expose] public section

/-!
# The Liouville–Green comparison along rays, for DLMF §10.41(ii), (iii)

With `z = eʷ`, `q = (1 + z²)^{½}`, `m = (1 + z²)^{¼}`, `p = 1/q` and `η = q + ln(z/(1 + q))` (10.41.7, 10.41.8) we have
`dη/dw = q`, and `ℜq > 0` for `|ph z| < ½π`: along every ray `ph z = θ`, `ℜη` increases.

* `debye_ray_volterra`: if `R′ = QG`, `G′ = 2νQG + g`, `ℜQ ≥ 0`, `R, G → 0` at `+∞` and `|g| ≤ a|R| + f`, then
  `|R| ≤ (F/ν)e^{A/ν}` (`A = ∫a`, `F = ∫f`), and a similar bound for `G`.
* If `u″ = ν²q²u` then `Y = ce^{σνη}mu` (`σ = ±1`) satisfies `Y′ = qY₁`, `Y₁′ = q(2σνY₁ + ψY)`, `ψ = −¼(1 − 5p²)p²(1 − p²)`
  (`hasDerivAt_debyeYC`), and the truncated sum `T = ∑_{k<n}(−σ)^kU_k(p)/ν^k` satisfies the same system up to the single term
  `−2(−σ)^{n−1}ν^{1−n} dU_n/dη` (`debyeC_residual`, from 10.41.9).
* On `|ph z| ≤ ½π − δ`: `|1 + z²| ≥ sin δ (1 + |z|²)` (`norm_one_add_exp_ge`), hence `|p(1 − p²)| ≤ Le^{−|ln|z||}`.
-/

open Complex Set Filter Topology MeasureTheory Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### The Volterra bound -/

theorem integral_exp_neg_abs_facts : Integrable (fun x : ℝ => Real.exp (-|x|)) ∧ ∫ x : ℝ, Real.exp (-|x|) = 2 := by
  have h : ∫ x : ℝ, Real.exp (-|x|) = 2 := by
    rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero]; norm_num
  refine ⟨?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h; norm_num at h

section Volterra

variable {ν : ℝ} {R G Q g : ℝ → ℂ} {a f : ℝ → ℝ}

theorem debye_volterra_core (hν : 0 < ν) (hQ : Continuous Q) (hQ0 : ∀ t, 0 ≤ (Q t).re)
    (hR : ∀ t, HasDerivAt R (Q t * G t) t) (hG : ∀ t, HasDerivAt G (2 * ν * Q t * G t + g t) t) (hg : Continuous g)
    {h : ℝ → ℝ} (hgh : ∀ t, ‖g t‖ ≤ h t) (hhi : IntegrableOn h (Ioi 0))
    (hR0 : Tendsto R atTop (𝓝 0)) (hG0 : Tendsto G atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    ‖R s‖ ≤ (∫ t in Ioi s, h t) / ν ∧ ‖G s‖ ≤ ∫ t in Ioi s, h t := by
  have hh0 : ∀ t, 0 ≤ h t := fun t => (norm_nonneg _).trans (hgh t)
  have hhi' : IntegrableOn h (Ioi s) := hhi.mono_set (Ioi_subset_Ioi hs)
  have hpart : ∀ T, s ≤ T → ∫ t in s..T, ‖g t‖ ≤ ∫ t in Ioi s, h t := fun T hT => by
    rw [intervalIntegral.integral_of_le hT]
    calc ∫ t in Ioc s T, ‖g t‖ ≤ ∫ t in Ioc s T, h t :=
          setIntegral_mono hg.norm.integrableOn_Ioc (hhi'.mono_set Ioc_subset_Ioi_self) hgh
      _ ≤ _ := setIntegral_mono_set hhi' (Eventually.of_forall hh0) (Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)
  -- `G`
  set E : ℝ → ℂ := fun t => cexp (-(2 * ν * ∫ x in s..t, Q x)) with hE
  have hEd : ∀ t, HasDerivAt E (E t * -(2 * ν * Q t)) t := fun t =>
    (((hQ.integral_hasStrictDerivAt s t).hasDerivAt.const_mul (2 * ν : ℂ)).neg).cexp
  have hEn : ∀ t, s ≤ t → ‖E t‖ ≤ 1 := fun t ht => by
    rw [hE, norm_exp, Real.exp_le_one_iff, neg_re, show (2 * (ν : ℂ)) = ((2 * ν : ℝ) : ℂ) by push_cast; rfl,
      re_ofReal_mul, neg_nonpos]
    refine mul_nonneg (by positivity) ?_
    have : (∫ x in s..t, Q x).re = ∫ x in s..t, (Q x).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hQ.intervalIntegrable _ _)).symm
    rw [this]; exact intervalIntegral.integral_nonneg ht fun x _ => hQ0 x
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun t => (hEd t).continuousAt
  have hEs : E s = 1 := by simp [hE]
  have hEG : ∀ t, HasDerivAt (fun t => E t * G t) (E t * g t) t := fun t =>
    ((hEd t).mul (hG t)).congr_deriv (by ring)
  have bG : ∀ T, s ≤ T → ‖G s‖ ≤ ‖G T‖ + ∫ t in Ioi s, h t := fun T hT => by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := T) (fun t _ => hEG t)
      ((hEc.mul hg).intervalIntegrable _ _)
    rw [hEs, one_mul] at e
    rw [show G s = E T * G T - ∫ t in s..T, E t * g t by rw [e]; ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hEn T hT)
    · refine le_trans ?_ (hpart T hT)
      refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
      refine intervalIntegral.integral_mono_on hT ((hEc.mul hg).norm.intervalIntegrable _ _)
        (hg.norm.intervalIntegrable _ _) fun t ht => ?_
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hEn t ht.1)
  have rG : ‖G s‖ ≤ ∫ t in Ioi s, h t := by
    have := (hG0.norm.add_const (∫ t in Ioi s, h t))
    rw [norm_zero, zero_add] at this
    exact ge_of_tendsto this ((eventually_ge_atTop s).mono bG)
  -- `U = R − G/(2ν)`
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hν2 : (2 * ν : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hνc
  have hU : ∀ t, HasDerivAt (fun t => R t - G t / (2 * ν)) (-(g t / (2 * ν))) t := fun t =>
    ((hR t).sub ((hG t).div_const _)).congr_deriv (by field_simp; ring)
  have hn2 : ‖(2 * ν : ℂ)‖ = 2 * ν := by
    rw [show (2 * (ν : ℂ)) = ((2 * ν : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
  have bU : ∀ T, s ≤ T → ‖R s - G s / (2 * ν)‖ ≤ ‖R T - G T / (2 * ν)‖ + (∫ t in Ioi s, h t) / (2 * ν) := fun T hT => by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := T) (fun t _ => hU t)
      ((hg.div_const _).neg.intervalIntegrable _ _)
    rw [show R s - G s / (2 * ν) = (R T - G T / (2 * ν)) - ∫ t in s..T, -(g t / (2 * ν)) by rw [e]; ring]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_neg, norm_neg, intervalIntegral.integral_div, norm_div, hn2]
    gcongr
    exact (intervalIntegral.norm_integral_le_integral_norm hT).trans (hpart T hT)
  have rU : ‖R s - G s / (2 * ν)‖ ≤ (∫ t in Ioi s, h t) / (2 * ν) := by
    have h0 : Tendsto (fun T => R T - G T / (2 * ν)) atTop (𝓝 0) := by simpa using hR0.sub (hG0.div_const (2 * ν : ℂ))
    have := h0.norm.add_const ((∫ t in Ioi s, h t) / (2 * ν))
    rw [norm_zero, zero_add] at this
    exact ge_of_tendsto this ((eventually_ge_atTop s).mono bU)
  refine ⟨?_, rG⟩
  calc ‖R s‖ = ‖(R s - G s / (2 * ν)) + G s / (2 * ν)‖ := by rw [sub_add_cancel]
    _ ≤ (∫ t in Ioi s, h t) / (2 * ν) + (∫ t in Ioi s, h t) / (2 * ν) := by
        refine (norm_add_le _ _).trans (add_le_add rU ?_)
        rw [norm_div, hn2]; gcongr
    _ = _ := by ring

theorem setIntegral_Ioi_add_left (h : ℝ → ℝ) (s c : ℝ) : ∫ t in Ioi s, h (c + t) = ∫ t in Ioi (c + s), h t := by
  have h1 := (measurePreserving_add_left volume c).setIntegral_preimage_emb (measurableEmbedding_addLeft c) h (Ioi (c + s))
  rw [← h1]; congr 2; ext t; simp

/-- **The Volterra bound**. -/
theorem debye_ray_volterra (hν : 0 < ν) (hQ : Continuous Q) (hQ0 : ∀ t, 0 ≤ (Q t).re)
    (hR : ∀ t, HasDerivAt R (Q t * G t) t) (hG : ∀ t, HasDerivAt G (2 * ν * Q t * G t + g t) t) (hg : Continuous g)
    (ha : Continuous a) (ha0 : ∀ t, 0 ≤ a t) (hai : IntegrableOn a (Ioi 0)) (hf0 : ∀ t, 0 ≤ f t)
    (hfi : IntegrableOn f (Ioi 0)) (hgb : ∀ t, ‖g t‖ ≤ a t * ‖R t‖ + f t)
    (hR0 : Tendsto R atTop (𝓝 0)) (hG0 : Tendsto G atTop (𝓝 0)) :
    ‖R 0‖ ≤ (∫ t in Ioi 0, f t) / ν * Real.exp ((∫ t in Ioi 0, a t) / ν) ∧
    ‖G 0‖ ≤ (∫ t in Ioi 0, a t) * ((∫ t in Ioi 0, f t) / ν * Real.exp ((∫ t in Ioi 0, a t) / ν)) +
      ∫ t in Ioi 0, f t := by
  set A := ∫ t in Ioi 0, a t with hA
  set F := ∫ t in Ioi 0, f t with hF
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun t => (hR t).continuousAt
  -- `R` is bounded on `[0, ∞)`
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, 0 ≤ t → ‖R t‖ ≤ B := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hR0.norm.eventually (ge_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hRc.continuousOn
    refine ⟨max B 1, fun t ht => ?_⟩
    rcases le_total t T with h | h
    · exact (hB t ⟨ht, h⟩).trans (le_max_left _ _)
    · exact (hT t h).trans (le_max_right _ _)
  have haR : IntegrableOn (fun t => a t * ‖R t‖) (Ioi 0) := by
    refine (hai.mul_const B).mono' (ha.mul hRc.norm).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 t) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hB t (le_of_lt ht)) (ha0 t)
  have hcore := fun {s : ℝ} (hs : 0 ≤ s) => debye_volterra_core hν hQ hQ0 hR hG hg hgb (haR.add hfi) hR0 hG0 hs
  have hsplit : ∀ s, 0 ≤ s → ∫ t in Ioi s, (a t * ‖R t‖ + f t) = (∫ t in Ioi s, a t * ‖R t‖) + ∫ t in Ioi s, f t :=
    fun s hs => integral_add (haR.mono_set (Ioi_subset_Ioi hs)) (hfi.mono_set (Ioi_subset_Ioi hs))
  have hFs : ∀ s, 0 ≤ s → ∫ t in Ioi s, f t ≤ F := fun s hs =>
    setIntegral_mono_set hfi (Eventually.of_forall hf0) (Eventually.of_forall fun _ hx => Ioi_subset_Ioi hs hx)
  have hAs : ∀ s, 0 ≤ s → ∫ t in Ioi s, a t ≤ A := fun s hs =>
    setIntegral_mono_set hai (Eventually.of_forall ha0) (Eventually.of_forall fun _ hx => Ioi_subset_Ioi hs hx)
  have hF0 : 0 ≤ F := setIntegral_nonneg measurableSet_Ioi fun t _ => hf0 t
  -- Gronwall from every starting point
  have key : ∀ c, 0 ≤ c → ‖R c‖ ≤ F / ν * Real.exp (A / ν) := fun c hc => by
    have h := backward_gronwall (m := fun t => ‖R (c + t)‖) (k := fun t => a (c + t) / ν) (A := F / ν) (B := B)
      (hRc.norm.comp (by fun_prop)) ((ha.comp (by fun_prop)).div_const _) (fun s => div_nonneg (ha0 _) hν.le)
      (fun s => norm_nonneg _) ?_ (fun s hs => hB _ (by linarith)) (fun s hs => ?_)
    · rw [add_zero, setIntegral_Ioi_add_left (fun t => a t / ν) 0 c, add_zero, integral_div] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      exact div_le_div_of_nonneg_right (hAs c hc) hν.le
    · have := (measurePreserving_add_left volume c).integrableOn_comp_preimage (measurableEmbedding_addLeft c)
        (f := fun t => a t / ν) (s := Ioi c)
      rw [show (fun t => c + t) ⁻¹' Ioi c = Ioi 0 by ext t; simp] at this
      exact this.2 ((hai.mono_set (Ioi_subset_Ioi hc)).div_const ν)
    · have h1 := (hcore (s := c + s) (by linarith)).1
      rw [hsplit _ (by linarith), add_div] at h1
      rw [setIntegral_Ioi_add_left (fun t => a t / ν * ‖R t‖) s c]
      have e : ∫ t in Ioi (c + s), a t / ν * ‖R t‖ = (∫ t in Ioi (c + s), a t * ‖R t‖) / ν := by
        rw [← integral_div]; congr 1; funext t; ring
      rw [e]
      have := div_le_div_of_nonneg_right (hFs (c + s) (by linarith)) hν.le
      linarith
  refine ⟨key 0 le_rfl, ?_⟩
  have h2 := (hcore (s := 0) le_rfl).2
  rw [hsplit 0 le_rfl] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  rw [hA, ← integral_mul_const]
  refine setIntegral_mono_on haR (hai.mul_const _) measurableSet_Ioi fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (key t (le_of_lt ht)) (ha0 t)

end Volterra

/-! ### Coordinates -/

/-- `q = (1 + z²)^{½}`, `z = eʷ`. -/
noncomputable def debyeQC (w : ℂ) : ℂ := (1 + cexp (2 * w)) ^ (1 / 2 : ℂ)

/-- `m = (1 + z²)^{¼}`. -/
noncomputable def debyeMC (w : ℂ) : ℂ := (1 + cexp (2 * w)) ^ (1 / 4 : ℂ)

/-- `η = q + w − ln(1 + q)`. -/
noncomputable def debyeEtaC (w : ℂ) : ℂ := debyeQC w + w - log (1 + debyeQC w)

section Coord

variable {w : ℂ} (hw : |w.im| < π / 2)
include hw

theorem one_add_exp_mem_slit : 1 + cexp (2 * w) ∈ slitPlane := by
  obtain ⟨l, u⟩ := abs_lt.1 hw
  have e1 : (2 * w).re = 2 * w.re := by simp
  have e2 : (2 * w).im = 2 * w.im := by simp
  rw [mem_slitPlane_iff]
  rcases eq_or_ne w.im 0 with h | h
  · left; rw [add_re, one_re, exp_re, e1, e2, h, mul_zero, Real.cos_zero]; positivity
  · right; rw [add_im, one_im, exp_im, e1, e2, zero_add]
    refine mul_ne_zero (Real.exp_pos _).ne' ?_
    rcases lt_or_gt_of_ne h with h | h
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

theorem debyeQC_sq : debyeQC w ^ 2 = 1 + cexp (2 * w) ∧ debyeMC w ^ 2 = debyeQC w := by
  have h0 := slitPlane_ne_zero (one_add_exp_mem_slit hw)
  constructor
  · rw [debyeQC, sq, ← cpow_add _ _ h0]; norm_num
  · rw [debyeMC, debyeQC, sq, ← cpow_add _ _ h0]; norm_num

theorem debyeQC_re_pos : 0 < (debyeQC w).re := by
  have hs := one_add_exp_mem_slit hw
  have h0 := slitPlane_ne_zero hs
  rw [debyeQC, cpow_def_of_ne_zero h0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (log (1 + cexp (2 * w)) * (1 / 2)).im = arg (1 + cexp (2 * w)) / 2 := by
    rw [show log (1 + cexp (2 * w)) * (1 / 2) = ((1 / 2 : ℝ) : ℂ) * log (1 + cexp (2 * w)) by push_cast; ring, im_ofReal_mul,
      log_im]; ring
  rw [e]
  have h1 := neg_pi_lt_arg (1 + cexp (2 * w))
  have h2 := lt_of_le_of_ne (arg_le_pi _) (slitPlane_arg_ne_pi hs)
  constructor <;> linarith

theorem debyeQC_ne : debyeQC w ≠ 0 ∧ debyeMC w ≠ 0 ∧ 1 + debyeQC w ≠ 0 := by
  have h := debyeQC_re_pos hw
  have h1 : debyeQC w ≠ 0 := fun e => by rw [e, zero_re] at h; exact lt_irrefl _ h
  refine ⟨h1, fun e => h1 ?_, fun e => ?_⟩
  · rw [← (debyeQC_sq hw).2, e]; ring
  · have := congrArg re e; rw [add_re, one_re, zero_re] at this; linarith

theorem hasDerivAt_debyeQC : HasDerivAt debyeQC ((debyeQC w ^ 2 - 1) / debyeQC w) w ∧
    HasDerivAt debyeMC ((debyeQC w ^ 2 - 1) / (2 * debyeQC w * debyeMC w)) w := by
  have hs := one_add_exp_mem_slit hw
  have h0 := slitPlane_ne_zero hs
  obtain ⟨n1, n2, _⟩ := debyeQC_ne hw
  obtain ⟨s1, s2⟩ := debyeQC_sq hw
  have hd : HasDerivAt (fun w : ℂ => 1 + cexp (2 * w)) (cexp (2 * w) * 2) w :=
    ((((hasDerivAt_id' w).const_mul 2).cexp).const_add 1).congr_deriv (by ring)
  have hx : cexp (2 * w) = debyeQC w ^ 2 - 1 := by rw [s1]; ring
  constructor
  · refine (hd.cpow_const (c := 1 / 2) hs).congr_deriv ?_
    rw [cpow_sub _ _ h0, cpow_one, ← debyeQC, ← s1, hx]; field_simp
  · refine (hd.cpow_const (c := 1 / 4) hs).congr_deriv ?_
    rw [cpow_sub _ _ h0, cpow_one, ← debyeMC, ← s1, hx, ← s2]
    field_simp; ring

theorem hasDerivAt_debyeEtaC : HasDerivAt debyeEtaC (debyeQC w) w := by
  obtain ⟨n1, _, n3⟩ := debyeQC_ne hw
  have hs : 1 + debyeQC w ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; rw [add_re, one_re]; linarith [debyeQC_re_pos hw]
  refine (((hasDerivAt_debyeQC hw).1.add (hasDerivAt_id' w)).sub
    (((hasDerivAt_debyeQC hw).1.const_add 1).clog hs)).congr_deriv ?_
  field_simp; ring

omit hw in
/-- `|1 + z²| ≥ sin δ (1 + |z|²)`, `|ph z| ≤ ½π − δ`. -/
theorem norm_one_add_exp_ge {δ : ℝ} (hδ : 0 < δ) (hwδ : |w.im| ≤ π / 2 - δ) :
    Real.sin δ * (1 + Real.exp (2 * w.re)) ≤ ‖1 + cexp (2 * w)‖ := by
  have hπ := Real.pi_pos
  have hs0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [abs_nonneg w.im])
  set ρ := Real.exp (2 * w.re) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hc : 2 * Real.sin δ ^ 2 - 1 ≤ Real.cos (2 * w.im) := by
    have h := cos_ge_sin_of_abs_le hδ.le hwδ
    rw [Real.cos_two_mul]; nlinarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have e1 : (2 * w).re = 2 * w.re := by simp
  have e2 : (2 * w).im = 2 * w.im := by simp
  rw [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, exp_re, exp_im, e1, e2, ← hρ, zero_add]
  have h1 := Real.sin_sq_add_cos_sq (2 * w.im)
  have h2 : Real.sin δ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (Real.cos δ)]
  have h3 := mul_le_mul_of_nonneg_left hc hρ0.le
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (1 - ρ))]

end Coord

/-! ### Coefficients -/

/-- `U_k′(p)`. -/
noncomputable def debyeUCD (k : ℕ) (p : ℂ) : ℂ := ((derivative (debyeUPoly k)).map (algebraMap ℝ ℂ)).eval p

/-- `dp/dη = −p²(1 − p²)`. -/
noncomputable def debyeHC (p : ℂ) : ℂ := -(p ^ 2 * (1 - p ^ 2))

/-- `ψ = ¼(1 − 5p²)·dp/dη`. -/
noncomputable def debyePsiC (p : ℂ) : ℂ := 1 / 4 * (1 - 5 * p ^ 2) * debyeHC p

theorem hasDerivAt_debyeUC (k : ℕ) (p : ℂ) : HasDerivAt (debyeUC k) (debyeUCD k p) p := by
  have := ((debyeUPoly k).map (algebraMap ℝ ℂ)).hasDerivAt p
  rwa [derivative_map] at this

theorem debyeUC_zero (p : ℂ) : debyeUC 0 p = 1 := by simp [debyeUC, debyeUPoly_zero]

theorem debyeUCD_zero (p : ℂ) : debyeUCD 0 p = 0 := by simp [debyeUCD, debyeUPoly_zero]

theorem debyeUC_succ_zero (k : ℕ) : debyeUC (k + 1) 0 = 0 := by
  have h := debyeUC_ofReal (k + 1) 0
  rw [ofReal_zero, debyeU_zero_at, ofReal_zero] at h; exact h

/-- `d(U_k′h)/dη = ψU_k − 2U_{k+1}′h` (10.41.9). -/
theorem hasDerivAt_debyeUCD_mul (k : ℕ) (p : ℂ) :
    HasDerivAt (fun p => debyeUCD k p * debyeHC p) (1 / 4 * (1 - 5 * p ^ 2) * debyeUC k p - 2 * debyeUCD (k + 1) p) p := by
  set P := (X ^ 2 * (1 - X ^ 2) * derivative (debyeUPoly k)).map (algebraMap ℝ ℂ) with hP
  have h1 : (fun p => debyeUCD k p * debyeHC p) = fun p => -P.eval p := by
    funext p
    simp only [hP, debyeUCD, debyeHC, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
      eval_mul, eval_sub, eval_pow, eval_X, eval_one]
    ring
  have h2 := congrArg (fun Q : ℝ[X] => (Q.map (algebraMap ℝ ℂ)).eval p) (derivative_debyeUPoly_succ k)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, map_C,
    eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_C] at h2
  rw [h1]
  refine (P.hasDerivAt p).neg.congr_deriv ?_
  rw [hP, derivative_map, debyeUCD, debyeUC, h2]
  have c1 : (algebraMap ℝ ℂ) (1 / 2) = 1 / 2 := by simp
  have c2 : (algebraMap ℝ ℂ) (1 / 8) = 1 / 8 := by simp
  have c3 : (algebraMap ℝ ℂ) 5 = 5 := by simp
  rw [c1, c2, c3]
  ring

/-- `T = ∑_{k<n}(−σ)^kU_k(p)/ν^k`. -/
noncomputable def debyeTC (σ : ℂ) (n : ℕ) (ν p : ℂ) : ℂ := ∑ k ∈ Finset.range n, (-σ) ^ k * debyeUC k p / ν ^ k

/-- `dT/dη`. -/
noncomputable def debyeT1C (σ : ℂ) (n : ℕ) (ν p : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, (-σ) ^ k * (debyeUCD k p * debyeHC p) / ν ^ k

/-- `d²T/dη²`. -/
noncomputable def debyeT2C (σ : ℂ) (n : ℕ) (ν p : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, (-σ) ^ k * ((1 / 4 * (1 - 5 * p ^ 2) * debyeUC k p - 2 * debyeUCD (k + 1) p) * debyeHC p) / ν ^ k

/-- `T″ − 2σνT′ − ψT = −2(−σ)^NU_{N+1}′(p)h(p)/ν^N`, `n = N + 1` terms. -/
theorem debyeC_residual {σ ν : ℂ} (hσ : σ ^ 2 = 1) (hν : ν ≠ 0) (N : ℕ) (p : ℂ) :
    debyeT2C σ (N + 1) ν p = 2 * σ * ν * debyeT1C σ (N + 1) ν p + debyePsiC p * debyeTC σ (N + 1) ν p -
      2 * (-σ) ^ N * (debyeUCD (N + 1) p * debyeHC p) / ν ^ N := by
  induction N with
  | zero =>
    simp only [debyeT2C, debyeT1C, debyeTC, zero_add, Finset.sum_range_one, pow_zero, debyeUC_zero, debyeUCD_zero, debyePsiC]
    ring
  | succ N ih =>
    have h2 : debyeT2C σ (N + 1 + 1) ν p = debyeT2C σ (N + 1) ν p + (-σ) ^ (N + 1) *
        ((1 / 4 * (1 - 5 * p ^ 2) * debyeUC (N + 1) p - 2 * debyeUCD (N + 1 + 1) p) * debyeHC p) / ν ^ (N + 1) :=
      Finset.sum_range_succ _ _
    have h1 : debyeT1C σ (N + 1 + 1) ν p = debyeT1C σ (N + 1) ν p +
        (-σ) ^ (N + 1) * (debyeUCD (N + 1) p * debyeHC p) / ν ^ (N + 1) := Finset.sum_range_succ _ _
    have h0 : debyeTC σ (N + 1 + 1) ν p = debyeTC σ (N + 1) ν p + (-σ) ^ (N + 1) * debyeUC (N + 1) p / ν ^ (N + 1) :=
      Finset.sum_range_succ _ _
    have ht : ν * ((-σ) ^ (N + 1) * (debyeUCD (N + 1) p * debyeHC p) / ν ^ (N + 1)) =
        -σ * ((-σ) ^ N * (debyeUCD (N + 1) p * debyeHC p) / ν ^ N) := by
      rw [pow_succ ν, pow_succ (-σ)]; field_simp
    rw [h2, h1, h0, ih, debyePsiC]
    linear_combination (2 * ((-σ) ^ N * (debyeUCD (N + 1) p * debyeHC p) / ν ^ N)) * hσ - 2 * σ * ht

/-! ### The two systems -/

section Systems

variable {ν : ℝ} {u u1 : ℂ → ℂ}

/-- `Y = ce^{σνη}mu`. -/
noncomputable def debyeYC (σ c ν : ℂ) (u : ℂ → ℂ) (w : ℂ) : ℂ := c * cexp (σ * ν * debyeEtaC w) * (debyeMC w * u w)

/-- `dY/dη`. -/
noncomputable def debyeY1C (σ c ν : ℂ) (u u1 : ℂ → ℂ) (w : ℂ) : ℂ := c * cexp (σ * ν * debyeEtaC w) *
  (u1 w / debyeMC w + (debyeQC w ^ 2 - 1) * u w / (2 * debyeQC w ^ 2 * debyeMC w) + σ * ν * debyeMC w * u w)

theorem hasDerivAt_debyeYC {σ c : ℂ} (hσ : σ ^ 2 = 1) {w : ℂ} (hw : |w.im| < π / 2) (hu : HasDerivAt u (u1 w) w)
    (hu1 : HasDerivAt u1 ((ν : ℂ) ^ 2 * debyeQC w ^ 2 * u w) w) :
    HasDerivAt (debyeYC σ c ν u) (debyeQC w * debyeY1C σ c ν u u1 w) w ∧
    HasDerivAt (debyeY1C σ c ν u u1)
      (debyeQC w * (2 * σ * ν * debyeY1C σ c ν u u1 w + debyePsiC (debyeQC w)⁻¹ * debyeYC σ c ν u w)) w := by
  obtain ⟨n1, n2, _⟩ := debyeQC_ne hw
  obtain ⟨_, s2⟩ := debyeQC_sq hw
  obtain ⟨dq, dm⟩ := hasDerivAt_debyeQC hw
  have dE : HasDerivAt (fun w => c * cexp (σ * ν * debyeEtaC w)) (c * cexp (σ * ν * debyeEtaC w) * (σ * ν * debyeQC w)) w :=
    (((hasDerivAt_debyeEtaC hw).const_mul (σ * (ν : ℂ))).cexp.const_mul c).congr_deriv (by ring)
  constructor
  · refine (dE.mul (dm.mul hu)).congr_deriv ?_
    rw [debyeY1C]
    simp only [Pi.mul_apply]
    generalize cexp (σ * ν * debyeEtaC w) = E
    rw [← s2] at n1 ⊢
    field_simp
    ring
  · have d1 := ((hu1.div dm n2).add (((((dq.pow 2).sub_const 1).mul hu)).div (((dq.pow 2).const_mul 2).mul dm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 n1)) n2))).add ((dm.const_mul (σ * (ν : ℂ))).mul hu)
    refine (dE.mul d1).congr_deriv ?_
    rw [debyeY1C, debyeYC, debyePsiC, debyeHC]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.div_apply]
    generalize cexp (σ * ν * debyeEtaC w) = E
    rw [← s2] at n1 ⊢
    field_simp
    ring_nf
    rw [show σ ^ 2 = 1 from hσ]
    ring

theorem hasDerivAt_debyePC {w : ℂ} (hw : |w.im| < π / 2) :
    HasDerivAt (fun w => (debyeQC w)⁻¹) (debyeQC w * debyeHC (debyeQC w)⁻¹) w := by
  obtain ⟨n1, _, _⟩ := debyeQC_ne hw
  refine ((hasDerivAt_debyeQC hw).1.inv n1).congr_deriv ?_
  rw [debyeHC]; field_simp

theorem hasDerivAt_debyeTC (σ : ℂ) (n : ℕ) (c : ℂ) {w : ℂ} (hw : |w.im| < π / 2) :
    HasDerivAt (fun w => debyeTC σ n c (debyeQC w)⁻¹) (debyeQC w * debyeT1C σ n c (debyeQC w)⁻¹) w ∧
    HasDerivAt (fun w => debyeT1C σ n c (debyeQC w)⁻¹) (debyeQC w * debyeT2C σ n c (debyeQC w)⁻¹) w := by
  have dp := hasDerivAt_debyePC hw
  constructor
  · have : HasDerivAt (debyeTC σ n c)
        (∑ k ∈ Finset.range n, (-σ) ^ k * debyeUCD k (debyeQC w)⁻¹ / c ^ k) (debyeQC w)⁻¹ :=
      HasDerivAt.fun_sum fun k _ => ((hasDerivAt_debyeUC k _).const_mul _).div_const _
    refine (this.comp w dp).congr_deriv ?_
    rw [debyeT1C, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · have : HasDerivAt (debyeT1C σ n c) (∑ k ∈ Finset.range n, (-σ) ^ k *
        (1 / 4 * (1 - 5 * (debyeQC w)⁻¹ ^ 2) * debyeUC k (debyeQC w)⁻¹ - 2 * debyeUCD (k + 1) (debyeQC w)⁻¹) / c ^ k)
        (debyeQC w)⁻¹ :=
      HasDerivAt.fun_sum fun k _ => ((hasDerivAt_debyeUCD_mul k _).const_mul _).div_const _
    refine (this.comp w dp).congr_deriv ?_
    rw [debyeT2C, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

end Systems

end Azurite.DLMF
