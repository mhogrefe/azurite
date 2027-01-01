/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section42
public import Azurite.Texts.DLMF.Chapter10.Section68

@[expose] public section

/-!
# DLMF §10.68(iv): the phases of the Kelvin functions at `x = 0`

DLMF: the values `φ_1(0) = 5π/4` and `lim_{x→∞}(φ_1(x) + x/√2) = −5π/8` of Young and Kirk belong to different branches;
"numerical tabulations show that if the second of these equations applies and `φ_1(x)` is continuous, then `φ_1(0) = −¾π`".
Here this is proved (`dlmf_10_68_iv`), and in general `φ_ν(0+) = −¾νπ` for `ν ≥ 0` (`tendsto_kelvinPhaseN_zero`, `…_zero_zero`),
`θ_ν(0+) = ¾νπ` for `ν > −1` (`tendsto_kelvinTheta_zero`), with the branches of 10.68.18 and 10.68.21.

Proof: `F = K_ν` or `I_ν` has no zeros in the right half plane and is positive on the positive axis, so there is a continuous
phase `Λ` of `F(te^{πi/4})` obtained by continuation in `α` from `F(t) > 0` along `te^{iα}`, `0 ≤ α ≤ ¼π`
(`exists_sector_phase`). The behaviour of `F(te^{iα})`, uniform in `α`, gives `Λ` at `∞` and at `0`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem ray_re_pos {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : α ∈ Icc 0 (π / 4)) : 0 < ((t : ℂ) * cexp (α * I)).re := by
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  exact mul_pos ht (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩)

theorem re_cpow_two_inv_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (2⁻¹ : ℂ)).re := by
  rw [← one_div]; exact re_cpow_half_pos_slit hw

/-- Continuation of the phase of `F` from the positive axis to `ph z = ¼π`, and its limits. -/
theorem exists_sector_phase {F : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z) (h0 : ∀ z : ℂ, 0 < z.re → F z ≠ 0)
    (hpos : ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧ F t = r) :
    ∃ Λ : ℝ → ℝ, ContinuousOn Λ (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → F (t * cexp ((π / 4 : ℝ) * I)) = (‖F (t * cexp ((π / 4 : ℝ) * I))‖ : ℂ) * cexp (Λ t * I)) ∧
      ∀ (l : Filter ℝ) (g P : ℝ → ℝ → ℝ), (∀ t, Continuous (g t)) → (∀ t, g t 0 = 0) → (∀ᶠ t in l, 0 < t) →
        (∀ᶠ t in l, ∀ α ∈ Icc 0 (π / 4), 0 < P t α) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in l, ∀ α ∈ Icc 0 (π / 4), ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧
          F (t * cexp (α * I)) = (P t α : ℂ) * cexp (g t α * I) * (1 + ρ)) →
        Tendsto (fun t => Λ t - g t (π / 4)) l (𝓝 0) := by
  have hp := Real.pi_pos
  have hmem : (0 : ℝ) ∈ Icc 0 (π / 4) := ⟨le_rfl, by positivity⟩
  have hmem' : π / 4 ∈ Icc 0 (π / 4) := ⟨by positivity, le_rfl⟩
  obtain ⟨L, hLd, hL⟩ := exists_log_slitPlane (Q := fun w => F (w ^ (2⁻¹ : ℂ)))
    (fun w hw => ((hd _ (re_cpow_two_inv_pos hw)).comp w
      (differentiableAt_id.cpow_const hw)).differentiableWithinAt)
    (fun w hw => h0 _ (re_cpow_two_inv_pos hw))
  have hLF : ∀ z : ℂ, 0 < z.re → cexp (L (z ^ 2)) = F z := fun z hz => by
    rw [hL _ (sq_mem_slitPlane hz), sq_cpow_two_inv hz]
  -- the phase at `te^{iα}`
  set ℓ : ℝ → ℝ → ℝ := fun t α => (L ((t * cexp (α * I)) ^ 2)).im with hℓ
  have hray0 (t : ℝ) : (t : ℂ) * cexp ((0 : ℝ) * I) = t := by simp
  have hFn : ∀ t : ℝ, 0 < t → ∀ α ∈ Icc 0 (π / 4),
      F (t * cexp (α * I)) = (‖F (t * cexp (α * I))‖ : ℂ) * cexp (ℓ t α * I) := fun t ht α hα => by
    rw [← hLF _ (ray_re_pos ht hα), Complex.norm_exp, ofReal_exp, ← Complex.exp_add]
    congr 1; exact (re_add_im _).symm
  have hℓ0 : ∀ t : ℝ, 0 < t → cexp (ℓ t 0 * I) = 1 := fun t ht => by
    have h1 := hFn t ht 0 hmem
    obtain ⟨r, hr, hr'⟩ := hpos t ht
    rw [hray0, hr', norm_real, Real.norm_of_nonneg hr.le] at h1
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') (h1.symm.trans (mul_one _).symm)
  have hLc : ContinuousOn L slitPlane := hLd.continuousOn
  have hct (α : ℝ) (hα : α ∈ Icc 0 (π / 4)) : ContinuousOn (fun t => ℓ t α) (Ioi 0) :=
    continuous_im.comp_continuousOn (hLc.comp (by fun_prop) fun t ht => sq_mem_slitPlane (ray_re_pos ht hα))
  have hcα (t : ℝ) (ht : 0 < t) : ContinuousOn (ℓ t) (Icc 0 (π / 4)) :=
    continuous_im.comp_continuousOn (hLc.comp (by fun_prop) fun α hα => sq_mem_slitPlane (ray_re_pos ht hα))
  clear_value ℓ
  refine ⟨fun t => ℓ t (π / 4) - ℓ t 0, (hct _ hmem').sub (hct _ hmem), fun t ht => ?_, ?_⟩
  · rw [ofReal_sub, sub_mul, Complex.exp_sub, hℓ0 t ht, div_one]
    exact hFn t ht _ hmem'
  intro l g P hg hg0 hl hP h
  -- `Λ(t) = g(t, ¼π) + arg(1 + ρ)`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ t in l, ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧ ℓ t (π / 4) - ℓ t 0 - g t (π / 4) = arg (1 + ρ) := by
    intro ε hε hε2
    filter_upwards [hl, hP, h ε hε] with t ht hPt hρ
    set q : ℝ → ℂ := fun α => F (t * cexp (α * I)) * cexp (-(g t α * I)) with hq
    have hE (x : ℝ) : cexp (x * I) * cexp (-(x * I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hqρ : ∀ α ∈ Icc 0 (π / 4), ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧ q α = (P t α : ℂ) * (1 + ρ) := fun α hα => by
      obtain ⟨ρ, h1, h2⟩ := hρ α hα
      exact ⟨ρ, h1, by rw [hq]; dsimp only; rw [h2]; linear_combination (P t α : ℂ) * (1 + ρ) * hE (g t α)⟩
    have hqs : ∀ α ∈ Icc 0 (π / 4), q α ∈ slitPlane := fun α hα => by
      obtain ⟨ρ, h1, h2⟩ := hqρ α hα
      left
      rw [h2, re_ofReal_mul, add_re, one_re]
      have := neg_abs_le ρ.re
      have := abs_re_le_norm ρ
      exact mul_pos (hPt α hα) (by linarith)
    have hqc : ContinuousOn q (Icc 0 (π / 4)) :=
      ContinuousOn.mul (fun α hα => ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := F) (f := fun α : ℝ => (t : ℂ) * cexp (α * I)) (hd _ (ray_re_pos ht hα)).continuousAt (by fun_prop)))
        (by have := hg t; fun_prop)
    have hz := eq_zero_of_cexp_eq_one_uIcc (f := fun α => ℓ t α - ℓ t 0 - g t α - arg (q α)) (t := π / 4) (T := 0)
      (by
        rw [uIcc_of_ge (by positivity)]
        exact (((hcα t ht).sub continuousOn_const).sub (hg t).continuousOn).sub fun α hα =>
          (continuousAt_arg (hqs α hα)).comp_continuousWithinAt (hqc α hα))
      (by
        rw [uIcc_of_ge (by positivity)]
        intro α hα
        have hF0 := h0 _ (ray_re_pos ht hα)
        have hnF : (‖F (t * cexp (α * I))‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hF0)
        have h1 := norm_mul_exp_arg_mul_I (q α)
        have h2 : ‖q α‖ = ‖F (t * cexp (α * I))‖ := by
          rw [hq]; dsimp only
          rw [norm_mul, show -((g t α : ℂ) * I) = ((-g t α : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
        have h3 : cexp (arg (q α) * I) = cexp (ℓ t α * I) * cexp (-(g t α * I)) := by
          refine mul_left_cancel₀ hnF ?_
          rw [← h2, h1, h2, ← mul_assoc, ← hFn t ht α hα]
        rw [show ((ℓ t α - ℓ t 0 - g t α - arg (q α) : ℝ) : ℂ) * I = ℓ t α * I + -(g t α * I) - ℓ t 0 * I - arg (q α) * I by
          push_cast; ring, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, hℓ0 t ht, div_one, ← h3,
          div_self (Complex.exp_ne_zero _)])
      (by
        obtain ⟨r, hr, hr'⟩ := hpos t ht
        have : q 0 = r := by rw [hq]; dsimp only; rw [hray0, hr', hg0]; simp
        simp only [sub_self, hg0, this, arg_ofReal_of_nonneg hr.le, abs_zero]; exact hp)
    obtain ⟨ρ, h1, h2⟩ := hqρ _ hmem'
    refine ⟨ρ, h1, ?_⟩
    rw [h2, Complex.arg_ofReal_mul (hPt _ hmem')] at hz
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcarg : ContinuousAt (fun ρ : ℂ => arg (1 + ρ)) 0 :=
    ContinuousAt.comp (g := arg) (f := fun ρ : ℂ => 1 + ρ) (continuousAt_arg (by simp)) (by fun_prop)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcarg ε hε
  filter_upwards [key (min (δ / 2) (1 / 2)) (by positivity) (min_le_right _ _)] with t ⟨ρ, h1, h2⟩
  rw [h2]
  have := hδ' (x := ρ) (by rw [dist_zero_right]; exact (h1.trans (min_le_left _ _)).trans_lt (by linarith))
  simpa using this

/-! ### `K_ν` and `I_ν` in the sector `0 ≤ ph z ≤ ¼π` -/

theorem ray_log {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : α ∈ Icc 0 (π / 4)) :
    (t : ℂ) * cexp (α * I) ≠ 0 ∧ log (t * cexp (α * I)) = Real.log t + α * I :=
  kelvin_ray ht (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos])

/-- `x ↦ ½te^{iα}` to the power `μ`. -/
theorem half_ray_cpow {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : α ∈ Icc 0 (π / 4)) (μ : ℝ) :
    (1 / 2 * (t * cexp (α * I))) ^ (μ : ℂ) = (((1 / 2 * t) ^ μ : ℝ) : ℂ) * cexp ((μ * α : ℝ) * I) := by
  have h2 : 0 < 1 / 2 * t := by positivity
  obtain ⟨a, b⟩ := ray_log h2 hα
  rw [show 1 / 2 * ((t : ℂ) * cexp (α * I)) = ((1 / 2 * t : ℝ) : ℂ) * cexp (α * I) by push_cast; ring,
    cpow_def_of_ne_zero a, b, Real.rpow_def_of_pos h2, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- An asymptotic equivalence at `0` with `c(½z)^μ`, `c > 0`, on the rays. -/
theorem sector_zero {F : ℂ → ℂ} {c μ : ℝ} (h : Asymptotics.IsEquivalent (𝓝[≠] 0) F fun z => (c : ℂ) * (1 / 2 * z) ^ (μ : ℂ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ α ∈ Icc 0 (π / 4), ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧
      F (t * cexp (α * I)) = ((c * (1 / 2 * t) ^ μ : ℝ) : ℂ) * cexp ((μ * α : ℝ) * I) * (1 + ρ) := by
  intro ε hε
  obtain ⟨u, hu, hFu⟩ := h.exists_eq_mul
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖u z - 1‖ ≤ ε ∧ F z = u z * ((c : ℂ) * (1 / 2 * z) ^ (μ : ℂ)) := by
    refine Eventually.and ?_ hFu
    filter_upwards [Metric.tendsto_nhds.1 hu ε hε] with z hz
    rw [← dist_eq_norm]; exact hz.le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht α hα
  have hz0 := (ray_log ht.1 hα).1
  obtain ⟨a, b⟩ := hball (show (t : ℂ) * cexp (α * I) ∈ Metric.ball 0 δ ∩ {0}ᶜ from ⟨by
    rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2, hz0⟩)
  refine ⟨u (t * cexp (α * I)) - 1, a, ?_⟩
  rw [b, half_ray_cpow ht.1 hα]; push_cast; ring

theorem eventually_div_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop, B / t ≤ ε :=
  ((tendsto_const_nhds (x := B)).div_atTop tendsto_id).eventually (ge_mem_nhds hε)

/-- `K_ν(te^{iα})`, `t → ∞`, uniformly for `0 ≤ α ≤ ¼π`. -/
theorem besselK_sector_atTop (ν : ℝ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ α ∈ Icc 0 (π / 4), ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧
    besselK ν (t * cexp (α * I)) = ((√(π / (2 * t)) * Real.exp (-(t * Real.cos α)) : ℝ) : ℂ) *
      cexp ((-(α / 2) - t * Real.sin α : ℝ) * I) * (1 + ρ) := by
  intro ε hε
  obtain ⟨B, -, h⟩ := besselKN_uniform |ν|
  filter_upwards [eventually_ge_atTop 1, eventually_div_le B hε] with t ht hB α hα
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨a, b⟩ := ray_log ht0 hα
  obtain ⟨ρ, h1, h2⟩ := h α (by rw [abs_of_nonneg hα.1]; linarith [hα.2, Real.pi_pos]) ν le_rfl t ht
  exact ⟨ρ, h1.trans hB, by rw [← besselKL_log _ a, b, h2, besselKPre_ray _ ht0]⟩

/-- `I_ν(te^{iα})`, `t → ∞`, uniformly for `0 ≤ α ≤ ¼π`. -/
theorem besselI_sector_atTop (ν : ℝ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ α ∈ Icc 0 (π / 4), ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧
    besselI ν (t * cexp (α * I)) = ((√(π / (2 * t)) * Real.exp (t * Real.cos α) / π : ℝ) : ℂ) *
      cexp ((-(α / 2) + t * Real.sin α : ℝ) * I) * (1 + ρ) := by
  have hp := Real.pi_pos
  intro ε hε
  obtain ⟨B, hB0, h⟩ := besselKN_uniform |ν|
  filter_upwards [eventually_ge_atTop 1, eventually_div_le (B + (1 + B)) hε] with t ht hB α hα
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨a, b⟩ := ray_log ht0 hα
  obtain ⟨σ, s1, s2⟩ := h α (by rw [abs_of_nonneg hα.1]; linarith [hα.2]) ν le_rfl t ht
  obtain ⟨τ, t1, t2⟩ := h (α - π) (by rw [abs_of_nonpos (by linarith [hα.2])]; linarith [hα.1]) ν le_rfl t ht
  rw [besselKPre_ray _ ht0] at s2 t2
  rw [Real.cos_sub_pi, Real.sin_sub_pi] at t2
  have hcon := (dlmf_10_34_3 ν (Real.log t + α * I) 0).2
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.exp_zero, one_mul, zero_add] at hcon
  rw [show (Real.log t : ℂ) + α * I - π * I = Real.log t + ((α - π : ℝ) : ℂ) * I by push_cast; ring, t2, s2] at hcon
  set c := Real.cos α
  set s := Real.sin α
  set r := √(π / (2 * t))
  have hr : 0 < r := by positivity
  have hc : 1 / 2 ≤ c := by
    have : Real.cos (π / 4) ≤ c := Real.cos_le_cos_of_nonneg_of_le_pi hα.1 (by linarith) hα.2
    rw [Real.cos_pi_div_four] at this
    have : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  set E : ℂ := cexp ((-(α / 2) + t * s : ℝ) * I) with hE
  set E' : ℂ := cexp ((ν * π - α / 2 - t * s : ℝ) * I) with hE'
  have e1 : cexp ((-((α - π) / 2) - t * -s : ℝ) * I) = I * E := by
    rw [show I * E = cexp (π / 2 * I) * E by rw [Complex.exp_pi_div_two_mul_I], hE, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (ν * π * I) * cexp ((-(α / 2) - t * s : ℝ) * I) = E' := by
    rw [hE', ← Complex.exp_add]; congr 1; push_cast; ring
  have hEn : ‖E‖ = 1 := norm_exp_ofReal_mul_I _
  have hEn' : ‖E'‖ = 1 := norm_exp_ofReal_mul_I _
  have hE0 : E ≠ 0 := by rw [← norm_ne_zero_iff, hEn]; exact one_ne_zero
  have e3 : Real.exp (-(t * c)) = Real.exp (t * c) * Real.exp (-(2 * (t * c))) := by rw [← Real.exp_add]; congr 1; ring
  have hsm : Real.exp (-(2 * (t * c))) ≤ 1 / t := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le ht0 ?_
    have h1 := Real.add_one_le_exp (2 * (t * c))
    have h2 : t * (1 / 2) ≤ t * c := by gcongr
    linarith
  refine ⟨τ + I * Real.exp (-(2 * (t * c))) * (E' / E) * (1 + σ), ?_, ?_⟩
  · refine (norm_add_le _ _).trans (le_trans ?_ hB)
    rw [norm_mul, norm_mul, norm_mul, norm_div, hEn, hEn', norm_I, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, add_div,
      one_mul, div_one, mul_one]
    refine add_le_add t1 ?_
    have : ‖1 + σ‖ ≤ 1 + B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; gcongr; exact s1.trans (div_le_self hB0 ht)
    calc _ ≤ 1 / t * (1 + B) := by gcongr
      _ = _ := by ring
  · rw [← besselIL_log _ a, b, hcon, e1, e3, show -(t * -c) = t * c by ring]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
    have e4 : ((r * Real.exp (t * c) / π : ℝ) : ℂ) = ((r * Real.exp (t * c) : ℝ) : ℂ) / π := by push_cast; rfl
    have e5 : ((r * (Real.exp (t * c) * Real.exp (-(2 * (t * c)))) : ℝ) : ℂ) =
        ((r * Real.exp (t * c) : ℝ) : ℂ) * (Real.exp (-(2 * (t * c))) : ℝ) := by push_cast; ring
    rw [e4, e5]
    generalize ((r * Real.exp (t * c) : ℝ) : ℂ) = A at *
    generalize ((Real.exp (-(2 * (t * c))) : ℝ) : ℂ) = q at *
    rw [show cexp (ν * π * I) * (A * q * cexp ((-(α / 2) - t * s : ℝ) * I) * (1 + σ)) = A * q * E' * (1 + σ) by
      rw [← e2]; ring]
    clear_value E E'
    field_simp
    linear_combination -(A * E * (1 + τ)) * I_sq

theorem besselI_ne_zero_of_re_pos {ν : ℝ} (hν : -1 ≤ ν) {z : ℂ} (hz : 0 < z.re) : besselI ν z ≠ 0 := fun h => by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have := dlmf_10_21_i_real_J hν (mul_ne_zero I_ne_zero hz0) (by rw [besselJ_I_mul hz, h, mul_zero])
  rw [I_mul_im] at this
  exact hz.ne' this

/-! ### The phases at `0` -/

theorem tendsto_line {s c a b : ℝ} {Λ : ℝ → ℝ} {f : ℝ → ℝ} (h : Tendsto (fun t => Λ t - f t) atTop (𝓝 0))
    (hf : ∀ t, f t + a = s * t + c) (hb : b = a) : Tendsto (fun t => Λ t + b - (s * t + c)) atTop (𝓝 0) :=
  h.congr fun t => by rw [← hf, hb]; ring

/-- `φ_ν = Λ − ½νπ`, `Λ` the phase of `K_ν(te^{πi/4})` continued from the positive axis; every real `ν`. -/
theorem exists_kelvinPhaseN_sector (ν : ℝ) : ∃ Λ : ℝ → ℝ, (∀ t : ℝ, 0 < t → kelvinPhaseN ν t = Λ t + -(ν * π / 2)) ∧
    ∀ (l : Filter ℝ) (g P : ℝ → ℝ → ℝ), (∀ t, Continuous (g t)) → (∀ t, g t 0 = 0) → (∀ᶠ t in l, 0 < t) →
      (∀ᶠ t in l, ∀ α ∈ Icc 0 (π / 4), 0 < P t α) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in l, ∀ α ∈ Icc 0 (π / 4), ∃ ρ : ℂ, ‖ρ‖ ≤ ε ∧
        besselK ν (t * cexp (α * I)) = (P t α : ℂ) * cexp (g t α * I) * (1 + ρ)) →
      Tendsto (fun t => Λ t - g t (π / 4)) l (𝓝 0) := by
  have hp := Real.pi_pos
  obtain ⟨c1, s1, -, -⟩ := cos_sin_quarter
  have hne : ∀ z : ℂ, 0 < z.re → besselK ν z ≠ 0 := fun z hz =>
    dlmf_10_42_K_ne_zero ν (fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz) (abs_arg_le_pi_div_two_iff.2 hz.le)
  obtain ⟨Λ, hc, hph, hlim⟩ := exists_sector_phase (fun z hz => (hasDerivAt_besselK ν hz).differentiableAt) hne
    (fun t ht => ⟨besselKr ν t, besselKr_pos ν ht, (besselKr_eq ν ht).symm⟩)
  have hinf := hlim atTop (fun t α => -(α / 2) - t * Real.sin α) (fun t α => √(π / (2 * t)) * Real.exp (-(t * Real.cos α)))
    (fun t => by fun_prop) (fun t => by simp) (eventually_gt_atTop 0)
    (by filter_upwards [eventually_gt_atTop 0] with t ht α _; positivity) (besselK_sector_atTop ν)
  refine ⟨Λ, fun x hx => ?_, hlim⟩
  refine phaseOf_eq (Θ := fun t => Λ t + -(ν * π / 2)) ⟨?_, fun t ht => ?_, fun t ht => kelvinK_ne_zero ν (hx.trans_le ht), ?_⟩ le_rfl
  · exact (hc.mono fun t ht => hx.trans_le ht).add continuousOn_const
  · have h1 := hph t (hx.trans_le ht)
    rw [show (((π / 4 : ℝ) : ℂ)) = π / 4 by push_cast; rfl] at h1
    have e : cexp (-(ν * π * I / 2)) = cexp ((-(ν * π / 2) : ℝ) * I) := by congr 1; push_cast; ring
    have h2 : kelvinK ν t = cexp ((-(ν * π / 2) : ℝ) * I) * besselK ν (t * cexp (π / 4 * I)) := by rw [kelvinK, e]
    rw [h2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    nth_rw 1 [h1]
    rw [ofReal_add, add_mul, Complex.exp_add]; ring
  · exact tendsto_line (a := -(ν * π / 2)) hinf (fun t => by rw [s1]; ring) rfl

/-- `φ_0(0+) = 0`: `K_0(z) ∼ −ln z` (10.30.3). -/
theorem tendsto_kelvinPhaseN_zero_zero : Tendsto (kelvinPhaseN 0) (𝓝[>] 0) (𝓝 0) := by
  have hp := Real.pi_pos
  obtain ⟨Λ, hφ, hlim⟩ := exists_kelvinPhaseN_sector 0
  have hzero := hlim (𝓝[>] 0) (fun _ _ => 0) (fun t _ => -Real.log t) (fun t => by fun_prop) (fun t => rfl) self_mem_nhdsWithin
    (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht α _
      exact neg_pos.2 (Real.log_neg ht.1 ht.2)) (by
    intro ε hε
    obtain ⟨u, hu, hFu⟩ := dlmf_10_30_3.exists_eq_mul
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖u z - 1‖ ≤ min 1 (ε / 2) ∧ besselK 0 z = u z * -log z := by
      refine Eventually.and ?_ hFu
      filter_upwards [Metric.tendsto_nhds.1 hu (min 1 (ε / 2)) (by positivity)] with z hz
      rw [← dist_eq_norm]; exact hz.le
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hlog : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.log t < -(1 + 4 / ε) :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
    filter_upwards [Ioo_mem_nhdsGT hδ, hlog] with t ht hl α hα
    obtain ⟨hz0, hz1⟩ := ray_log ht.1 hα
    obtain ⟨a, b⟩ := hball (show (t : ℂ) * cexp (α * I) ∈ Metric.ball 0 δ ∩ {0}ᶜ from ⟨by
      rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2, hz0⟩)
    set U := u (t * cexp (α * I))
    set l := Real.log t
    have hl0 : l < 0 := hl.trans (neg_neg_of_pos (by positivity))
    have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0.ne
    refine ⟨(U - 1) + U * (α / l) * I, ?_, ?_⟩
    · have hU : ‖U‖ ≤ 2 := by
        calc ‖U‖ = ‖(U - 1) + 1‖ := by ring_nf
          _ ≤ ‖U - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; gcongr; exact a.trans (min_le_left _ _)
          _ = 2 := by norm_num
      have hq : ‖(α / l : ℂ)‖ ≤ ε / 4 := by
        rw [norm_div, norm_real, norm_real, Real.norm_of_nonneg hα.1, Real.norm_of_nonpos hl0.le, div_le_iff₀ (by linarith)]
        have h2 : α ≤ 1 := by linarith [hα.2, Real.pi_lt_four]
        have h3 : ε / 4 * (4 / ε) = 1 := by field_simp
        nlinarith
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_I, mul_one]
      calc _ ≤ ε / 2 + 2 * (ε / 4) := by gcongr; exact a.trans (min_le_right _ _)
        _ = ε := by ring
    · rw [ofReal_zero, zero_mul, Complex.exp_zero, b, hz1]; push_cast; field_simp; ring)
  simp only [sub_zero] at hzero
  refine hzero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hφ t ht]; ring

/-- `φ_ν(0+) = −¾νπ`, `ν > 0`. -/
theorem tendsto_kelvinPhaseN_zero {ν : ℝ} (hν : 0 < ν) : Tendsto (kelvinPhaseN ν) (𝓝[>] 0) (𝓝 (-(3 / 4 * ν * π))) := by
  have hp := Real.pi_pos
  obtain ⟨Λ, hφ, hlim⟩ := exists_kelvinPhaseN_sector ν
  have hzero := hlim (𝓝[>] 0) (fun _ α => -ν * α) (fun t _ => 1 / 2 * Real.Gamma ν * (1 / 2 * t) ^ (-ν))
    (fun t => by fun_prop) (fun t => by simp) self_mem_nhdsWithin
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht α _
      have : 0 < t := ht
      have := Real.Gamma_pos_of_pos hν
      positivity)
    (sector_zero (by
      have := dlmf_10_30_2 (ν := ν) (by rwa [ofReal_re])
      rw [Complex.Gamma_ofReal] at this
      push_cast; exact this))
  have h := hzero.add_const (-(3 / 4 * ν * π))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hφ t ht]; ring

/-- `θ_ν(0+) = ¾νπ`, `ν > −1`. -/
theorem tendsto_kelvinTheta_zero {ν : ℝ} (hν : -1 < ν) : Tendsto (kelvinTheta ν) (𝓝[>] 0) (𝓝 (3 / 4 * ν * π)) := by
  have hp := Real.pi_pos
  obtain ⟨c1, s1, -, -⟩ := cos_sin_quarter
  obtain ⟨Λ, hc, hph, hlim⟩ := exists_sector_phase (fun z hz => (hasDerivAt_besselI ν hz).1.differentiableAt)
    (fun z hz => besselI_ne_zero_of_re_pos hν.le hz)
    (fun t ht => ⟨(besselI ν t).re, besselI_pos hν ht, by rw [besselI_ofReal ν ht, ofReal_re]⟩)
  have hinf := hlim atTop (fun t α => -(α / 2) + t * Real.sin α) (fun t α => √(π / (2 * t)) * Real.exp (t * Real.cos α) / π)
    (fun t => by fun_prop) (fun t => by simp) (eventually_gt_atTop 0)
    (by filter_upwards [eventually_gt_atTop 0] with t ht α _; positivity) (besselI_sector_atTop ν)
  have hΓ : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hzero := hlim (𝓝[>] 0) (fun _ α => ν * α) (fun t _ => (Real.Gamma (ν + 1))⁻¹ * (1 / 2 * t) ^ ν)
    (fun t => by fun_prop) (fun t => by simp) self_mem_nhdsWithin
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht α _
      have : 0 < t := ht
      positivity)
    (sector_zero (by
      have := dlmf_10_30_1 (ν := ν) (fun n h => by
        have h' : ν = -((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
      rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal] at this
      push_cast at this ⊢
      simpa only [div_eq_inv_mul] using this))
  -- `θ_ν = Λ + ½νπ`
  have hθ : ∀ t : ℝ, 0 < t → kelvinTheta ν t = Λ t + ν * π / 2 := fun x hx => by
    refine phaseOf_eq (Θ := fun t => Λ t + ν * π / 2) ⟨?_, fun t ht => ?_, fun t ht => kelvinJ_ne_zero hν.le (hx.trans_le ht), ?_⟩ le_rfl
    · exact (hc.mono fun t ht => hx.trans_le ht).add continuousOn_const
    · have ht0 := hx.trans_le ht
      have h1 := hph t ht0
      have e : cexp (ν * π * I / 2) = cexp ((ν * π / 2 : ℝ) * I) := by congr 1; push_cast; ring
      have h2 : kelvinJ ν t = cexp ((ν * π / 2 : ℝ) * I) * besselI ν (t * cexp ((π / 4 : ℝ) * I)) := by
        rw [← e, ← besselJ_I_mul (ray_re_pos ht0 ⟨by positivity, le_rfl⟩), kelvinJ]
        congr 1
        have e3 : cexp (3 * π / 4 * I) = I * cexp ((π / 4 : ℝ) * I) := by
          calc _ = cexp (π / 2 * I) * cexp ((π / 4 : ℝ) * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
            _ = _ := by rw [Complex.exp_pi_div_two_mul_I]
        rw [e3]; ring
      rw [h2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      nth_rw 1 [h1]
      rw [ofReal_add, add_mul, Complex.exp_add]; ring
    · exact tendsto_line (a := ν * π / 2) hinf (fun t => by rw [s1]; ring) rfl
  have h := hzero.add_const (3 / 4 * ν * π)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hθ t ht]; ring

/-- **§10.68(iv)**: `φ_1(x) + x/√2 → −⅝π` as `x → ∞`, and `φ_1(x) → −¾π` as `x → 0+`. -/
theorem dlmf_10_68_iv : Tendsto (fun x => kelvinPhaseN 1 x + x / √2) atTop (𝓝 (-(5 / 8 * π))) ∧
    Tendsto (kelvinPhaseN 1) (𝓝[>] 0) (𝓝 (-(3 / 4 * π))) := by
  refine ⟨?_, by simpa using tendsto_kelvinPhaseN_zero one_pos⟩
  have h := (kelvinPhaseN_spec 1 one_pos).1.2.2.2.add_const (-(5 / 8 * π))
  rw [zero_add] at h
  exact h.congr fun x => by ring

end Azurite.DLMF
