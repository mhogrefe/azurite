/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Mellin
public import Azurite.Texts.DLMF.Chapter9.Section7AiDReal
public import Azurite.Texts.DLMF.Chapter7.Section11

@[expose] public section

/-!
# DLMF §9.10(v): Laplace transforms of `Ai` — decay and the one-sided transform

`Ai` and `Ai′` decay like `e^{−⅔t^{3/2}}` on `[0, ∞)`, faster than every exponential
(`airyAi_exp_le`, `airyAiD_exp_le`), so `G(q) = ∫₀^∞ e^{−qt} Ai(t) dt` is entire, and two
integrations by parts with `Ai″ = tAi` give `G′(q) = Ai′(0) + qAi(0) − q²G(q)`.
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Decay -/

/-- `at − ⅔t^{3/2} ≤ a³/3` for `t ≥ 0` (`(a − u)²(a + 2u) ≥ 0`, `u = √t`). -/
theorem linear_sub_three_halves_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    a * t - 2 / 3 * t ^ (3 / 2 : ℝ) ≤ a ^ 3 / 3 := by
  set u := Real.sqrt t with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg t
  have ht2 : t = u ^ 2 := (Real.sq_sqrt ht).symm
  have ht3 : t ^ (3 / 2 : ℝ) = u ^ 3 := by
    rw [ht2, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]; norm_num
  rw [ht3, ht2]
  nlinarith [mul_nonneg (sq_nonneg (a - u)) (by positivity : 0 ≤ a + 2 * u)]

theorem airyAi_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Airy.Ai t := by
  rcases ht.lt_or_eq with h | h
  · exact (dlmf_9_7_15_Ai h).1
  · subst h; rw [Airy.Ai_zero]; exact Airy.c₁_pos.le

/-- The constant `K = c₁ + c₂ + 1` in the decay bounds. -/
noncomputable def airyDecayK : ℝ := Airy.c₁ + Airy.c₂ + 1

theorem one_le_airyDecayK : 1 ≤ airyDecayK := by
  have := Airy.c₁_pos; have := Airy.c₂_pos; unfold airyDecayK; linarith

theorem airyAi_le_exp {t : ℝ} (ht : 0 ≤ t) :
    Airy.Ai t ≤ airyDecayK * Real.exp (1 - 2 / 3 * t ^ (3 / 2 : ℝ)) := by
  have hK := one_le_airyDecayK
  rcases le_or_gt t 1 with h1 | h1
  · have hc := airyAi_le_c₁ ht
    have : 1 ≤ Real.exp (1 - 2 / 3 * t ^ (3 / 2 : ℝ)) := by
      apply Real.one_le_exp
      have : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht h1 (by norm_num)
      linarith
    have := Airy.c₂_pos
    unfold airyDecayK at *
    nlinarith
  · obtain ⟨-, h⟩ := dlmf_9_7_15_Ai (by linarith : 0 < t)
    refine h.trans ?_
    rw [airyAiPref, airyXi]
    have hden : 1 ≤ 2 * Real.sqrt π * t ^ (1 / 4 : ℝ) := by
      have h4 : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      have hs : 1 ≤ Real.sqrt π := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      nlinarith
    calc Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) / (2 * Real.sqrt π * t ^ (1 / 4 : ℝ)) ≤
        Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) := div_le_self (Real.exp_pos _).le hden
      _ ≤ Real.exp (1 - 2 / 3 * t ^ (3 / 2 : ℝ)) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hK

theorem airyAiD_ge_neg_c₂_lap {t : ℝ} (ht : 0 ≤ t) : -Airy.c₂ ≤ Airy.AiD t := by
  have h : MonotoneOn Airy.AiD (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun r _ => (Airy.hasDerivAt_AiD r).continuousAt.continuousWithinAt)
      (fun r _ => (Airy.hasDerivAt_AiD r).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [interior_Ici] at hr
        rw [(Airy.hasDerivAt_AiD r).deriv]
        exact mul_nonneg (le_of_lt hr) (airyAi_nonneg_of_nonneg (le_of_lt hr)))
  have := h (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  rwa [Airy.AiD_zero] at this

theorem abs_airyAiD_le_exp {t : ℝ} (ht : 0 ≤ t) :
    |Airy.AiD t| ≤ airyDecayK * Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ)) := by
  have hK := one_le_airyDecayK
  rcases le_or_gt t 1 with h1 | h1
  · have hlo := airyAiD_ge_neg_c₂_lap ht
    have hhi := (airyAiD_neg_of_nonneg ht).le
    have : 1 ≤ Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ)) := by
      apply Real.one_le_exp
      have : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht h1 (by norm_num)
      linarith
    have := Airy.c₁_pos
    rw [abs_of_nonpos hhi]
    unfold airyDecayK at *
    nlinarith
  · have h := dlmf_9_7_15_AiD (by linarith : 0 < t)
    refine h.trans ?_
    have hξ : 2 / 3 ≤ airyXi t := by
      unfold airyXi
      have : 1 ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      linarith
    have hfac : 1 + 7 / (72 * airyXi t) ≤ 2 := by
      have : 7 / (72 * airyXi t) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have h4 : t ^ (1 / 4 : ℝ) ≤ Real.exp t := by
      calc t ^ (1 / 4 : ℝ) ≤ t := by
            conv_rhs => rw [← Real.rpow_one t]
            exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        _ ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hs : 1 ≤ Real.sqrt π := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    rw [airyAiDPref, airyXi] at *
    have he : Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ)) =
        Real.exp 1 * Real.exp t * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [he]
    have hE := Real.exp_pos (-(2 / 3 * t ^ (3 / 2 : ℝ)))
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h40 : 0 ≤ t ^ (1 / 4 : ℝ) := by positivity
    calc t ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) / (2 * Real.sqrt π) *
          (1 + 7 / (72 * (2 / 3 * t ^ (3 / 2 : ℝ)))) ≤
        t ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) / 2 * 2 := by
          gcongr
          · nlinarith
    _ = t ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) := by ring
    _ ≤ Real.exp t * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) := by gcongr
    _ ≤ airyDecayK * (Real.exp 1 * Real.exp t * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ)))) := by
          have : 0 < Real.exp t * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) := by positivity
          have hKe : 1 ≤ airyDecayK * Real.exp 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hKe this.le]

/-- `e^{Mt} Ai(t) ≤ C_M e^{−t}` on `[0, ∞)`. -/
noncomputable def airyDecayC (M : ℝ) : ℝ := airyDecayK * Real.exp (1 + (|M| + 2) ^ 3 / 3)

theorem exp_mul_exp_decay_le (M : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (M * t) * Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ)) ≤
      Real.exp (1 + (|M| + 2) ^ 3 / 3) * Real.exp (-t) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h := linear_sub_three_halves_le (a := |M| + 2) (by positivity) ht
  have : M * t ≤ |M| * t := mul_le_mul_of_nonneg_right (le_abs_self M) ht
  nlinarith

theorem airyAi_exp_le (M : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (M * t) * Airy.Ai t ≤ airyDecayC M * Real.exp (-t) := by
  have h1 := airyAi_le_exp ht
  have h2 : Real.exp (1 - 2 / 3 * t ^ (3 / 2 : ℝ)) ≤ Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 := exp_mul_exp_decay_le M ht
  have hK := one_le_airyDecayK
  unfold airyDecayC
  calc Real.exp (M * t) * Airy.Ai t ≤ Real.exp (M * t) *
      (airyDecayK * Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = airyDecayK * (Real.exp (M * t) * Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ))) := by ring
    _ ≤ airyDecayK * (Real.exp (1 + (|M| + 2) ^ 3 / 3) * Real.exp (-t)) := by gcongr
    _ = _ := by ring

theorem airyAiD_exp_le (M : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (M * t) * |Airy.AiD t| ≤ airyDecayC M * Real.exp (-t) := by
  have h1 := abs_airyAiD_le_exp ht
  have h3 := exp_mul_exp_decay_le M ht
  unfold airyDecayC
  calc Real.exp (M * t) * |Airy.AiD t| ≤ Real.exp (M * t) *
      (airyDecayK * Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ))) := by gcongr
    _ = airyDecayK * (Real.exp (M * t) * Real.exp (1 + t - 2 / 3 * t ^ (3 / 2 : ℝ))) := by ring
    _ ≤ airyDecayK * (Real.exp (1 + (|M| + 2) ^ 3 / 3) * Real.exp (-t)) := by
        have := one_le_airyDecayK; gcongr
    _ = _ := by ring

/-! ### `G(q) = ∫₀^∞ e^{−qt} Ai(t) dt` -/

theorem integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := 1)
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith) one_pos one_pos
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

theorem norm_cexp_neg_mul_le (q : ℂ) (t : ℝ) (ht : 0 ≤ t) {M : ℝ} (hM : ‖q‖ ≤ M) :
    ‖cexp (-(q * t))‖ ≤ Real.exp (M * t) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  simp only [neg_re, re_mul_ofReal]
  have := neg_le_of_abs_le ((abs_re_le_norm q).trans hM)
  nlinarith

theorem norm_laplace_airyAi_le (q : ℂ) {M : ℝ} (hM : ‖q‖ ≤ M) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ k * cexp (-(q * t)) * (Airy.Ai t : ℂ)‖ ≤ airyDecayC M * (t ^ k * Real.exp (-t)) := by
  rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (airyAi_nonneg_of_nonneg ht)]
  have h1 := norm_cexp_neg_mul_le q t ht hM
  have h2 := airyAi_exp_le M ht
  have hA := airyAi_nonneg_of_nonneg ht
  calc t ^ k * ‖cexp (-(q * t))‖ * Airy.Ai t ≤ t ^ k * Real.exp (M * t) * Airy.Ai t := by gcongr
    _ = t ^ k * (Real.exp (M * t) * Airy.Ai t) := by ring
    _ ≤ t ^ k * (airyDecayC M * Real.exp (-t)) := by gcongr
    _ = _ := by ring

theorem integrableOn_laplace_airyAi (q : ℂ) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-(q * t)) * (Airy.Ai t : ℂ)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_exp_neg_Ioi k).const_mul (airyDecayC ‖q‖)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) =>
      norm_laplace_airyAi_le q le_rfl k ht.le))
  exact (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k * cexp (-(q * t))).mul
    (continuous_ofReal.comp continuous_airyAi_real) |>.aestronglyMeasurable

/-- `G(q) = ∫₀^∞ e^{−qt} Ai(t) dt` (entire). -/
noncomputable def airyLapG (q : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-(q * t)) * (Airy.Ai t : ℂ)

theorem hasDerivAt_airyLapG (q₀ : ℂ) :
    HasDerivAt airyLapG (-∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(q₀ * t)) * (Airy.Ai t : ℂ)) q₀ := by
  set M := ‖q₀‖ + 1
  have hint0 := integrableOn_laplace_airyAi q₀ 0
  simp only [pow_zero, one_mul] at hint0
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun q (t : ℝ) => cexp (-(q * t)) * (Airy.Ai t : ℂ))
    (F' := fun q (t : ℝ) => -((t : ℂ) * cexp (-(q * t)) * (Airy.Ai t : ℂ)))
    (bound := fun t => airyDecayC M * (t ^ 1 * Real.exp (-t))) (s := Metric.ball q₀ 1)
    (Metric.ball_mem_nhds q₀ one_pos)
    (Eventually.of_forall fun q => ((integrableOn_laplace_airyAi q 0).congr_fun
      (fun t _ => by simp) measurableSet_Ioi).aestronglyMeasurable) hint0
    ((integrableOn_laplace_airyAi q₀ 1).neg.congr_fun (fun t _ => by simp) measurableSet_Ioi
      |>.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) q hq => by
      rw [norm_neg]
      have hqM : ‖q‖ ≤ M := by
        have := norm_le_norm_add_norm_sub' q q₀
        rw [Metric.mem_ball, dist_eq_norm] at hq; linarith
      have := norm_laplace_airyAi_le q hqM 1 ht.le
      simpa using this))
    ((integrableOn_pow_mul_exp_neg_Ioi 1).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) q _ => by
      have := ((hasDerivAt_id q).mul_const (t : ℂ)).neg.cexp.mul_const (Airy.Ai t : ℂ)
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply, id]; ring))
  rw [integral_neg] at h
  exact h.2

theorem norm_laplace_airyAiD_le (q : ℂ) {M : ℝ} (hM : ‖q‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(q * t)) * (Airy.AiD t : ℂ)‖ ≤ airyDecayC M * Real.exp (-t) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  have h1 := norm_cexp_neg_mul_le q t ht hM
  have h2 := airyAiD_exp_le M ht
  calc ‖cexp (-(q * t))‖ * |Airy.AiD t| ≤ Real.exp (M * t) * |Airy.AiD t| := by gcongr
    _ ≤ _ := h2

theorem integrableOn_laplace_airyAiD (q : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(q * t)) * (Airy.AiD t : ℂ)) (Ioi 0) := by
  have hc : Continuous Airy.AiD := continuous_iff_continuousAt.2 fun t =>
    (Airy.hasDerivAt_AiD t).continuousAt
  have h0 := integrableOn_pow_mul_exp_neg_Ioi 0
  simp only [pow_zero, one_mul] at h0
  refine (h0.const_mul (airyDecayC ‖q‖)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) =>
      norm_laplace_airyAiD_le q le_rfl ht.le))
  exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(q * t))).mul
    (continuous_ofReal.comp hc)).aestronglyMeasurable

theorem tendsto_exp_neg_atTop_nhds_zero' : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero

/-- **Two integrations by parts**: `∫₀^∞ t e^{−qt} Ai(t) dt = −Ai′(0) − qAi(0) + q² G(q)`. -/
theorem integral_mul_laplace_airyAi (q : ℂ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(q * t)) * (Airy.Ai t : ℂ) =
      -(Airy.AiD 0 : ℂ) - q * Airy.Ai 0 + q ^ 2 * airyLapG q := by
  have hcD : Continuous Airy.AiD := continuous_iff_continuousAt.2 fun t =>
    (Airy.hasDerivAt_AiD t).continuousAt
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => cexp (-(q * t))) (-q * cexp (-(q * t))) t :=
    fun t _ => by
      have := ((hasDerivAt_id (t : ℂ)).const_mul q).neg.cexp.comp_ofReal
      refine this.congr_deriv ?_; simp; ring
  have hv1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (Airy.AiD t : ℂ)) ((t : ℂ) * Airy.Ai t) t :=
    fun t _ => by
      have := (Airy.hasDerivAt_AiD t).ofReal_comp; push_cast at this; exact this
  have hv2 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (Airy.Ai t : ℂ)) (Airy.AiD t : ℂ) t :=
    fun t _ => (Airy.hasDerivAt_Ai t).ofReal_comp
  -- limits
  have hlim : ∀ f : ℝ → ℂ, (∀ t : ℝ, 0 ≤ t →
      ‖cexp (-(q * (t : ℂ))) * f t‖ ≤ airyDecayC ‖q‖ * Real.exp (-t)) →
      Tendsto (fun t : ℝ => cexp (-(q * t)) * f t) atTop (𝓝 0) := fun f hf => by
    have hb : ∀ᶠ t : ℝ in atTop, ‖cexp (-(q * (t : ℂ))) * f t‖ ≤ airyDecayC ‖q‖ * Real.exp (-t) := by
      filter_upwards [eventually_ge_atTop 0] with t ht using hf t ht
    have hl : Tendsto (fun t : ℝ => airyDecayC ‖q‖ * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_atTop_nhds_zero'.const_mul (airyDecayC ‖q‖)
    exact squeeze_zero_norm' hb hl
  have hlimA := hlim (fun t => (Airy.Ai t : ℂ)) fun t ht => by
    have := norm_laplace_airyAi_le q le_rfl 0 ht; simpa using this
  have hlimD := hlim (fun t => (Airy.AiD t : ℂ)) fun t ht => norm_laplace_airyAiD_le q le_rfl ht
  have hz : ∀ f : ℝ → ℂ, Continuous f →
      Tendsto (fun t : ℝ => cexp (-(q * t)) * f t) (𝓝[>] 0) (𝓝 (f 0)) := fun f hf => by
    have := ((by fun_prop : Continuous fun t : ℝ => cexp (-(q * t))).mul hf).tendsto 0
    have h' := this.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [Pi.mul_apply, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h'
    exact h'
  -- integrability
  have hi1a : IntegrableOn (fun t : ℝ => cexp (-(q * t)) * ((t : ℂ) * Airy.Ai t)) (Ioi 0) :=
    (integrableOn_laplace_airyAi q 1).congr_fun (fun t _ => by simp only [pow_one]; ring)
      measurableSet_Ioi
  have hi1b : IntegrableOn (fun t : ℝ => -q * cexp (-(q * t)) * (Airy.AiD t : ℂ)) (Ioi 0) :=
    (show IntegrableOn (fun x : ℝ => -q * (cexp (-(q * x)) * (Airy.AiD x : ℂ))) (Ioi 0) volume from
      (integrableOn_laplace_airyAiD q).const_mul (-q)).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hi2 : IntegrableOn (fun t : ℝ => -q * cexp (-(q * t)) * (Airy.Ai t : ℂ)) (Ioi 0) :=
    (show IntegrableOn (fun x : ℝ => -q * ((x : ℂ) ^ 0 * cexp (-(q * x)) * (Airy.Ai x : ℂ))) (Ioi 0) volume
      from (integrableOn_laplace_airyAi q 0).const_mul (-q)).congr_fun
      (fun t _ => by simp only [pow_zero, one_mul]; ring) measurableSet_Ioi
  -- the two integrations by parts
  have h1 := integral_Ioi_mul_deriv_eq_deriv_mul hu hv1 hi1a hi1b
    (hz _ (continuous_ofReal.comp hcD)) hlimD
  have h2 := integral_Ioi_mul_deriv_eq_deriv_mul hu hv2
    (integrableOn_laplace_airyAiD q) hi2
    (hz _ (continuous_ofReal.comp continuous_airyAi_real)) hlimA
  have e1 : ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(q * t)) * (Airy.Ai t : ℂ) =
      ∫ t in Ioi (0 : ℝ), cexp (-(q * t)) * ((t : ℂ) * Airy.Ai t) := by
    congr 1; funext t; ring
  have e2 : ∫ t in Ioi (0 : ℝ), -q * cexp (-(q * t)) * (Airy.AiD t : ℂ) =
      -q * ∫ t in Ioi (0 : ℝ), cexp (-(q * t)) * (Airy.AiD t : ℂ) := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  have e3 : ∫ t in Ioi (0 : ℝ), -q * cexp (-(q * t)) * (Airy.Ai t : ℂ) = -q * airyLapG q := by
    rw [airyLapG, ← integral_const_mul]; congr 1; funext t; ring
  rw [e1, h1, e2, h2, e3]
  ring

/-! ### The Kummer functions in 9.10.14 -/

/-- `(a)ₙ (a + n) = a (a + 1)ₙ`. -/
theorem ascPochhammer_mul_eq (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval a * (a + n) = a * (ascPochhammer ℂ n).eval (a + 1) := by
  rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

theorem cexp_eq_tsum (x : ℂ) : cexp x = ∑' n : ℕ, x ^ n / n ! := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

theorem summable_pow_div_factorial (x : ℝ) : Summable fun n : ℕ => x ^ n / n ! :=
  Real.summable_pow_div_factorial x

/-- The terms of `q M(1/3, 4/3, q³/3) = ∑ q^{3n+1}/((3n+1) 3ⁿ n!)`. -/
theorem kummerM_third_term (q : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 3) / (ascPochhammer ℂ n).eval (4 / 3) * (q ^ 3 / 3) ^ n / n ! =
      q ^ (3 * n) / ((3 * n + 1) * 3 ^ n * n !) := by
  have h := ascPochhammer_mul_eq (1 / 3) n
  have hne := ascPochhammer_eval_ne_zero_of_re_pos (a := 4 / 3) (by norm_num) n
  rw [show (1 / 3 : ℂ) + 1 = 4 / 3 by norm_num] at h
  have hn : (3 * (n : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < 3 * n + 1 := by positivity
    exact_mod_cast this.ne'
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_pow, ← pow_mul]
  field_simp
  linear_combination (3 * q ^ (3 * n)) * h

theorem kummerM_twothird_term (q : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 / 3) / (ascPochhammer ℂ n).eval (5 / 3) * (q ^ 3 / 3) ^ n / n ! =
      2 * q ^ (3 * n) / ((3 * n + 2) * 3 ^ n * n !) := by
  have h := ascPochhammer_mul_eq (2 / 3) n
  have hne := ascPochhammer_eval_ne_zero_of_re_pos (a := 5 / 3) (by norm_num) n
  rw [show (2 / 3 : ℂ) + 1 = 5 / 3 by norm_num] at h
  have hn : (3 * (n : ℂ) + 2) ≠ 0 := by
    have : (0 : ℝ) < 3 * n + 2 := by positivity
    exact_mod_cast this.ne'
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_pow, ← pow_mul]
  field_simp
  linear_combination (3 * q ^ (3 * n)) * h

theorem summable_cube_series (R : ℝ) (k : ℕ) :
    Summable fun n : ℕ => R ^ k * ((R ^ 3 / 3) ^ n / n !) :=
  (summable_pow_div_factorial (R ^ 3 / 3)).mul_left _

theorem norm_pow_cube_term_le {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (k n : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    ‖w ^ (3 * n + k) / ((d : ℂ) * 3 ^ n * n !)‖ ≤ R ^ k * ((R ^ 3 / 3) ^ n / n !) := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [norm_div, norm_pow, norm_mul, norm_mul, norm_real, norm_pow, Real.norm_of_nonneg (by linarith),
    show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc ‖w‖ ^ (3 * n + k) ≤ R ^ (3 * n + k) := by gcongr
    _ = R ^ k * ((R ^ 3 / 3) ^ n / n !) * (3 ^ n * n !) := by
        rw [div_pow, ← pow_mul]; field_simp; ring
    _ ≤ R ^ k * ((R ^ 3 / 3) ^ n / n !) * (d * 3 ^ n * n !) := by
        have : 0 ≤ R ^ k * ((R ^ 3 / 3) ^ n / n !) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 3 ^ n * n !)]

/-- `d/dq [q M(1/3, 4/3, q³/3)] = e^{q³/3}`. -/
theorem hasDerivAt_kummer_one (q : ℂ) :
    HasDerivAt (fun q : ℂ => q * kummerM (1 / 3) (4 / 3) (q ^ 3 / 3)) (cexp (q ^ 3 / 3)) q := by
  have hfun : (fun q : ℂ => q * kummerM (1 / 3) (4 / 3) (q ^ 3 / 3)) =
      fun q => ∑' n : ℕ, q ^ (3 * n + 1) / ((3 * n + 1 : ℝ) * 3 ^ n * n ! : ℂ) := by
    funext q
    rw [kummerM, ← tsum_mul_left]
    congr 1; funext n
    rw [kummerM_third_term]; push_cast; ring
  rw [hfun]
  have h := hasDerivAt_tsum_of_norm_le
    (F := fun n (q : ℂ) => q ^ (3 * n + 1) / ((3 * n + 1 : ℝ) * 3 ^ n * n ! : ℂ))
    (F' := fun n (q : ℂ) => (q ^ 3 / 3) ^ n / n !)
    (fun n w => by
      have := (hasDerivAt_pow (3 * n + 1) w).div_const ((3 * n + 1 : ℝ) * 3 ^ n * n ! : ℂ)
      refine this.congr_deriv ?_
      have hn : ((3 * n + 1 : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < 3 * n + 1 := by positivity
        exact_mod_cast this.ne'
      have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      simp only [Nat.add_sub_cancel]
      rw [div_pow, ← pow_mul]
      push_cast at hn ⊢
      field_simp)
    (u := fun R n => R ^ 1 * ((R ^ 3 / 3) ^ n / n !)) (fun R => summable_cube_series R 1)
    (fun R n w hw => norm_pow_cube_term_le hw 1 n (3 * n + 1) (by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)) q
  rw [cexp_eq_tsum]
  exact h.2

/-- `d/dq [(q²/2) M(2/3, 5/3, q³/3)] = q e^{q³/3}`. -/
theorem hasDerivAt_kummer_two (q : ℂ) :
    HasDerivAt (fun q : ℂ => q ^ 2 / 2 * kummerM (2 / 3) (5 / 3) (q ^ 3 / 3))
      (q * cexp (q ^ 3 / 3)) q := by
  have hfun : (fun q : ℂ => q ^ 2 / 2 * kummerM (2 / 3) (5 / 3) (q ^ 3 / 3)) =
      fun q => ∑' n : ℕ, q ^ (3 * n + 2) / ((3 * n + 2 : ℝ) * 3 ^ n * n ! : ℂ) := by
    funext q
    rw [kummerM, ← tsum_mul_left]
    congr 1; funext n
    rw [kummerM_twothird_term]; push_cast; ring
  rw [hfun]
  have h := hasDerivAt_tsum_of_norm_le
    (F := fun n (q : ℂ) => q ^ (3 * n + 2) / ((3 * n + 2 : ℝ) * 3 ^ n * n ! : ℂ))
    (F' := fun n (q : ℂ) => q * ((q ^ 3 / 3) ^ n / n !))
    (fun n w => by
      have := (hasDerivAt_pow (3 * n + 2) w).div_const ((3 * n + 2 : ℝ) * 3 ^ n * n ! : ℂ)
      refine this.congr_deriv ?_
      have hn : ((3 * n + 2 : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < 3 * n + 2 := by positivity
        exact_mod_cast this.ne'
      have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      simp only [show 3 * n + 2 - 1 = 3 * n + 1 by omega]
      rw [div_pow, ← pow_mul]
      push_cast at hn ⊢
      field_simp
      ring)
    (u := fun R n => R ^ 2 * ((R ^ 3 / 3) ^ n / n !)) (fun R => summable_cube_series R 2)
    (fun R n w hw => norm_pow_cube_term_le hw 2 n (3 * n + 2) (by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)) q
  rw [cexp_eq_tsum, ← tsum_mul_left]
  exact h.2

/-! ### 9.10.14 -/

/-- The candidate `e^{−q³/3}(1/3 − c₂ q M(1/3, 4/3, q³/3) + c₁ (q²/2) M(2/3, 5/3, q³/3))`. -/
noncomputable def airyLapR (q : ℂ) : ℂ :=
  cexp (-(q ^ 3 / 3)) * (1 / 3 - Airy.c₂ * (q * kummerM (1 / 3) (4 / 3) (q ^ 3 / 3)) +
    Airy.c₁ * (q ^ 2 / 2 * kummerM (2 / 3) (5 / 3) (q ^ 3 / 3)))

theorem hasDerivAt_airyLapR (q : ℂ) :
    HasDerivAt airyLapR (-Airy.c₂ + Airy.c₁ * q - q ^ 2 * airyLapR q) q := by
  have h1 : HasDerivAt (fun q : ℂ => cexp (-(q ^ 3 / 3))) (cexp (-(q ^ 3 / 3)) * -(q ^ 2)) q := by
    have := ((hasDerivAt_pow 3 q).div_const 3).neg.cexp
    refine this.congr_deriv ?_; simp only [Pi.neg_apply]; push_cast; ring
  have h2 := (((hasDerivAt_kummer_one q).const_mul (Airy.c₂ : ℂ)).const_sub (1 / 3 : ℂ)).add
    ((hasDerivAt_kummer_two q).const_mul (Airy.c₁ : ℂ))
  have h := h1.mul h2
  refine h.congr_deriv ?_
  have he : cexp (-(q ^ 3 / 3)) * cexp (q ^ 3 / 3) = 1 := by rw [← Complex.exp_add]; simp
  rw [airyLapR]
  simp only [Pi.add_apply]
  linear_combination (-(Airy.c₂ : ℂ) + Airy.c₁ * q) * he

theorem hasDerivAt_airyLapG' (q : ℂ) :
    HasDerivAt airyLapG (-Airy.c₂ + Airy.c₁ * q - q ^ 2 * airyLapG q) q := by
  have h := hasDerivAt_airyLapG q
  rw [integral_mul_laplace_airyAi, Airy.AiD_zero, Airy.Ai_zero] at h
  refine h.congr_deriv ?_
  push_cast; ring

theorem airyLapG_zero : airyLapG 0 = 1 / 3 := by
  rw [airyLapG]
  simp only [zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, dlmf_9_10_11_pos]; push_cast; ring

theorem airyLapR_zero : airyLapR 0 = 1 / 3 := by simp [airyLapR]

theorem airyLapG_eq_airyLapR (q : ℂ) : airyLapG q = airyLapR q := by
  set D : ℂ → ℂ := fun q => cexp (q ^ 3 / 3) * (airyLapG q - airyLapR q) with hD
  have hDd : ∀ q, HasDerivAt D 0 q := fun q => by
    have h1 : HasDerivAt (fun q : ℂ => cexp (q ^ 3 / 3)) (cexp (q ^ 3 / 3) * q ^ 2) q := by
      have := ((hasDerivAt_pow 3 q).div_const 3).cexp
      refine this.congr_deriv ?_; push_cast; ring
    have := h1.mul ((hasDerivAt_airyLapG' q).sub (hasDerivAt_airyLapR q))
    refine this.congr_deriv ?_; simp only [Pi.sub_apply]; ring
  have hc := is_const_of_deriv_eq_zero (fun q => (hDd q).differentiableAt) (fun q => (hDd q).deriv)
    q 0
  simp only [hD, airyLapG_zero, airyLapR_zero, sub_self, mul_zero] at hc
  have hne := Complex.exp_ne_zero (q ^ 3 / 3)
  have := (mul_eq_zero.1 hc).resolve_left hne
  exact sub_eq_zero.1 this

theorem airy_c₂_eq_cpow : (Airy.c₂ : ℂ) = 1 / ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3)) := by
  have hG : Real.Gamma (4 / 3) = 1 / 3 * Real.Gamma (1 / 3) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h3 : (3 : ℝ) ^ (4 / 3 : ℝ) = 3 * (3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hr : Airy.c₂ = 1 / ((3 : ℝ) ^ (4 / 3 : ℝ) * Real.Gamma (4 / 3)) := by
    rw [Airy.c₂, hG, h3, Real.rpow_neg (by norm_num)]
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    have : 0 < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    field_simp
  rw [hr]
  push_cast
  rw [← Complex.Gamma_ofReal, ofReal_cpow (by norm_num)]
  push_cast; ring_nf

theorem airy_c₁_half_eq_cpow : (Airy.c₁ : ℂ) / 2 = 1 / ((3 : ℂ) ^ (5 / 3 : ℂ) * Gamma (5 / 3)) := by
  have hG : Real.Gamma (5 / 3) = 2 / 3 * Real.Gamma (2 / 3) := by
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h3 : (3 : ℝ) ^ (5 / 3 : ℝ) = 3 * (3 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hr : Airy.c₁ / 2 = 1 / ((3 : ℝ) ^ (5 / 3 : ℝ) * Real.Gamma (5 / 3)) := by
    rw [Airy.c₁, hG, h3, Real.rpow_neg (by norm_num)]
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have : 0 < (3 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    field_simp
  have := congrArg (fun x : ℝ => (x : ℂ)) hr
  push_cast at this
  rw [this, ← Complex.Gamma_ofReal, ofReal_cpow (by norm_num)]
  push_cast; ring_nf

/-- **DLMF 9.10.14**: `∫₀^∞ e^{−pt} Ai(t) dt = e^{−p³/3}(1/3 − p M(1/3, 4/3, p³/3)/(3^{4/3}Γ(4/3))
+ p² M(2/3, 5/3, p³/3)/(3^{5/3}Γ(5/3)))`, `p ∈ ℂ` (`₁F₁ = M`, 13.2.2). -/
theorem dlmf_9_10_14 (p : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * (Airy.Ai t : ℂ) =
      cexp (-(p ^ 3 / 3)) * (1 / 3 - p * kummerM (1 / 3) (4 / 3) (p ^ 3 / 3) /
        ((3 : ℂ) ^ (4 / 3 : ℂ) * Gamma (4 / 3)) +
        p ^ 2 * kummerM (2 / 3) (5 / 3) (p ^ 3 / 3) / ((3 : ℂ) ^ (5 / 3 : ℂ) * Gamma (5 / 3))) := by
  have h := airyLapG_eq_airyLapR p
  rw [airyLapG, airyLapR] at h
  rw [h]
  congr 1
  have hc1 : (Airy.c₁ : ℂ) = 2 * (1 / ((3 : ℂ) ^ (5 / 3 : ℂ) * Gamma (5 / 3))) := by
    rw [← airy_c₁_half_eq_cpow]; ring
  rw [airy_c₂_eq_cpow, hc1]; ring

end Azurite.DLMF







