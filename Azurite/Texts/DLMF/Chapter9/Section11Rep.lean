/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Contour

@[expose] public section

/-!
# `Ai`, `Bi` on vertical half-lines

For real `x` and `c > 0`, with `K_c(x) = ∫_0^∞ exp((c − iτ)³/3 − x(c − iτ)) dτ`:
`Ai(x) = ℜK_c(x)/π` (`airyAi_eq_re_vert`) and
`Bi(x) = (∫_{−∞}^c e^{s³/3 − xs} ds + ℑK_c(x))/π` (`airyBi_eq_vert`), from 9.5.4, 9.5.5
(`airyAi_eq_im`, `airyBi_eq_re`) by `deform_lower`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `exp(u³/3 − xu)`. -/
noncomputable def airyExpF (x : ℝ) (u : ℂ) : ℂ := cexp (u ^ 3 / 3 - x * u)

/-- `K_c(x) = ∫_0^∞ exp((c − iτ)³/3 − x(c − iτ)) dτ`. -/
noncomputable def airyVert (c x : ℝ) : ℂ := ∫ τ in Ioi (0 : ℝ), airyExpF x (c - τ * I)

theorem re_cube_sub_mul_I (c τ : ℝ) : (((c : ℂ) - τ * I) ^ 3).re = c ^ 3 - 3 * c * τ ^ 2 := by
  simp [pow_succ, mul_re, mul_im]; ring

theorem norm_airyExpF_vert (x c τ : ℝ) :
    ‖airyExpF x (c - τ * I)‖ = Real.exp ((c ^ 3 - 3 * c * τ ^ 2) / 3 - x * c) := by
  rw [airyExpF, Complex.norm_exp]
  congr 1
  rw [sub_re, div_re, re_cube_sub_mul_I]
  simp [mul_re]
  ring

theorem integrableOn_airyExpF_vert (x : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ => airyExpF x (c - τ * I)) (Ioi 0) := by
  have hg := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < c)).const_mul
    (Real.exp (c ^ 3 / 3 - x * c))).integrableOn (s := Ioi (0 : ℝ))
  refine hg.mono' (Continuous.aestronglyMeasurable (by unfold airyExpF; fun_prop))
    (Eventually.of_forall fun τ => ?_)
  rw [norm_airyExpF_vert, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem differentiable_airyExpF (x : ℝ) : Differentiable ℂ (airyExpF x) := by
  unfold airyExpF; fun_prop

theorem airyExpF_ray (x r : ℝ) :
    airyExpF x (0 + r * lowerOmega) = airyMomentF 0 (cexp (-(π * I / 3))) x r := by
  have h3 : lowerOmega ^ 3 = -1 := by
    rw [lowerOmega_eq, ← Complex.exp_natCast_mul]
    rw [show ((3 : ℕ) : ℂ) * -(π * I / 3) = -(π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  rw [airyExpF, airyMomentF, ← lowerOmega_eq, zero_add, mul_pow, h3]
  simp only [pow_zero, one_mul]
  ring_nf

/-- The connector estimate for `exp(u³/3 − xu)`. -/
theorem tendsto_airyExpF_conn (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun H : ℝ => ∫ σ in c..(0 + H / Real.sqrt 3), airyExpF x (σ - H * I)) atTop
      (𝓝 0) := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hT := ((tendsto_id_mul_exp_neg_sq (by positivity : (0 : ℝ) < 8 / 9 * c)).const_mul
    (Real.exp (c * |x|)))
  rw [mul_zero] at hT
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [eventually_ge_atTop (c * Real.sqrt 3 + 2 * (|x| + 1))] with H hH
  have hH1 : 1 ≤ H := by nlinarith [abs_nonneg x]
  have hcH : c ≤ H / Real.sqrt 3 := by
    rw [le_div_iff₀ hs3]; nlinarith [abs_nonneg x]
  have hHs : H / Real.sqrt 3 ≤ H := by
    rw [div_le_iff₀ hs3]
    nlinarith [show (1 : ℝ) ≤ Real.sqrt 3 by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)]
  have hx : |x| ≤ 8 / 9 * H ^ 2 := by nlinarith [abs_nonneg x]
  have hb : ∀ σ ∈ uIoc c (0 + H / Real.sqrt 3), ‖airyExpF x (σ - H * I)‖ ≤
      Real.exp (c * |x|) * Real.exp (-(8 / 9 * c) * H ^ 2) := by
    intro σ hσ
    rw [zero_add, uIoc_of_le hcH] at hσ
    have hσ0 : 0 < σ := lt_trans hc hσ.1
    have hσ2 : σ ^ 2 ≤ H ^ 2 / 3 := by
      have := hσ.2
      rw [le_div_iff₀ hs3] at this
      have h3 : (σ * Real.sqrt 3) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h3
      linarith
    rw [norm_airyExpF_vert, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : (σ ^ 3 - 3 * σ * H ^ 2) / 3 ≤ -(8 / 9) * σ * H ^ 2 := by nlinarith
    have e2 : -(x * σ) ≤ |x| * σ := by nlinarith [neg_abs_le x, hσ0]
    have e3 : σ * (|x| - 8 / 9 * H ^ 2) ≤ c * (|x| - 8 / 9 * H ^ 2) :=
      mul_le_mul_of_nonpos_right hσ.1.le (by linarith)
    nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [zero_add, abs_of_nonneg (by linarith : (0 : ℝ) ≤ H / Real.sqrt 3 - c)]
  have hE := Real.exp_pos (c * |x|)
  have hE2 := Real.exp_pos (-(8 / 9 * c) * H ^ 2)
  have : H / Real.sqrt 3 - c ≤ H := by linarith
  calc Real.exp (c * |x|) * Real.exp (-(8 / 9 * c) * H ^ 2) * (H / Real.sqrt 3 - c)
      ≤ Real.exp (c * |x|) * Real.exp (-(8 / 9 * c) * H ^ 2) * H :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- `R_{e^{−πi/3}}(x) = ∫_0^c e^{s³/3 − xs} ds − iK_c(x)`. -/
theorem airyRay_lower_eq (x : ℝ) {c : ℝ} (hc : 0 < c) :
    airyRay (cexp (-(π * I / 3))) x = (∫ s in (0 : ℝ)..c, airyExpF x s) - I * airyVert c x := by
  have hd : DifferentiableOn ℂ (airyExpF x) (lowerHalf (c + 1)) :=
    (differentiable_airyExpF x).differentiableOn
  have hray : IntegrableOn (fun r : ℝ => airyExpF x (0 + r * lowerOmega)) (Ioi 0) := by
    simp_rw [airyExpF_ray]
    exact integrableOn_airyMomentF 0 (by rw [← lowerOmega_eq, norm_lowerOmega]) x
  have h := deform_lower (a := 0) hc.le (by linarith) hd hray
    (integrableOn_airyExpF_vert x hc) (tendsto_airyExpF_conn x hc)
  rw [airyVert, ← h, airyRay, airyMoment]
  simp only [ofReal_zero]
  simp_rw [airyExpF_ray]
  rw [← lowerOmega_eq]
  ring

theorem airyExpF_ofReal (x s : ℝ) : airyExpF x s = ((Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ) := by
  rw [airyExpF, ofReal_exp]; push_cast; ring_nf

theorem integral_airyExpF_real (x c : ℝ) :
    ∫ s in (0 : ℝ)..c, airyExpF x s =
      ((∫ s in (0 : ℝ)..c, Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ) := by
  simp_rw [airyExpF_ofReal]
  exact intervalIntegral.integral_ofReal

/-- **`Ai(x) = ℜK_c(x)/π`**, `c > 0`. -/
theorem airyAi_eq_re_vert (x : ℝ) {c : ℝ} (hc : 0 < c) : Airy.Ai x = (airyVert c x).re / π := by
  rw [airyAi_eq_im, ← airyOmega_eq.2, airyRay_lower_eq x hc, integral_airyExpF_real]
  simp

theorem integrableOn_exp_cube_Iic (x c : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (s ^ 3 / 3 - x * s)) (Iic c) := by
  have hneg : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 3) / 3 + x * s)) (Ioi 0) := by
    have h : IntegrableOn (fun s : ℝ => ‖airyMomentF 0 (-1) x s‖) (Ioi 0) :=
      Integrable.norm (integrableOn_airyMomentF 0 (c := (-1 : ℂ)) (by simp) x)
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [airyMomentF, pow_zero, one_mul, Complex.norm_exp]
    simp [← ofReal_pow]
  have hIic0 : IntegrableOn (fun s : ℝ => Real.exp (s ^ 3 / 3 - x * s)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (hneg.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi)
  rcases le_total c 0 with h | h
  · exact hIic0.mono_set (Iic_subset_Iic.2 h)
  · rw [← Iic_union_Ioc_eq_Iic h]
    exact hIic0.union ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)

/-- **`Bi(x) = (∫_{−∞}^c e^{s³/3 − xs} ds + ℑK_c(x))/π`**, `c > 0`. -/
theorem airyBi_eq_vert (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Airy.Bi x = ((∫ s in Iic c, Real.exp (s ^ 3 / 3 - x * s)) + (airyVert c x).im) / π := by
  have h := airyBi_eq_re x
  rw [← airyOmega_eq.2, airyRay_lower_eq x hc, integral_airyExpF_real] at h
  have hR : airyRay (-1) x = -((∫ s in Iic (0 : ℝ), Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ) := by
    rw [airyRay, airyMoment, ← integral_complex_ofReal]
    have := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => ((Real.exp (s ^ 3 / 3 - x * s) : ℝ) : ℂ))
    rw [neg_zero] at this
    rw [← this]
    simp only [neg_one_mul, neg_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [airyMomentF, pow_zero, one_mul, ofReal_exp]
    push_cast
    ring_nf
  rw [hR] at h
  have hsplit : ∫ s in Iic c, Real.exp (s ^ 3 / 3 - x * s) =
      (∫ s in Iic (0 : ℝ), Real.exp (s ^ 3 / 3 - x * s)) +
        ∫ s in (0 : ℝ)..c, Real.exp (s ^ 3 / 3 - x * s) := by
    rw [← Iic_union_Ioc_eq_Iic hc.le, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      ((integrableOn_exp_cube_Iic x c).mono_set (Iic_subset_Iic.2 hc.le))
      ((integrableOn_exp_cube_Iic x c).mono_set (Ioc_subset_Iic_self)),
      intervalIntegral.integral_of_le hc.le]
  rw [hsplit]
  have h' : ((Airy.Bi x : ℝ) : ℂ) = ((((∫ s in Iic (0 : ℝ), Real.exp (s ^ 3 / 3 - x * s)) +
      (∫ s in (0 : ℝ)..c, Real.exp (s ^ 3 / 3 - x * s)) + (airyVert c x).im) / π : ℝ) : ℂ) := by
    rw [h]
    simp only [sub_re, ofReal_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add]
    push_cast
    ring
  exact_mod_cast h'

end Azurite.DLMF
