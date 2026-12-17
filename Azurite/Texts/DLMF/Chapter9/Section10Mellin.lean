/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10
public import Azurite.Texts.DLMF.Chapter9.Section5
public import Azurite.Texts.DLMF.Chapter5.Section9
public import Azurite.Texts.DLMF.Chapter9.Section7Ai
public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes

@[expose] public section

/-!
# DLMF 9.10.17: the Mellin transform of `Ai`

For `0 < ℜα < 1`, insert the contour form 9.5.4 of `Ai(t)` (rays `e^{±πi/3}`) and integrate first in
`t`: `∫₀^∞ t^{α−1} e^{−tcs} dt = Γ(α)(cs)^{−α}` (Fubini, `ℜc = 1/2`), then
`∫₀^∞ s^{−α} e^{−s³/3} ds = 3^{−(α+2)/3} Γ((1−α)/3)` (5.9.1). The two rays combine to
`(Γ(α)/π) sin(π(1−α)/3) 3^{−(α+2)/3} Γ((1−α)/3) = Γ(α)/(3^{(α+2)/3} Γ((α+2)/3))` (reflection). Both
sides are holomorphic on `ℜα > 0`, so the identity extends there.
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real

namespace Azurite.DLMF

/-- `(cs)^w = c^w s^w` for `ℜc > 0` and real `s > 0`. -/
theorem cpow_mul_ofReal_pos {c : ℂ} (hc : 0 < c.re) {s : ℝ} (hs : 0 < s) (w : ℂ) :
    (c * s) ^ w = c ^ w * (s : ℂ) ^ w := by
  have hc0 : c ≠ 0 := fun h => by rw [h, zero_re] at hc; exact lt_irrefl _ hc
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hac := abs_arg_lt_pi_div_two_iff.2 (Or.inl hc)
  have hmem : arg c + arg (s : ℂ) ∈ Ioc (-π) π := by
    rw [arg_ofReal_of_nonneg hs.le, add_zero]
    exact ⟨by linarith [abs_lt.1 hac, Real.pi_pos], by linarith [abs_lt.1 hac, Real.pi_pos]⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero hc0 hs0), cpow_def_of_ne_zero hc0, cpow_def_of_ne_zero hs0,
    log_mul hc0 hs0 hmem, add_mul, Complex.exp_add]

/-- `∫₀^∞ s^{−α} e^{−s³/3} ds = 3^{−(α+2)/3} Γ((1−α)/3)` for `ℜα < 1`. -/
theorem integral_cpow_neg_mul_exp_cube {α : ℂ} (hα : α.re < 1) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-α) * cexp (-(s : ℂ) ^ 3 / 3) =
      (3 : ℂ) ^ (-(α + 2) / 3) * Gamma ((1 - α) / 3) := by
  have h := dlmf_5_9_1 (ν := 1 - α) (μ := 3) (z := 1 / 3) (by simp; linarith) (by norm_num)
    (by norm_num)
  have e1 : ∀ s : ℝ, 0 < s → (s : ℂ) ^ (-α) * cexp (-(s : ℂ) ^ 3 / 3) =
      cexp (-(1 / 3 * ((s ^ (3 : ℝ) : ℝ) : ℂ))) * (s : ℂ) ^ (1 - α - 1) := fun s hs => by
    have h3 : ((s ^ (3 : ℝ) : ℝ) : ℂ) = (s : ℂ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
    rw [show (1 : ℂ) - α - 1 = -α by ring, h3]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => e1 s hs, ← h]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hinv : ((1 : ℂ) / 3) ^ ((1 - α) / 3) = ((3 : ℂ) ^ ((1 - α) / 3))⁻¹ := by
    rw [one_div, inv_cpow]; rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm
  have hsplit : (3 : ℂ) ^ (-(α + 2) / 3) = (3 : ℂ) ^ ((1 - α) / 3) * (3 : ℂ) ^ (-1 : ℂ) := by
    rw [← cpow_add _ _ h3]; ring_nf
  have h3w : (3 : ℂ) ^ ((1 - α) / 3) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h => h3 h.1
  push_cast
  rw [hinv, hsplit, cpow_neg_one]
  field_simp

/-- The double integrand `t^{α−1} e^{−s³/3 − tcs}`. -/
noncomputable def mellinRayF (α c : ℂ) (t s : ℝ) : ℂ :=
  (t : ℂ) ^ (α - 1) * cexp (-(s : ℂ) ^ 3 / 3 - (t : ℂ) * c * s)

theorem norm_mellinRayF {α c : ℂ} {t s : ℝ} (ht : 0 < t) :
    ‖mellinRayF α c t s‖ = t ^ (α.re - 1) * Real.exp (-s ^ 3 / 3) * Real.exp (-(c.re * s * t)) := by
  rw [mellinRayF, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp only [sub_re, one_re]
  rw [mul_assoc (t ^ (α.re - 1)), ← Real.exp_add]
  congr 2
  have h3 : ((s : ℂ) ^ 3).re = s ^ 3 := by rw [← ofReal_pow, ofReal_re]
  simp only [neg_div, neg_re, div_re, h3, mul_re, ofReal_re, ofReal_im]
  norm_num; ring

theorem integrable_mellinRayF {α c : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1) (hc : 0 < c.re) :
    Integrable (Function.uncurry (mellinRayF α c))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hcont : ContinuousOn (Function.uncurry (mellinRayF α c)) (Ioi 0 ×ˢ Ioi 0) := by
    intro p hp
    have ht : (p.1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simpa using hp.1))
    refine ContinuousAt.continuousWithinAt ?_
    unfold mellinRayF Function.uncurry
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact (continuousAt_cpow_const ht).comp (x := p)
      ((continuous_ofReal.comp continuous_fst).continuousAt)
  refine (integrable_prod_iff' ?_).2 ⟨?_, ?_⟩
  · rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    have hb : 0 < c.re * s := mul_pos hc hs
    have hg := ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := α.re - 1) (p := 1) (b := c.re * s)
      (by linarith) one_pos hb).const_mul (Real.exp (-s ^ 3 / 3)))
    refine Integrable.mono' hg ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t (ht : 0 < t) => ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht' : (t : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simpa using ht))
      refine ContinuousAt.continuousWithinAt ?_
      unfold mellinRayF
      exact ((continuousAt_cpow_const ht').comp continuous_ofReal.continuousAt).mul (by fun_prop)
    · rw [Function.uncurry_apply_pair, norm_mellinRayF ht, Real.rpow_one]; apply le_of_eq; ring_nf
  · have hev : (fun s => ∫ t in Ioi (0 : ℝ), ‖Function.uncurry (mellinRayF α c) (t, s)‖) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))]
        fun s => Real.Gamma α.re * c.re ^ (-α.re) * (s ^ (-α.re) * Real.exp (-(1 / 3) * s ^ (3 : ℝ))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
      have hb : 0 < c.re * s := mul_pos hc hs
      simp only [Function.uncurry_apply_pair]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => (norm_mellinRayF ht).trans
        (show t ^ (α.re - 1) * Real.exp (-s ^ 3 / 3) * Real.exp (-(c.re * s * t)) =
          Real.exp (-s ^ 3 / 3) * (t ^ (α.re - 1) * Real.exp (-((c.re * s) * t))) by ring)]
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 hb, one_div, Real.inv_rpow hb.le,
        Real.mul_rpow hc.le hs.le, Real.rpow_neg hc.le, Real.rpow_neg hs.le,
        show (s : ℝ) ^ (3 : ℝ) = s ^ 3 by norm_cast]
      ring_nf
    refine Integrable.congr ?_ hev.symm
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -α.re) (p := 3) (b := 1 / 3)
      (by linarith) (by norm_num) (by norm_num)).const_mul _

/-- **One ray**: `∫₀^∞ t^{α−1} R_c(t) dt = c Γ(α) c^{−α} 3^{−(α+2)/3} Γ((1−α)/3)`, `R_c = c M₀(c, ·)`. -/
theorem mellin_airyRay {α c : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1) (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * airyRay c t =
      c * (Gamma α * c ^ (-α) * ((3 : ℂ) ^ (-(α + 2) / 3) * Gamma ((1 - α) / 3))) := by
  have e1 : ∀ t : ℝ, (t : ℂ) ^ (α - 1) * airyRay c t =
      c * ∫ s in Ioi (0 : ℝ), mellinRayF α c t s := fun t => by
    simp only [airyRay, airyMoment, airyMomentF, mellinRayF, pow_zero, one_mul]
    simp_rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only; ring_nf
  simp_rw [e1]
  rw [integral_const_mul, integral_integral_swap (integrable_mellinRayF hα0 hα1 hc)]
  congr 1
  have e2 : ∀ s : ℝ, 0 < s → ∫ t in Ioi (0 : ℝ), mellinRayF α c t s =
      Gamma α * c ^ (-α) * ((s : ℂ) ^ (-α) * cexp (-(s : ℂ) ^ 3 / 3)) := fun s hs => by
    have hcs : 0 < (c * s).re := by rw [re_mul_ofReal]; exact mul_pos hc hs
    have := integral_cpow_mul_cexp_neg hα0 hcs
    rw [cpow_mul_ofReal_pos hc hs] at this
    rw [show (fun t : ℝ => mellinRayF α c t s) = fun t : ℝ => cexp (-(s : ℂ) ^ 3 / 3) *
        ((t : ℂ) ^ (α - 1) * cexp (-(c * s * t))) by
      funext t; rw [mellinRayF, mul_left_comm, ← Complex.exp_add]; ring_nf]
    rw [integral_const_mul, this]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => e2 s hs, integral_const_mul,
    integral_cpow_neg_mul_exp_cube hα1]

theorem integrableOn_mellin_airyRay {α c : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (α - 1) * airyRay c t) (Ioi 0) := by
  have h := ((integrable_mellinRayF hα0 hα1 hc).integral_prod_left).const_mul c
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Function.uncurry_apply_pair, airyRay, airyMoment, airyMomentF, mellinRayF, pow_zero,
    one_mul]
  simp_rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only; ring_nf

theorem cexp_pi_third_re_pos : 0 < (cexp (π * I / 3)).re := by
  rw [show π * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem cexp_neg_pi_third_re_pos : 0 < (cexp (-(π * I / 3))).re := by
  rw [show -(π * I / 3) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- `c · c^{−α} = e^{θ(1−α)i}` for `c = e^{θi}`, `|θ| < π`. -/
theorem cexp_mul_cpow_neg {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) (α : ℂ) :
    cexp (θ * I) * cexp (θ * I) ^ (-α) = cexp (θ * (1 - α) * I) := by
  rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simpa using h1) (by simpa using h2),
    ← Complex.exp_add]
  congr 1; ring

/-- **9.10.17 in the strip `0 < ℜα < 1`**. -/
theorem mellin_airyAi_strip {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * (Airy.Ai t : ℂ) =
      Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3)) := by
  have hp := Real.pi_pos
  have e : ∀ t : ℝ, (t : ℂ) ^ (α - 1) * (Airy.Ai t : ℂ) =
      ((t : ℂ) ^ (α - 1) * airyRay (cexp (π * I / 3)) t -
        (t : ℂ) ^ (α - 1) * airyRay (cexp (-(π * I / 3))) t) / (2 * π * I) := fun t => by
    rw [← airyAi_ofReal, dlmf_9_5_4]; ring
  simp_rw [e]
  rw [integral_div, integral_sub (integrableOn_mellin_airyRay hα0 hα1 cexp_pi_third_re_pos)
    (integrableOn_mellin_airyRay hα0 hα1 cexp_neg_pi_third_re_pos),
    mellin_airyRay hα0 hα1 cexp_pi_third_re_pos, mellin_airyRay hα0 hα1 cexp_neg_pi_third_re_pos]
  -- the two rays
  have h1 : cexp (π * I / 3) * (Gamma α * cexp (π * I / 3) ^ (-α) *
      ((3 : ℂ) ^ (-(α + 2) / 3) * Gamma ((1 - α) / 3))) =
      cexp ((π / 3 : ℝ) * (1 - α) * I) * (Gamma α * ((3 : ℂ) ^ (-(α + 2) / 3) *
        Gamma ((1 - α) / 3))) := by
    rw [← cexp_mul_cpow_neg (θ := π / 3) (by linarith) (by linarith) α,
      show ((π / 3 : ℝ) : ℂ) * I = π * I / 3 by push_cast; ring]; ring
  have h2 : cexp (-(π * I / 3)) * (Gamma α * cexp (-(π * I / 3)) ^ (-α) *
      ((3 : ℂ) ^ (-(α + 2) / 3) * Gamma ((1 - α) / 3))) =
      cexp ((-(π / 3) : ℝ) * (1 - α) * I) * (Gamma α * ((3 : ℂ) ^ (-(α + 2) / 3) *
        Gamma ((1 - α) / 3))) := by
    rw [← cexp_mul_cpow_neg (θ := -(π / 3)) (by linarith) (by linarith) α,
      show ((-(π / 3) : ℝ) : ℂ) * I = -(π * I / 3) by push_cast; ring]; ring
  rw [h1, h2]
  -- `e^{iz} − e^{−iz} = 2i sin z`, `z = π(1−α)/3`
  set z : ℂ := (1 - α) / 3 with hz
  have hsin : cexp ((π / 3 : ℝ) * (1 - α) * I) - cexp ((-(π / 3) : ℝ) * (1 - α) * I) =
      2 * I * Complex.sin (π * z) := by
    rw [Complex.sin, hz]; push_cast
    have hI : I ^ 2 = -1 := I_sq
    ring_nf; rw [hI]; ring_nf
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsn : Complex.sin (π * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have := congrArg re hk
    simp [hz] at this
    have ha : (1 - α.re) / 3 = k := by
      have := this.trans (mul_comm _ _); exact mul_left_cancel₀ hp.ne' this
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
  have hG1 : Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero (fun m hm => by
    have := congrArg re hm; simp [hz] at this; linarith)
  have h1z : 1 - z = α / 3 + 2 / 3 := by rw [hz]; ring
  have h3 : (3 : ℂ) ^ (-(α + 2) / 3) = ((3 : ℂ) ^ ((α + 2) / 3))⁻¹ := by
    rw [show -(α + 2) / 3 = -((α + 2) / 3) by ring, cpow_neg]
  have h3n : (3 : ℂ) ^ ((α + 2) / 3) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => by norm_num at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  rw [← h1z, h3]
  rw [← sub_mul, hsin]
  field_simp
  rw [mul_assoc (Complex.sin (π * z) * Gamma α), hrefl]
  field_simp

/-! ### Analytic continuation to `ℜα > 0` -/

theorem airyAi_real_le_exp {t : ℝ} (ht : 1 ≤ t) : ‖(Airy.Ai t : ℂ)‖ ≤ Real.exp (-(2 / 3) * t) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨h0, h1⟩ := dlmf_9_7_15_Ai ht0
  rw [norm_real, Real.norm_of_nonneg h0]
  refine h1.trans ?_
  rw [airyAiPref, airyXi]
  have hden : 1 ≤ 2 * Real.sqrt π * t ^ (1 / 4 : ℝ) := by
    have h4 : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht (by norm_num)
    have hs : 1 ≤ Real.sqrt π := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    nlinarith
  have hexp : Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) ≤ Real.exp (-(2 / 3) * t) := by
    apply Real.exp_le_exp.2
    have : t ≤ t ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    linarith
  calc Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) / (2 * Real.sqrt π * t ^ (1 / 4 : ℝ)) ≤
      Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) := div_le_self (Real.exp_pos _).le hden
    _ ≤ _ := hexp

theorem differentiableAt_mellin_airyAi {α : ℂ} (hα : 0 < α.re) :
    DifferentiableAt ℂ (mellin fun t : ℝ => (Airy.Ai t : ℂ)) α := by
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 2 / 3) (b := 0) (by norm_num) ?_ ?_ ?_ hα
  · exact ((continuous_ofReal.comp continuous_airyAi_real).locallyIntegrable).locallyIntegrableOn _
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact airyAi_real_le_exp ht
  · refine IsBigO.of_bound Airy.c₁ ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one, norm_real, Real.norm_of_nonneg (dlmf_9_7_15_Ai ht).1]
    exact airyAi_le_c₁ ht.le

/-- The right side of 9.10.17. -/
noncomputable def airyMellinRHS (α : ℂ) : ℂ := Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3))

theorem ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -m := fun m h => by
  have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem differentiableAt_airyMellinRHS {α : ℂ} (hα : 0 < α.re) :
    DifferentiableAt ℂ airyMellinRHS α := by
  have hβ : 0 < (α / 3 + 2 / 3).re := by simp; linarith
  have h1 := Complex.differentiableAt_Gamma α (ne_neg_nat_of_re_pos hα)
  have h2 : DifferentiableAt ℂ (fun α : ℂ => (3 : ℂ) ^ ((α + 2) / 3)) α :=
    ((differentiableAt_id.add_const 2).div_const 3).const_cpow (Or.inl (by norm_num))
  have h3 : DifferentiableAt ℂ (fun α : ℂ => Gamma (α / 3 + 2 / 3)) α :=
    (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hβ)).comp α
      ((differentiableAt_id.div_const 3).add_const _)
  have hne : (3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3) ≠ 0 :=
    mul_ne_zero (by rw [Ne, cpow_eq_zero_iff]; exact fun h => by norm_num at h)
      (Complex.Gamma_ne_zero (ne_neg_nat_of_re_pos hβ))
  exact h1.div (h2.mul h3) hne

/-- **DLMF 9.10.17**: `∫₀^∞ t^{α−1} Ai(t) dt = Γ(α)/(3^{(α+2)/3} Γ(α/3 + 2/3))`, `ℜα > 0`. -/
theorem dlmf_9_10_17 {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * (Airy.Ai t : ℂ) =
      Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3)) := by
  set U : Set ℂ := {w | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (mellin fun t : ℝ => (Airy.Ai t : ℂ)) U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_mellin_airyAi hw).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ airyMellinRHS U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_airyMellinRHS hw).differentiableWithinAt) hUo
  have hpc : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
  have h0 : (1 / 2 : ℂ) ∈ U := by simp [hU]
  have hev : (mellin fun t : ℝ => (Airy.Ai t : ℂ)) =ᶠ[𝓝 (1 / 2 : ℂ)] airyMellinRHS := by
    have hV : {w : ℂ | 0 < w.re ∧ w.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).mem_nhds
        (by norm_num)
    filter_upwards [hV] with w hw
    rw [mellin]
    simp_rw [smul_eq_mul]
    exact mellin_airyAi_strip hw.1 hw.2
  have := hf.eqOn_of_preconnected_of_eventuallyEq hg hpc h0 hev (show α ∈ U from hα)
  rw [mellin] at this
  simp_rw [smul_eq_mul] at this
  exact this

/-- **DLMF 9.10.11**, first part: `∫₀^∞ Ai(t) dt = 1/3`. -/
theorem dlmf_9_10_11_pos : ∫ t in Ioi (0 : ℝ), Airy.Ai t = 1 / 3 := by
  have h := dlmf_9_10_17 (α := 1) (by norm_num)
  rw [show ((1 : ℂ) + 2) / 3 = 1 by norm_num, show (1 : ℂ) / 3 + 2 / 3 = 1 by norm_num,
    Complex.Gamma_one, cpow_one] at h
  simp only [sub_self, cpow_zero, one_mul] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast (by rw [h]; norm_num : ((∫ t in Ioi (0 : ℝ), Airy.Ai t : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ))

end Azurite.DLMF






