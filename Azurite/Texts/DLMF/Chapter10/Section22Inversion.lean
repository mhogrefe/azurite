/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14CosSin

@[expose] public section

/-!
# DLMF §10.22(v): pointwise inversion of integral transforms, general form

Let `K_R(y) = ∫₀^R Φ(x,t)Φ(y,t)dt`. If `K_R(y) − (1/π)sin(R(y−x))/(y−x)` integrates to `0` against
`f` in the limit `R → ∞`, then `∫₀^R Φ(x,t)∫Φ(y,t)f(y)dy dt → ½(f(x+) + f(x−))` for `f` integrable
(with the weight controlling `Φ`) and of bounded variation near `x` (`transform_inversion`): Fubini
and the Fourier inversion 1.14.3. `tendsto_osc` is Riemann–Lebesgue for the oscillating terms.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem tendsto_integral_cexp_mul {G : ℝ → ℂ} :
    Tendsto (fun R : ℝ => ∫ y : ℝ, cexp (I * (R * y)) * G y) atTop (𝓝 0) := by
  have h1 := Real.tendsto_integral_exp_smul_cocompact G
  have h2 : Tendsto (fun R : ℝ => -(R / (2 * π))) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ (atBot_le_cocompact (α := ℝ))
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
  refine (h1.comp h2).congr fun R => ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Real.fourierChar_apply', Circle.smul_def, smul_eq_mul, Circle.coe_exp]
  congr 2
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp

theorem tendsto_osc_cexp {l c s : ℝ} (hc : 0 < c) (hs : ∀ y, l < y → c ≤ y + s) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi l)) (κ : ℂ) :
    (∀ R : ℝ, IntegrableOn (fun y : ℝ => f y * (κ * cexp (I * (R * (y + s))) / (I * (y + s))))
      (Ioi l)) ∧
    Tendsto (fun R : ℝ => ∫ y in Ioi l, f y * (κ * cexp (I * (R * (y + s))) / (I * (y + s))))
      atTop (𝓝 0) := by
  have hpos : ∀ y ∈ Ioi l, ((y : ℂ) + s) ≠ 0 := fun y hy => by
    rw [← ofReal_add]; exact ofReal_ne_zero.2 (hc.trans_le (hs y hy)).ne'
  constructor
  · intro R
    have hm : ContinuousOn (fun y : ℝ => κ * cexp (I * (R * (y + s))) / (I * (y + s))) (Ioi l) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => mul_ne_zero I_ne_zero (hpos y hy)
    refine Integrable.mul_bdd (c := ‖κ‖ / c) hf (hm.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h1 := hs y hy
    rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, ← ofReal_add, ← ofReal_mul, mul_comm I,
      norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (hc.le.trans h1)]
    gcongr
  · set G : ℝ → ℂ := (Ioi l).indicator fun y => f y * (κ / (I * (y + s))) with hG
    have h1 := (tendsto_integral_cexp_mul (G := G))
    have hz : ∀ R : ℝ, ∫ y in Ioi l, f y * (κ * cexp (I * (R * (y + s))) / (I * (y + s))) =
        cexp (I * (R * s)) * ∫ y : ℝ, cexp (I * (R * y)) * G y := fun R => by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hG]
      by_cases hy : y ∈ Ioi l
      · rw [indicator_of_mem hy, indicator_of_mem hy,
          show I * ((R : ℂ) * (y + s)) = I * (R * s) + I * (R * y) by ring, Complex.exp_add]
        ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring
    simp only [hz]
    refine squeeze_zero_norm (fun R => ?_) (by simpa using h1.norm)
    rw [norm_mul, ← ofReal_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

/-- The oscillating terms: `∫ f(y)Re(κe^{iR(y+s)}/(i(y+s)))dy → 0`. -/
theorem tendsto_osc {l c s : ℝ} (hc : 0 < c) (hs : ∀ y, l < y → c ≤ y + s) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi l)) (κ : ℂ) :
    (∀ R : ℝ, IntegrableOn (fun y : ℝ => f y *
      ((κ * cexp (I * (R * (y + s))) / (I * (y + s))).re : ℝ)) (Ioi l)) ∧
    Tendsto (fun R : ℝ => ∫ y in Ioi l, f y *
      ((κ * cexp (I * (R * (y + s))) / (I * (y + s))).re : ℝ)) atTop (𝓝 0) := by
  have hf' : IntegrableOn (fun y => conj (f y)) (Ioi l) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  obtain ⟨i1, t1⟩ := tendsto_osc_cexp hc hs hf κ
  obtain ⟨i2, t2⟩ := tendsto_osc_cexp hc hs hf' κ
  have i3 : ∀ R : ℝ, IntegrableOn (fun y : ℝ =>
      conj (conj (f y) * (κ * cexp (I * (R * (y + s))) / (I * (y + s))))) (Ioi l) := fun R =>
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (i2 R)
  have e : ∀ R y : ℝ, f y * ((κ * cexp (I * (R * (y + s))) / (I * (y + s))).re : ℝ) =
      1 / 2 * (f y * (κ * cexp (I * (R * (y + s))) / (I * (y + s))) +
        conj (conj (f y) * (κ * cexp (I * (R * (y + s))) / (I * (y + s))))) := fun R y => by
    rw [map_mul, conj_conj, re_eq_add_conj]; ring
  simp only [e]
  refine ⟨fun R => ((i1 R).add (i3 R)).const_mul _, ?_⟩
  have h3 := ((t1.add ((Complex.continuous_conj.tendsto 0).comp t2)).const_mul (1 / 2 : ℂ))
  simp only [map_zero, add_zero, mul_zero] at h3
  refine h3.congr fun R => ?_
  rw [integral_const_mul, integral_add (i1 R) (i3 R), Function.comp_apply, integral_conj]

/-- The Dirichlet kernel on `(l, ∞)`. -/
theorem tendsto_dirichlet {l x δ : ℝ} (hδ : 0 < δ) (hδx : l < x - δ) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi l)) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    (∀ R : ℝ, IntegrableOn (fun y : ℝ => f y *
      ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) (Ioi l)) ∧
    Tendsto (fun R : ℝ => ∫ y in Ioi l, f y *
      ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) atTop (𝓝 ((Lp + Lm) / 2)) := by
  constructor
  · intro R
    refine Integrable.mul_bdd (c := 1 / π * |R|) hf ?_ (Eventually.of_forall fun y => ?_)
    · exact (by fun_prop : Measurable fun y : ℝ =>
        ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)).aestronglyMeasurable
    · rw [norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / π)]
      gcongr
      exact abs_sinc_le R (y - x)
  set F : ℝ → ℂ := (Ioi l).indicator f with hF
  have hFi : Integrable F := (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hxl : l < x := by linarith
  have hev : F =ᶠ[𝓝 x] f := by
    filter_upwards [Ioi_mem_nhds hxl] with y hy using indicator_of_mem hy _
  have hbF : BoundedVariationOn F (Icc (x - δ) (x + δ)) := by
    refine bv_of_eqOn hbv fun y hy => ?_
    exact (indicator_of_mem (show y ∈ Ioi l from hδx.trans_le hy.1) _).symm
  have h1 := dlmf_1_14_3 hFi hδ hbF (hp.congr' (hev.symm.filter_mono nhdsWithin_le_nhds))
    (hm.congr' (hev.symm.filter_mono nhdsWithin_le_nhds))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [partial_inverse_eq hFi x hR, ← integral_const_mul, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (μ := volume) (fun y => (Ioi l).indicator _ y) x]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [hF]
  by_cases hy : x + s ∈ Ioi l
  · rw [indicator_of_mem hy, indicator_of_mem hy, add_sub_cancel_left]; push_cast; ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring

/-- Fubini for the truncated transform. -/
theorem transform_fubini {l x : ℝ} (hx : l < x) {Φ : ℝ → ℝ → ℝ} {b w : ℝ → ℝ} {f : ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry Φ) (Ioi l ×ˢ Ioi 0))
    (hb : ∀ R, IntegrableOn b (Ioc 0 R))
    (hbd : ∀ y ∈ Ioi l, ∀ t ∈ Ioi (0 : ℝ), |Φ x t * Φ y t| ≤ b t * w y)
    (hf : IntegrableOn f (Ioi l)) (hw : IntegrableOn (fun y => w y * ‖f y‖) (Ioi l)) {R : ℝ}
    (hR : 0 ≤ R) :
    IntegrableOn (fun y => f y * ((∫ t in (0 : ℝ)..R, Φ x t * Φ y t : ℝ) : ℂ)) (Ioi l) ∧
    ∫ t in (0 : ℝ)..R, (Φ x t : ℂ) * ∫ y in Ioi l, (Φ y t : ℂ) * f y =
      ∫ y in Ioi l, f y * ((∫ t in (0 : ℝ)..R, Φ x t * Φ y t : ℝ) : ℂ) := by
  set F : ℝ → ℝ → ℂ := fun y t => f y * ((Φ x t * Φ y t : ℝ) : ℂ) with hF
  have hΦx : ContinuousOn (fun p : ℝ × ℝ => Φ x p.2) (Ioi l ×ˢ Ioc 0 R) :=
    hc.comp (f := fun p : ℝ × ℝ => (x, p.2)) (by fun_prop) fun p hp => ⟨hx, hp.2.1⟩
  have hΦy : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Ioi l ×ˢ Ioc 0 R) :=
    hc.mono fun p hp => ⟨hp.1, hp.2.1⟩
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi l)).prod (volume.restrict (Ioc 0 R))) := by
    refine ((Integrable.mul_prod hw (hb R))).mono' ?_ ?_
    · refine (hf.aestronglyMeasurable.comp_fst).mul ?_
      rw [Measure.prod_restrict]
      exact (continuous_ofReal.comp_continuousOn (hΦx.mul hΦy)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioc)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      have h1 := hbd p.1 hp.1 p.2 hp.2.1
      simp only [Function.uncurry, hF]
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc _ ≤ ‖f p.1‖ * (b p.2 * w p.1) := by gcongr
        _ = _ := by ring
  have hin : ∀ y : ℝ, ∫ t in Ioc (0 : ℝ) R, F y t =
      f y * ((∫ t in (0 : ℝ)..R, Φ x t * Φ y t : ℝ) : ℂ) := fun y => by
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, intervalIntegral.integral_of_le hR]
  refine ⟨hFi.integral_prod_left.congr (Eventually.of_forall hin), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hin), integral_integral_swap hFi,
    intervalIntegral.integral_of_le hR]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hF]; push_cast; ring

/-- Pointwise inversion. -/
theorem transform_inversion {l x δ : ℝ} (hδ : 0 < δ) (hδx : l < x - δ) {Φ : ℝ → ℝ → ℝ}
    {b w : ℝ → ℝ} {f : ℝ → ℂ} (hc : ContinuousOn (Function.uncurry Φ) (Ioi l ×ˢ Ioi 0))
    (hb : ∀ R, IntegrableOn b (Ioc 0 R))
    (hbd : ∀ y ∈ Ioi l, ∀ t ∈ Ioi (0 : ℝ), |Φ x t * Φ y t| ≤ b t * w y)
    (hf : IntegrableOn f (Ioi l)) (hw : IntegrableOn (fun y => w y * ‖f y‖) (Ioi l))
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm))
    (hE : Tendsto (fun R : ℝ => ∫ y in Ioi l, f y * (((∫ t in (0 : ℝ)..R, Φ x t * Φ y t) -
      1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (Φ x t : ℂ) * ∫ y in Ioi l, (Φ y t : ℂ) * f y) atTop
      (𝓝 ((Lp + Lm) / 2)) := by
  obtain ⟨i1, t1⟩ := tendsto_dirichlet hδ hδx hf hbv hp hm
  have h := hE.add t1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  obtain ⟨i2, e2⟩ := transform_fubini (by linarith : l < x) hc hb hbd hf hw hR
  have h3 : ∫ y in Ioi l, f y * (((∫ t in (0 : ℝ)..R, Φ x t * Φ y t) -
      1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ) =
      (∫ y in Ioi l, f y * ((∫ t in (0 : ℝ)..R, Φ x t * Φ y t : ℝ) : ℂ)) -
        ∫ y in Ioi l, f y * ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ) := by
    rw [← integral_sub i2 (i1 R)]
    exact integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
  rw [e2, h3]; ring

/-- Dominated error terms. -/
theorem tendsto_dominated_error {l x : ℝ} {f : ℝ → ℂ} {w : ℝ → ℝ} {C : ℝ}
    (hw : IntegrableOn (fun y => w y * ‖f y‖) (Ioi l)) {d : ℝ → ℝ → ℝ}
    (hi : ∀ᶠ R in atTop, AEStronglyMeasurable (fun y => f y * (d R y : ℂ)) (volume.restrict (Ioi l)))
    (hd : ∀ᶠ R in atTop, ∀ y ∈ Ioi l, y ≠ x → |d R y| ≤ C * w y)
    (h0 : ∀ y ∈ Ioi l, y ≠ x → Tendsto (fun R => d R y) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ y in Ioi l, f y * (d R y : ℂ)) atTop (𝓝 0) := by
  have hne : ∀ᵐ y : ℝ ∂(volume.restrict (Ioi l)), y ≠ x := ae_restrict_of_ae (by simp [ae_iff])
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi l))
    (F := fun R y => f y * (d R y : ℂ)) (f := fun _ => (0 : ℂ)) (l := atTop)
    (fun y => C * (w y * ‖f y‖)) hi ?_ (hw.const_mul C) ?_
  · simpa using h
  · filter_upwards [hd] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with y hy hyx
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ ‖f y‖ * (C * w y) := by gcongr; exact hR y hy hyx
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with y hy hyx
    have := ((continuous_ofReal.tendsto 0).comp (h0 y hy hyx)).const_mul (f y)
    rw [ofReal_zero, mul_zero] at this
    exact this

end Azurite.DLMF
