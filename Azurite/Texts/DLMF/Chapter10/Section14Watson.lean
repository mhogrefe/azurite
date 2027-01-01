/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section14

@[expose] public section

/-!
# DLMF §10.14: Watson's representation of `J_ν(νx)` (Watson 1922, §8.5)

For `ν > 0`, `0 < x ≤ 1` (Watson §8.5 (1)):
`J_ν(νx) = (1/π) ∫₀^π e^{−νF(θ,x)} dθ`, where
`F(θ,x) = ln((θ + √G)/(x sin θ)) − cot θ · √G`, `G = θ² − x² sin² θ`.

Watson deforms Schläfli's contour (10.9.17) to the path `w = ln r + iθ`,
`r + 1/r = 2θ/(x sin θ)`, on which `x sinh w − w = −F(θ,x)` is real. Here the deformation is
done with a primitive `P` of the entire integrand `f(w) = e^{ν(x sinh w − w)}`
(`Differentiable.isExactOn_univ`): on `[a, b] ⊂ (0, π)` the imaginary parts of `P` along the
curve, along the imaginary axis and along horizontal segments give
`∫ₐᵇ e^{−νF} = ∫ₐᵇ cos(ν(x sin θ − θ)) + ℑ(∫₀^{u(b)} f(t + ib) dt) − ℑ(…a…)`; letting `a → 0⁺`,
`b → π⁻` gives Schläfli's form 10.9.6, already proved.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `G(θ, x) = θ² − x² sin² θ`. -/
noncomputable def watsonG (x θ : ℝ) : ℝ := θ ^ 2 - x ^ 2 * Real.sin θ ^ 2

/-- `r(θ, x) = (θ + √G)/(x sin θ)`, the larger root of `r + 1/r = 2θ/(x sin θ)`. -/
noncomputable def watsonR (x θ : ℝ) : ℝ := (θ + √(watsonG x θ)) / (x * Real.sin θ)

/-- Watson's `F(θ, x) = ln r − cot θ · √G`. -/
noncomputable def watsonF (x θ : ℝ) : ℝ :=
  Real.log (watsonR x θ) - Real.cos θ / Real.sin θ * √(watsonG x θ)

/-- `F(0, x) = ln((1 + √(1 − x²))/x) − √(1 − x²)` (the limit `θ → 0⁺`). -/
noncomputable def watsonF0 (x : ℝ) : ℝ := Real.log ((1 + √(1 - x ^ 2)) / x) - √(1 - x ^ 2)

section

variable {x θ : ℝ}

theorem sin_pos_of_mem_Ioo_pi (hθ : θ ∈ Ioo 0 π) : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

theorem watsonG_pos (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) : 0 < watsonG x θ := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hlt := Real.sin_lt hθ.1
  unfold watsonG
  have : x ^ 2 * Real.sin θ ^ 2 ≤ Real.sin θ ^ 2 := by
    have : x ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.sin θ)]
  nlinarith

theorem watsonR_pos (hx : 0 < x) (hθ : θ ∈ Ioo 0 π) : 0 < watsonR x θ := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  unfold watsonR
  exact div_pos (by positivity [hθ.1]) (by positivity)

theorem sqrt_watsonG_sq (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    √(watsonG x θ) ^ 2 = θ ^ 2 - x ^ 2 * Real.sin θ ^ 2 := by
  rw [Real.sq_sqrt (watsonG_pos hx hx1 hθ).le]; rfl

theorem watsonR_inv (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    (watsonR x θ)⁻¹ = (θ - √(watsonG x θ)) / (x * Real.sin θ) := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hq := sqrt_watsonG_sq hx hx1 hθ
  have hp : 0 < θ + √(watsonG x θ) := by positivity [hθ.1]
  unfold watsonR
  rw [inv_div]
  field_simp
  linear_combination hq

/-- On Watson's path `w = ln r + iθ`: `x sinh w − w = −F(θ, x)`. -/
theorem watson_path (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    x * Complex.sinh ((Real.log (watsonR x θ) : ℂ) + θ * I) - ((Real.log (watsonR x θ) : ℂ) + θ * I) =
      ((-watsonF x θ : ℝ) : ℂ) := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hR := watsonR_pos hx hθ
  have hRi := watsonR_inv hx hx1 hθ
  have hsh : Real.sinh (Real.log (watsonR x θ)) = √(watsonG x θ) / (x * Real.sin θ) := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hR, hRi]; unfold watsonR; field_simp; ring
  have hch : Real.cosh (Real.log (watsonR x θ)) = θ / (x * Real.sin θ) := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hR, hRi]; unfold watsonR; field_simp; ring
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_cos, ← ofReal_sin, hsh, hch]
  have hsC : Complex.sin (θ : ℂ) ≠ 0 := by rw [← ofReal_sin]; exact ofReal_ne_zero.2 hs.ne'
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  unfold watsonF
  push_cast
  field_simp
  ring


theorem hasDerivAt_watsonG (x θ : ℝ) :
    HasDerivAt (watsonG x) (2 * θ - x ^ 2 * (2 * Real.sin θ * Real.cos θ)) θ := by
  have := (hasDerivAt_pow 2 θ).sub (((Real.hasDerivAt_sin θ).pow 2).const_mul (x ^ 2))
  exact this.congr_deriv (by push_cast; ring)

/-- Watson §8.5 (3): `∂F/∂θ = (1 − θ cot θ)²/√G + √G`. -/
theorem hasDerivAt_watsonF (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (watsonF x)
      ((1 - θ * (Real.cos θ / Real.sin θ)) ^ 2 / √(watsonG x θ) + √(watsonG x θ)) θ := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hGp := watsonG_pos hx hx1 hθ
  have hq := sqrt_watsonG_sq hx hx1 hθ
  have hqp : 0 < √(watsonG x θ) := Real.sqrt_pos.2 hGp
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsq := (hasDerivAt_watsonG x θ).sqrt hGp.ne'
  have hR := ((hasDerivAt_id' θ).add hsq).div ((Real.hasDerivAt_sin θ).const_mul x)
    (by positivity)
  have hl := hR.log (by
    show (θ + √(watsonG x θ)) / (x * Real.sin θ) ≠ 0
    exact (watsonR_pos hx hθ).ne')
  have hc := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs.ne'
  have h := hl.sub (hc.mul hsq)
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, Pi.add_apply]
  generalize √(watsonG x θ) = q at hq hqp ⊢
  generalize Real.sin θ = s at hs hq hcs ⊢
  generalize Real.cos θ = c at hcs ⊢
  have hθp := hθ.1
  have hθq : θ + q ≠ 0 := by positivity
  field_simp
  linear_combination (c ^ 2 * q + c ^ 2 * θ - c * s) * hq


theorem watsonF_deriv_nonneg (x θ : ℝ) :
    0 ≤ (1 - θ * (Real.cos θ / Real.sin θ)) ^ 2 / √(watsonG x θ) + √(watsonG x θ) := by
  positivity

theorem monotoneOn_watsonF (hx : 0 < x) (hx1 : x ≤ 1) : MonotoneOn (watsonF x) (Ioo 0 π) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 π) ?_ ?_ ?_
  · exact fun θ hθ => (hasDerivAt_watsonF hx hx1 hθ).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun θ hθ => (hasDerivAt_watsonF hx hx1 hθ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro θ hθ
    rw [(hasDerivAt_watsonF hx hx1 hθ).deriv]
    exact watsonF_deriv_nonneg x θ

theorem tendsto_div_sin_zero : Tendsto (fun θ : ℝ => θ / Real.sin θ) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.tendsto_sin_div_nhdsNE_zero.inv₀ one_ne_zero).mono_left
    (nhdsWithin_mono _ (fun y (hy : y ∈ Ioi (0 : ℝ)) => mem_compl_singleton_iff.2 (ne_of_gt hy)))
  simpa [inv_div] using h

/-- `F(θ,x)` and `r(θ,x)` through `q = θ/sin θ`. -/
theorem watsonR_eq_q (hx : 0 < x) (hθ : θ ∈ Ioo 0 π) :
    watsonR x θ = (θ / Real.sin θ + √((θ / Real.sin θ) ^ 2 - x ^ 2)) / x ∧
    √(watsonG x θ) = Real.sin θ * √((θ / Real.sin θ) ^ 2 - x ^ 2) := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hG : watsonG x θ = Real.sin θ ^ 2 * ((θ / Real.sin θ) ^ 2 - x ^ 2) := by
    unfold watsonG; field_simp
  have h2 : √(watsonG x θ) = Real.sin θ * √((θ / Real.sin θ) ^ 2 - x ^ 2) := by
    rw [hG, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  refine ⟨?_, h2⟩
  unfold watsonR
  rw [h2]
  field_simp

theorem tendsto_watsonR_zero (hx : 0 < x) :
    Tendsto (watsonR x) (𝓝[>] 0) (𝓝 ((1 + √(1 - x ^ 2)) / x)) := by
  have hq := tendsto_div_sin_zero
  have h := ((hq.add (((hq.pow 2).sub (tendsto_const_nhds (x := x ^ 2))).sqrt)).div_const x)
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  exact (watsonR_eq_q hx hθ).1.symm

theorem tendsto_watsonF_zero (hx : 0 < x) :
    Tendsto (watsonF x) (𝓝[>] 0) (𝓝 (watsonF0 x)) := by
  have hq := tendsto_div_sin_zero
  have hR0 : (1 + √(1 - x ^ 2)) / x ≠ 0 := by positivity
  have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ((tendsto_watsonR_zero hx).log hR0).sub
    (hc.mul (((hq.pow 2).sub (tendsto_const_nhds (x := x ^ 2))).sqrt))
  rw [one_pow, one_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  have hs := sin_pos_of_mem_Ioo_pi hθ
  unfold watsonF
  rw [(watsonR_eq_q hx hθ).2]
  field_simp

/-- Watson §8.5 (5): `F(θ, x) ≥ F(0, x)`. -/
theorem watsonF0_le (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) : watsonF0 x ≤ watsonF x θ := by
  refine le_of_tendsto (tendsto_watsonF_zero hx) ?_
  filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
  exact monotoneOn_watsonF hx hx1 ⟨hε.1, hε.2.trans hθ.2⟩ hθ hε.2.le


end

/-! ### The contour deformation via a primitive -/

/-- The entire integrand `f(w) = e^{ν(x sinh w − w)}` of Schläfli's integral at argument `νx`. -/
noncomputable def watsonKer (ν x : ℝ) (w : ℂ) : ℂ := cexp (ν * (x * Complex.sinh w - w))

theorem differentiable_watsonKer (ν x : ℝ) : Differentiable ℂ (watsonKer ν x) := by
  unfold watsonKer; fun_prop

/-- Watson's path `θ ↦ ln r(θ) + iθ`. -/
noncomputable def watsonPath (x θ : ℝ) : ℂ := (Real.log (watsonR x θ) : ℂ) + θ * I

section

variable {ν x θ : ℝ}

theorem watsonKer_path (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    watsonKer ν x (watsonPath x θ) = (Real.exp (-(ν * watsonF x θ)) : ℂ) := by
  unfold watsonKer watsonPath
  rw [watson_path hx hx1 hθ, ofReal_exp]
  push_cast; ring_nf

theorem hasDerivAt_log_watsonR (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    DifferentiableAt ℝ (fun θ => Real.log (watsonR x θ)) θ := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hGp := watsonG_pos hx hx1 hθ
  have hsq := (hasDerivAt_watsonG x θ).sqrt hGp.ne'
  have hR := ((hasDerivAt_id' θ).add hsq).div ((Real.hasDerivAt_sin θ).const_mul x)
    (by positivity)
  exact (hR.log (by
    show (θ + √(watsonG x θ)) / (x * Real.sin θ) ≠ 0
    exact (watsonR_pos hx hθ).ne')).differentiableAt

theorem hasDerivAt_watsonPath (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (watsonPath x)
      (((deriv (fun θ : ℝ => Real.log (watsonR x θ)) θ : ℝ) : ℂ) + I) θ := by
  have h1 := (hasDerivAt_log_watsonR hx hx1 hθ).hasDerivAt.ofReal_comp
  have h2 := ((hasDerivAt_id' θ).ofReal_comp).mul_const I
  exact (h1.add h2).congr_deriv (by rw [ofReal_one, one_mul])

theorem hasDerivAt_im_comp {P : ℂ → ℂ} {p : ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hP : HasDerivAt P p (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (P (γ s)).im) (p * γ').im t := by
  have h := hP.comp t hγ
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h


theorem continuousOn_watsonF (hx : 0 < x) (hx1 : x ≤ 1) : ContinuousOn (watsonF x) (Ioo 0 π) :=
  fun _ hθ => (hasDerivAt_watsonF hx hx1 hθ).continuousAt.continuousWithinAt

theorem mem_Ioo_of_uIcc {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) (hθ : θ ∈ uIcc a b) :
    θ ∈ Ioo 0 π := by
  rw [uIcc_of_le hab] at hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Along Watson's path: `∫ₐᵇ e^{−νF} = ℑP(w(b)) − ℑP(w(a))`. -/
theorem integral_exp_watsonF {P : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (watsonKer ν x z) z)
    (hx : 0 < x) (hx1 : x ≤ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) :
    ∫ θ in a..b, Real.exp (-(ν * watsonF x θ)) =
      (P (watsonPath x b)).im - (P (watsonPath x a)).im := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => (P (watsonPath x θ)).im)
    (fun θ hθ => ?_) ?_
  · have hθ' := mem_Ioo_of_uIcc ha hab hb hθ
    refine (hasDerivAt_im_comp (hP _) (hasDerivAt_watsonPath hx hx1 hθ')).congr_deriv ?_
    rw [watsonKer_path hx hx1 hθ']
    simp only [mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, zero_mul, add_zero, zero_add,
      mul_one]
  · refine ContinuousOn.intervalIntegrable ?_
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul ((continuousOn_watsonF hx hx1).mono
        fun θ hθ => mem_Ioo_of_uIcc ha hab hb hθ)).neg)

theorem watsonKer_mul_I (θ : ℝ) :
    watsonKer ν x (θ * I) = cexp (((ν * (x * Real.sin θ - θ) : ℝ) : ℂ) * I) := by
  unfold watsonKer
  rw [Complex.sinh_mul_I, ← ofReal_sin]
  push_cast; ring_nf

/-- Along the imaginary axis: `∫ₐᵇ cos(ν(x sin θ − θ)) = ℑP(ib) − ℑP(ia)`. -/
theorem integral_cos_watson {P : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (watsonKer ν x z) z) (a b : ℝ) :
    ∫ θ in a..b, Real.cos (ν * (x * Real.sin θ - θ)) = (P (b * I)).im - (P (a * I)).im := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ => (P (θ * I)).im)
    (fun θ _ => ?_) ?_
  · refine (hasDerivAt_im_comp (hP _) (((hasDerivAt_id' θ).ofReal_comp).mul_const I)).congr_deriv ?_
    rw [watsonKer_mul_I, ofReal_one, one_mul, show ∀ z : ℂ, (z * I).im = z.re from fun z => by simp]
    exact Complex.exp_ofReal_mul_I_re _
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (ν * (x * Real.sin θ - θ))).intervalIntegrable _ _

/-- Along a horizontal segment: `∫₀ᵁ f(t + iθ) dt = P(U + iθ) − P(iθ)`. -/
theorem integral_watsonKer_horizontal {P : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (watsonKer ν x z) z)
    (U θ : ℝ) : ∫ t in (0 : ℝ)..U, watsonKer ν x (t + θ * I) = P (U + θ * I) - P (θ * I) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => P (t + θ * I)) (watsonKer ν x (t + θ * I)) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ => P (z + θ * I)) (watsonKer ν x (t + θ * I)) (t : ℂ) := by
      have := (hP ((t : ℂ) + θ * I)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).add_const (θ * I))
      rw [mul_one] at this
      exact this
    exact h1.comp_ofReal
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := U)
    (f := fun t : ℝ => P (t + θ * I)) (fun t _ => hd t)
    (((differentiable_watsonKer ν x).continuous.comp
      (continuous_ofReal.add continuous_const)).intervalIntegrable 0 U)
  simpa using h

/-- `ℑP` is constant on the real axis (`f` is real there). -/
theorem im_primitive_ofReal {P : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (watsonKer ν x z) z) (t : ℝ) :
    (P t).im = (P 0).im := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (P s).im) 0 s := fun s => by
    refine (hasDerivAt_im_comp (hP _) ((hasDerivAt_id' s).ofReal_comp)).congr_deriv ?_
    have hk : watsonKer ν x (s : ℂ) = ((Real.exp (ν * (x * Real.sinh s - s)) : ℝ) : ℂ) := by
      unfold watsonKer; rw [ofReal_exp]; push_cast; ring_nf
    rw [hk, ofReal_one, mul_one, ofReal_im]
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa using this


theorem measurable_watsonF (x : ℝ) : Measurable (watsonF x) := by
  unfold watsonF watsonR watsonG; fun_prop

theorem intervalIntegrable_exp_watsonF (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    IntervalIntegrable (fun θ => Real.exp (-(ν * watsonF x θ))) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  refine Measure.integrableOn_of_bounded (M := Real.exp (-(ν * watsonF0 x))) (by simp)
    ((measurable_const.mul (measurable_watsonF x)).neg.exp.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (by nlinarith [watsonF0_le hx hx1 hθ])

theorem tendsto_watsonPath_zero (hx : 0 < x) :
    Tendsto (watsonPath x) (𝓝[>] 0) (𝓝 ((Real.log ((1 + √(1 - x ^ 2)) / x) : ℝ) : ℂ)) := by
  have hR0 : (1 + √(1 - x ^ 2)) / x ≠ 0 := by positivity
  have h1 := (continuous_ofReal.tendsto _).comp ((tendsto_watsonR_zero hx).log hR0)
  have h2 : Tendsto (fun θ : ℝ => (θ : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_ofReal.mul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun θ : ℝ => (θ : ℂ) * I)
    simpa using this
  have := h1.add h2
  rw [add_zero] at this
  exact this

theorem re_sinh_add_mul_I (t b : ℝ) :
    (Complex.sinh (t + b * I)).re = Real.sinh t * Real.cos b := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_cos, ← ofReal_sin]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_mul,
    add_zero, sub_self, mul_im]

theorem norm_watsonKer_le (hν : 0 ≤ ν) (hx : 0 ≤ x) {t b : ℝ} (ht : 0 ≤ t) (hb : Real.cos b ≤ 0) :
    ‖watsonKer ν x (t + b * I)‖ ≤ Real.exp (-ν * t) := by
  unfold watsonKer
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hre : ((ν : ℂ) * (x * Complex.sinh (t + b * I) - (t + b * I))).re =
      ν * (x * (Real.sinh t * Real.cos b) - t) := by
    rw [← re_sinh_add_mul_I]; simp
  rw [hre]
  have : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 ht
  have : x * (Real.sinh t * Real.cos b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx (mul_nonpos_of_nonneg_of_nonpos this hb)
  nlinarith

theorem tendsto_log_watsonR_pi (hx : 0 < x) :
    Tendsto (fun b => Real.log (watsonR x b)) (𝓝[<] π) atTop := by
  have hs : Tendsto Real.sin (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sin.tendsto π).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb
      exact sin_pos_of_mem_Ioo_pi hb
  have h1 : Tendsto (fun b => (Real.sin b)⁻¹) (𝓝[<] π) atTop := tendsto_inv_nhdsGT_zero.comp hs
  have h2 : Tendsto (fun b : ℝ => b / x) (𝓝[<] π) (𝓝 (π / x)) :=
    ((continuous_id.div_const x).tendsto π).mono_left nhdsWithin_le_nhds
  have h3 := h2.pos_mul_atTop (by positivity) h1
  have h4 : Tendsto (watsonR x) (𝓝[<] π) atTop := by
    refine tendsto_atTop_mono' _ ?_ h3
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb
    have hsb := sin_pos_of_mem_Ioo_pi hb
    unfold watsonR
    calc b / x * (Real.sin b)⁻¹ = b / (x * Real.sin b) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (by positivity)
  exact Real.tendsto_log_atTop.comp h4


theorem tendsto_horizontal_pi (hν : 0 < ν) (hx : 0 < x) :
    Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..Real.log (watsonR x b), watsonKer ν x (t + b * I)) (𝓝[<] π)
      (𝓝 (∫ t in Ioi (0 : ℝ), watsonKer ν x (t + π * I))) := by
  have hu := tendsto_log_watsonR_pi hx
  have hrepr : ∀ U : ℝ, 0 ≤ U → ∀ b : ℝ, ∫ t in (0 : ℝ)..U, watsonKer ν x (t + b * I) =
      ∫ t in Ioi (0 : ℝ), (Iic U).indicator (fun t : ℝ => watsonKer ν x (t + b * I)) t := by
    intro U hU b
    rw [intervalIntegral.integral_of_le hU, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  have hcont : ∀ b : ℝ, Continuous fun t : ℝ => watsonKer ν x (t + b * I) := fun b =>
    (differentiable_watsonKer ν x).continuous.comp (continuous_ofReal.add continuous_const)
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun (b : ℝ) (t : ℝ) => (Iic (Real.log (watsonR x b))).indicator
      (fun t : ℝ => watsonKer ν x (t + b * I)) t)
    (fun t => Real.exp (-ν * t)) ?_ ?_ (integrableOn_exp_mul_Ioi (by linarith) 0) ?_)
  · filter_upwards [hu.eventually_ge_atTop 0] with b hb
    exact (hrepr _ hb b).symm
  · exact Eventually.of_forall fun b =>
      ((hcont b).aestronglyMeasurable.indicator measurableSet_Iic)
  · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : π / 2 < π)] with b hb
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    exact (norm_indicator_le_norm_self _ _).trans (norm_watsonKer_le hν.le hx.le (le_of_lt ht)
      (Real.cos_nonpos_of_pi_div_two_le_of_le hb.1.le (by linarith [hb.2, Real.pi_pos])))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_
    have hev : ∀ᶠ b in 𝓝[<] π, (Iic (Real.log (watsonR x b))).indicator
        (fun t : ℝ => watsonKer ν x (t + b * I)) t = watsonKer ν x (t + b * I) :=
      (hu.eventually_ge_atTop t).mono fun b hb => indicator_of_mem hb _
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hb : Tendsto (fun b : ℝ => (t : ℂ) + b * I) (𝓝[<] π) (𝓝 ((t : ℂ) + π * I)) :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto π).mono_left
        nhdsWithin_le_nhds
    exact ((differentiable_watsonKer ν x).continuous.tendsto _).comp hb

theorem watsonKer_add_pi_I (t : ℝ) :
    watsonKer ν x (t + π * I) =
      cexp (((-(ν * π)) : ℝ) * I) * ((Real.exp (-(ν * x * Real.sinh t) - ν * t) : ℝ) : ℂ) := by
  unfold watsonKer
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi, Complex.cos_pi,
    ofReal_exp, ← Complex.exp_add]
  push_cast
  ring_nf


/-- **Watson §8.5 (1)**: `J_ν(νx) = (1/π) ∫₀^π e^{−νF(θ,x)} dθ`, `ν > 0`, `0 < x ≤ 1`. -/
theorem besselJ_mul_eq_integral_watsonF (hν : 0 < ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    besselJ ν ((ν * x : ℝ) : ℂ) =
      ((1 / π * ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF x θ)) : ℝ) : ℂ) := by
  obtain ⟨P, hP'⟩ := (differentiable_watsonKer ν x).isExactOn_univ
  have hP : ∀ z, HasDerivAt P (watsonKer ν x z) z := fun z => hP' z (mem_univ z)
  have hπ := Real.pi_pos
  set e : ℝ → ℝ := fun θ => Real.exp (-(ν * watsonF x θ)) with he_def
  set c : ℝ → ℝ := fun θ => Real.cos (ν * (x * Real.sin θ - θ)) with hc_def
  set D : ℝ → ℝ := fun b => (P (watsonPath x b)).im - (P (b * I)).im with hD_def
  have he := intervalIntegrable_exp_watsonF hν.le hx hx1
  have hc : IntervalIntegrable c volume 0 π :=
    (by fun_prop : Continuous c).intervalIntegrable _ _
  have hpe := intervalIntegral.continuousOn_primitive_interval' he left_mem_uIcc
  have hpc := intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc
  have hI0 : uIcc 0 π ∈ 𝓝[>] (0 : ℝ) := by rw [uIcc_of_le hπ.le]; exact Icc_mem_nhdsGT hπ
  have hIπ : uIcc 0 π ∈ 𝓝[<] π := by rw [uIcc_of_le hπ.le]; exact Icc_mem_nhdsLT hπ
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π → ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 π →
      IntervalIntegrable f volume a b := fun ha hab hb f hf =>
    hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hπ.le]; exact Icc_subset_Icc ha hb)
  -- the identity on `(0, b]`
  have key : ∀ b ∈ Ioo 0 π, (∫ θ in (0 : ℝ)..b, e θ) - (∫ θ in (0 : ℝ)..b, c θ) = D b := by
    intro b hb
    have h1 : Tendsto (fun a => (∫ θ in a..b, e θ) - (∫ θ in a..b, c θ)) (𝓝[>] 0)
        (𝓝 ((∫ θ in (0 : ℝ)..b, e θ) - (∫ θ in (0 : ℝ)..b, c θ))) := by
      have ze : Tendsto (fun a => ∫ θ in (0 : ℝ)..a, e θ) (𝓝[>] 0) (𝓝 0) := by
        have := ((hpe 0 left_mem_uIcc).mono_of_mem_nhdsWithin hI0).tendsto
        simpa using this
      have zc : Tendsto (fun a => ∫ θ in (0 : ℝ)..a, c θ) (𝓝[>] 0) (𝓝 0) := by
        have := ((hpc 0 left_mem_uIcc).mono_of_mem_nhdsWithin hI0).tendsto
        simpa using this
      have := (tendsto_const_nhds (x := (∫ θ in (0 : ℝ)..b, e θ) - (∫ θ in (0 : ℝ)..b, c θ))).sub
        (ze.sub zc)
      rw [sub_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
      rw [← intervalIntegral.integral_interval_sub_left (hsub le_rfl hb.1.le hb.2.le e he)
        (hsub le_rfl ha.1.le (ha.2.trans hb.2).le e he),
        ← intervalIntegral.integral_interval_sub_left (hsub le_rfl hb.1.le hb.2.le c hc)
          (hsub le_rfl ha.1.le (ha.2.trans hb.2).le c hc)]
      ring
    have h2 : Tendsto (fun a => D b - D a) (𝓝[>] 0) (𝓝 (D b - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hw := tendsto_watsonPath_zero hx
      have hP0 : Continuous P := continuous_iff_continuousAt.2 fun z => (hP z).continuousAt
      have t1 := (continuous_im.tendsto _).comp ((hP0.tendsto _).comp hw)
      have t2 : Tendsto (fun a : ℝ => (P (a * I)).im) (𝓝[>] 0) (𝓝 (P 0).im) := by
        have hc : Continuous fun a : ℝ => (P (a * I)).im :=
          continuous_im.comp (hP0.comp (continuous_ofReal.mul continuous_const))
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      have := t1.sub t2
      rw [im_primitive_ofReal hP, sub_self] at this
      exact this
    refine tendsto_nhds_unique h1 (h2.congr' ?_) |>.trans (sub_zero _)
    filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
    have ha' : 0 < a := ha.1
    rw [integral_exp_watsonF hP hx hx1 ha' ha.2.le hb.2, integral_cos_watson hP]
    simp only [hD_def]; ring
  -- `b → π⁻`
  have hL : Tendsto (fun b => (∫ θ in (0 : ℝ)..b, e θ) - (∫ θ in (0 : ℝ)..b, c θ)) (𝓝[<] π)
      (𝓝 ((∫ θ in (0 : ℝ)..π, e θ) - (∫ θ in (0 : ℝ)..π, c θ))) :=
    ((hpe π right_mem_uIcc).mono_of_mem_nhdsWithin hIπ).tendsto.sub
      ((hpc π right_mem_uIcc).mono_of_mem_nhdsWithin hIπ).tendsto
  have hR : Tendsto D (𝓝[<] π) (𝓝 (∫ t in Ioi (0 : ℝ), watsonKer ν x (t + π * I)).im) := by
    refine ((continuous_im.tendsto _).comp (tendsto_horizontal_pi hν hx)).congr' ?_
    refine Eventually.of_forall fun b => ?_
    simp only [Function.comp_apply, hD_def]
    rw [integral_watsonKer_horizontal hP, sub_im]; rfl
  have hlim : (∫ θ in (0 : ℝ)..π, e θ) - (∫ θ in (0 : ℝ)..π, c θ) =
      (∫ t in Ioi (0 : ℝ), watsonKer ν x (t + π * I)).im := by
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hπ] with b hb
    exact (key b hb).symm
  -- the ray integral
  set r := ∫ t in Ioi (0 : ℝ), Real.exp (-(ν * x * Real.sinh t) - ν * t) with hr
  have hV : ∫ t in Ioi (0 : ℝ), watsonKer ν x (t + π * I) =
      cexp (((-(ν * π)) : ℝ) * I) * (r : ℂ) := by
    simp_rw [watsonKer_add_pi_I]
    rw [integral_const_mul, integral_complex_ofReal]
  rw [hV, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg] at hlim
  -- Schläfli 10.9.6
  rw [dlmf_10_9_6_real (ν : ℂ) (by positivity : 0 < ν * x)]
  have hcos : ∫ θ in (0 : ℝ)..π, cos (((ν * x : ℝ) : ℂ) * Real.sin θ - ν * θ) = ((∫ θ in (0 : ℝ)..π, c θ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hc_def]
    rw [ofReal_cos]; push_cast; ring_nf
  have hray : ∫ t in Ioi (0 : ℝ), cexp (-(((ν * x) * Real.sinh t : ℝ) : ℂ) - ν * t) = (r : ℂ) := by
    rw [hr, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ofReal_exp]; push_cast; ring_nf
  rw [hcos, hray, show sin ((ν : ℂ) * π) = ((Real.sin (ν * π) : ℝ) : ℂ) by push_cast; rfl]
  have : ∫ θ in (0 : ℝ)..π, e θ = (∫ θ in (0 : ℝ)..π, c θ) - Real.sin (ν * π) * r := by linarith
  rw [this]
  push_cast
  ring


theorem integral_exp_watsonF_pos (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF x θ)) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_exp_watsonF hν hx hx1)
    (fun _ _ => Real.exp_pos _) Real.pi_pos

theorem integral_exp_watsonF_le (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF x θ)) ≤ π * Real.exp (-(ν * watsonF0 x)) := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (a := 0) (b := π) (μ := volume)
    (f := fun θ => Real.exp (-(ν * watsonF x θ))) (g := fun _ => Real.exp (-(ν * watsonF0 x)))
    Real.pi_pos.le (intervalIntegrable_exp_watsonF hν hx hx1) intervalIntegrable_const
    (fun θ hθ => Real.exp_le_exp.2 (by nlinarith [watsonF0_le hx hx1 hθ]))
  simpa using h

/-- `e^{−νF(0,x)} = x^ν exp(ν√(1−x²)) / (1 + √(1−x²))^ν`. -/
theorem exp_neg_watsonF0 (ν : ℝ) (hx : 0 < x) :
    Real.exp (-(ν * watsonF0 x)) = x ^ ν * Real.exp (ν * √(1 - x ^ 2)) / (1 + √(1 - x ^ 2)) ^ ν := by
  have hp : 0 < 1 + √(1 - x ^ 2) := by positivity
  unfold watsonF0
  rw [show -(ν * (Real.log ((1 + √(1 - x ^ 2)) / x) - √(1 - x ^ 2))) =
      ν * Real.log x - ν * Real.log (1 + √(1 - x ^ 2)) + ν * √(1 - x ^ 2) by
    rw [Real.log_div hp.ne' hx.ne']; ring,
    Real.exp_add, Real.exp_sub, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hp]
  ring_nf

/-- `J_ν(νx) > 0` for `ν ≥ 0`, `0 < x ≤ 1`. -/
theorem besselJ_mul_pos (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < (besselJ ν ((ν * x : ℝ) : ℂ)).re ∧ (besselJ ν ((ν * x : ℝ) : ℂ)).im = 0 := by
  rcases hν.lt_or_eq with hν | rfl
  · rw [besselJ_mul_eq_integral_watsonF hν hx hx1]
    simp only [ofReal_re, ofReal_im, and_true]
    exact mul_pos (by positivity [Real.pi_pos]) (integral_exp_watsonF_pos hν.le hx hx1)
  · simp [besselJ_eq_complexBesselJ, Complex.besselJ_zero]

/-- **DLMF 10.14.5**: `|J_ν(νx)| ≤ x^ν exp(ν(1−x²)^{1/2}) / (1 + (1−x²)^{1/2})^ν`, `ν ≥ 0`,
`0 < x ≤ 1` (Siegel; from Watson §8.5 (1), (5)). -/
theorem dlmf_10_14_5 (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖besselJ ν ((ν * x : ℝ) : ℂ)‖ ≤
      x ^ ν * Real.exp (ν * √(1 - x ^ 2)) / (1 + √(1 - x ^ 2)) ^ ν := by
  rw [← exp_neg_watsonF0 ν hx]
  rcases hν.lt_or_eq with hν | rfl
  · rw [besselJ_mul_eq_integral_watsonF hν hx hx1, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity [Real.pi_pos])
        (integral_exp_watsonF_pos hν.le hx hx1).le)]
    have h := integral_exp_watsonF_le hν.le hx hx1
    have hπ := Real.pi_pos
    calc 1 / π * ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF x θ))
        ≤ 1 / π * (π * Real.exp (-(ν * watsonF0 x))) := by gcongr
      _ = Real.exp (-(ν * watsonF0 x)) := by field_simp
  · simp [besselJ_eq_complexBesselJ, Complex.besselJ_zero]


end

/-! ### Watson §8.51 inequalities and §8.53 (`x = 1`) -/

/-- A function with nonnegative derivative on `(0, b)` that tends to `L` at `0⁺` is `≥ L` there. -/
theorem ge_of_deriv_nonneg_of_tendsto {f f' : ℝ → ℝ} {b L : ℝ}
    (hd : ∀ θ ∈ Ioo 0 b, HasDerivAt f (f' θ) θ) (hnn : ∀ θ ∈ Ioo 0 b, 0 ≤ f' θ)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) {θ : ℝ} (hθ : θ ∈ Ioo 0 b) : L ≤ f θ := by
  have hmono : MonotoneOn f (Ioo 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 b) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      ?_ ?_
    · rw [interior_Ioo]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro t ht; rw [(hd t ht).deriv]; exact hnn t ht
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hθ.1] with ε hε
  exact hmono ⟨hε.1, hε.2.trans hθ.2⟩ hθ hε.2.le

theorem tendsto_sin_div_self_zero : Tendsto (fun θ : ℝ => Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) :=
  Real.tendsto_sin_div_nhdsNE_zero.mono_left
    (nhdsWithin_mono _ (fun y (hy : y ∈ Ioi (0 : ℝ)) => mem_compl_singleton_iff.2 (ne_of_gt hy)))

theorem tendsto_id_zero : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds |>.trans (le_of_eq rfl)

/-- Watson §8.51 (i): `θ + sin θ cos θ − 2θ⁻¹ sin² θ ≥ 0`. -/
theorem watson_ineq_i {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 ≤ θ + Real.sin θ * Real.cos θ - 2 * Real.sin θ ^ 2 / θ := by
  refine ge_of_deriv_nonneg_of_tendsto (b := π)
    (f := fun θ => θ + Real.sin θ * Real.cos θ - 2 * Real.sin θ ^ 2 / θ)
    (f' := fun θ => 2 * (Real.cos θ - Real.sin θ / θ) ^ 2) (fun t ht => ?_) (fun t _ => by positivity)
    ?_ hθ
  · have ht0 : t ≠ 0 := ht.1.ne'
    have h := ((hasDerivAt_id' t).add ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).sub
      ((((Real.hasDerivAt_sin t).pow 2).const_mul 2).div (hasDerivAt_id' t) ht0)
    refine h.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq t
    simp only [Pi.pow_apply]
    field_simp
    linear_combination (-t ^ 2) * hcs
  · have h1 := tendsto_sin_div_self_zero
    have h2 : Tendsto (fun θ : ℝ => θ + Real.sin θ * Real.cos θ - 2 * Real.sin θ ^ 2 / θ) (𝓝[>] 0)
        (𝓝 (0 + 0 * 1 - 2 * (1 * 0))) := by
      have hs : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
      have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
        simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ((tendsto_id_zero.add (hs.mul hc)).sub ((h1.mul hs).const_mul 2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      field_simp
    simpa using h2

/-- Watson §8.51 (ii): `θ + sin θ cos θ − 2θ² cot θ ≥ 0`. -/
theorem watson_ineq_ii {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 ≤ θ + Real.sin θ * Real.cos θ - 2 * θ ^ 2 * (Real.cos θ / Real.sin θ) := by
  refine ge_of_deriv_nonneg_of_tendsto (b := π)
    (f := fun θ => θ + Real.sin θ * Real.cos θ - 2 * θ ^ 2 * (Real.cos θ / Real.sin θ))
    (f' := fun θ => 2 * (Real.cos θ - θ / Real.sin θ) ^ 2) (fun t ht => ?_) (fun t _ => by positivity)
    ?_ hθ
  · have hs := sin_pos_of_mem_Ioo_pi ht
    have h := ((hasDerivAt_id' t).add ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).sub
      ((((hasDerivAt_id' t).pow 2).const_mul 2).mul ((Real.hasDerivAt_cos t).div
        (Real.hasDerivAt_sin t) hs.ne'))
    refine h.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq t
    simp only [Pi.pow_apply, Pi.div_apply]
    field_simp
    linear_combination (2 * t ^ 2 - Real.sin t ^ 2) * hcs
  · have hq := tendsto_div_sin_zero
    have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
      simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have hs : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_id_zero.add (hs.mul hc)).sub (((tendsto_id_zero.mul hq).mul hc).const_mul 2)
    simp only [add_zero, mul_zero, sub_zero, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have := sin_pos_of_mem_Ioo_pi ht
    field_simp


/-- `F′(θ) = (1 − θ cot θ)²/√H + √H` at `x = 1` (`H = θ² − sin² θ`). -/
noncomputable def watsonDF (θ : ℝ) : ℝ :=
  (1 - θ * (Real.cos θ / Real.sin θ)) ^ 2 / √(watsonG 1 θ) + √(watsonG 1 θ)

/-- Watson §8.53: `d/dθ (F′/θ²) = (θ − sin θ cos θ)/(θ³H^{3/2}) · (θ² csc² θ + θ cot θ − 2) ·
(θ + sin θ cos θ − 2θ² cot θ)`. -/
theorem hasDerivAt_watsonDF_div {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun θ => watsonDF θ / θ ^ 2)
      ((θ - Real.sin θ * Real.cos θ) / (θ ^ 3 * √(watsonG 1 θ) ^ 3) *
        (θ ^ 2 / Real.sin θ ^ 2 + θ * (Real.cos θ / Real.sin θ) - 2) *
        (θ + Real.sin θ * Real.cos θ - 2 * θ ^ 2 * (Real.cos θ / Real.sin θ))) θ := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hGp := watsonG_pos one_pos le_rfl hθ
  have hq := sqrt_watsonG_sq one_pos le_rfl hθ
  have hqp : 0 < √(watsonG 1 θ) := Real.sqrt_pos.2 hGp
  have hsq := (hasDerivAt_watsonG 1 θ).sqrt hGp.ne'
  have hA := (hasDerivAt_const θ (1 : ℝ)).sub ((hasDerivAt_id' θ).mul
    ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs.ne'))
  have hT := ((hA.pow 2).div hsq hqp.ne').add hsq
  have h := hT.div ((hasDerivAt_id' θ).pow 2) (pow_ne_zero 2 hθ.1.ne')
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hθp := hθ.1
  generalize √(watsonG 1 θ) = q at hq hqp ⊢
  generalize Real.sin θ = s at hs hq hcs ⊢
  generalize Real.cos θ = c at hcs ⊢
  have hs0 : s ≠ 0 := hs.ne'
  have hq0 : q ≠ 0 := hqp.ne'
  have hθ0 : θ ≠ 0 := hθp.ne'
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  field_simp
  linear_combination (-2*c^3*s*s⁻¹*θ^4 + 4*c^2*s^2*s⁻¹*θ^3 - 2*c^2*s*θ^3 - c*s^4*θ^2 - 2*c*s^3*s⁻¹*θ^4 - 2*c*s^3*s⁻¹*θ^2 + 4*c*s^2*θ^2 - 2*q^2*s^3*θ + 2*s^5*θ + 2*s^4*s⁻¹*θ^3 - s^3*θ^3 - 2*s^3*θ) * hq + (c*s^4*θ^2 + 2*c*s^3*s⁻¹*θ^4 - c*s^2*θ^4 - 2*c*s*s⁻¹*θ^6 - 2*s^5*θ - 4*s^4*s⁻¹*θ^3 + 5*s^3*θ^3 + 4*s^2*s⁻¹*θ^5 - 3*s*θ^5) * hcs + (2*c*s^4*θ^2 - 2*c*θ^6 + 2*s^5*θ^3 - 2*s^3*θ^5 - 4*s^3*θ^3 + 4*s*θ^5) * hsi


theorem watsonDF_div_deriv_nonneg {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 ≤ (θ - Real.sin θ * Real.cos θ) / (θ ^ 3 * √(watsonG 1 θ) ^ 3) *
        (θ ^ 2 / Real.sin θ ^ 2 + θ * (Real.cos θ / Real.sin θ) - 2) *
        (θ + Real.sin θ * Real.cos θ - 2 * θ ^ 2 * (Real.cos θ / Real.sin θ)) := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hθp := hθ.1
  have h1 : 0 ≤ θ - Real.sin θ * Real.cos θ := by
    have := Real.sin_le (by linarith : (0 : ℝ) ≤ 2 * θ)
    rw [Real.sin_two_mul] at this; linarith
  have hK : 0 ≤ θ ^ 2 / Real.sin θ ^ 2 + θ * (Real.cos θ / Real.sin θ) - 2 := by
    have hi := watson_ineq_i hθ
    have e : θ ^ 2 / Real.sin θ ^ 2 + θ * (Real.cos θ / Real.sin θ) - 2 =
        θ * (θ + Real.sin θ * Real.cos θ - 2 * Real.sin θ ^ 2 / θ) / Real.sin θ ^ 2 := by
      field_simp
    rw [e]; positivity
  have := watson_ineq_ii hθ
  have : 0 < √(watsonG 1 θ) := Real.sqrt_pos.2 (watsonG_pos one_pos le_rfl hθ)
  positivity

theorem tendsto_sub_sin_div_cube :
    Tendsto (fun θ : ℝ => (θ - Real.sin θ) / θ ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have h0 : Tendsto (fun θ : ℝ => θ ^ 2 / 100) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id_zero.pow 2).div_const 100)
  have h := squeeze_zero_norm' (f := fun θ : ℝ => (θ - Real.sin θ) / θ ^ 3 - 1 / 6) ?_ h0
  · have := h.add_const (1 / 6)
    simp only [sub_add_cancel, zero_add] at this
    exact this
  filter_upwards [Ioc_mem_nhdsGT one_pos] with θ hθ
  have hb := Real.sin_bound (x := θ) (by rw [abs_of_pos hθ.1]; exact hθ.2)
  rw [abs_of_pos hθ.1] at hb
  have hθ3 : 0 < θ ^ 3 := by positivity [hθ.1]
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  rw [Real.norm_eq_abs, show (θ - Real.sin θ) / θ ^ 3 - 1 / 6 =
    -(Real.sin θ - (θ - θ ^ 3 / 6)) / θ ^ 3 by field_simp; ring, abs_div, abs_neg,
    abs_of_pos hθ3, div_le_iff₀ hθ3]
  calc |Real.sin θ - (θ - θ ^ 3 / 6)| ≤ θ ^ 5 / 100 := hb
    _ = θ ^ 2 / 100 * θ ^ 3 := by ring

theorem tendsto_sin_sub_mul_cos_div_cube :
    Tendsto (fun θ : ℝ => (Real.sin θ - θ * Real.cos θ) / θ ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h0 : Tendsto (fun θ : ℝ => θ ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_id_zero.pow 2
  have h := squeeze_zero_norm' (f := fun θ : ℝ => (Real.sin θ - θ * Real.cos θ) / θ ^ 3 - 1 / 3) ?_ h0
  · have := h.add_const (1 / 3)
    simp only [sub_add_cancel, zero_add] at this
    exact this
  filter_upwards [Ioc_mem_nhdsGT one_pos] with θ hθ
  have hθa : |θ| ≤ 1 := by rw [abs_of_pos hθ.1]; exact hθ.2
  have hs := Real.sin_bound hθa
  have hc := Real.cos_bound hθa
  rw [abs_of_pos hθ.1] at hs hc
  have hθ3 : 0 < θ ^ 3 := by positivity [hθ.1]
  have hθ0' : θ ≠ 0 := hθ.1.ne'
  rw [Real.norm_eq_abs, show (Real.sin θ - θ * Real.cos θ) / θ ^ 3 - 1 / 3 =
    ((Real.sin θ - (θ - θ ^ 3 / 6)) - θ * (Real.cos θ - (1 - θ ^ 2 / 2))) / θ ^ 3 by
      field_simp; ring, abs_div, abs_of_pos hθ3, div_le_iff₀ hθ3]
  have hθ1 : θ ≤ 1 := hθ.2
  have hθ0 : 0 < θ := hθ.1
  calc |(Real.sin θ - (θ - θ ^ 3 / 6)) - θ * (Real.cos θ - (1 - θ ^ 2 / 2))|
      ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + θ * |Real.cos θ - (1 - θ ^ 2 / 2)| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hθ0]
    _ ≤ θ ^ 5 / 100 + θ * (θ ^ 4 * (5 / 96)) := by gcongr
    _ ≤ θ ^ 2 * θ ^ 3 := by nlinarith [pow_pos hθ0 5]

/-- `F′(θ)/θ² → 4/(3√3)` as `θ → 0⁺` (written `(1/3)²/√(1/3) + √(1/3)`). -/
theorem tendsto_watsonDF_div :
    Tendsto (fun θ => watsonDF θ / θ ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / 3) ^ 2 / √(1 / 3) + √(1 / 3))) := by
  have hq := tendsto_div_sin_zero
  have hsθ := tendsto_sin_div_self_zero
  have hA : Tendsto (fun θ : ℝ => (Real.sin θ - θ * Real.cos θ) / θ ^ 3 * (θ / Real.sin θ)) (𝓝[>] 0)
      (𝓝 (1 / 3 * 1)) := tendsto_sin_sub_mul_cos_div_cube.mul hq
  have hH : Tendsto (fun θ : ℝ => (θ - Real.sin θ) / θ ^ 3 * (1 + Real.sin θ / θ)) (𝓝[>] 0)
      (𝓝 (1 / 6 * (1 + 1))) := tendsto_sub_sin_div_cube.mul (tendsto_const_nhds.add hsθ)
  have hB := hH.sqrt
  rw [mul_one] at hA
  rw [show (1 : ℝ) / 6 * (1 + 1) = 1 / 3 by norm_num] at hB
  have hB0 : √(1 / 3 : ℝ) ≠ 0 := by positivity
  refine (((hA.pow 2).div hB hB0).add hB).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  simp only [Pi.div_apply]
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hθp := hθ.1
  have hGp := watsonG_pos one_pos le_rfl hθ
  have hsq : √(watsonG 1 θ) = θ ^ 2 * √((θ - Real.sin θ) / θ ^ 3 * (1 + Real.sin θ / θ)) := by
    have e : watsonG 1 θ = (θ ^ 2) ^ 2 * ((θ - Real.sin θ) / θ ^ 3 * (1 + Real.sin θ / θ)) := by
      unfold watsonG; field_simp; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hB1 : 0 < √((θ - Real.sin θ) / θ ^ 3 * (1 + Real.sin θ / θ)) := by
    rw [← mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < θ ^ 2), ← hsq]
    exact Real.sqrt_pos.2 hGp
  unfold watsonDF
  rw [hsq]
  field_simp


/-- The constant `4/(3√3) = lim F′(θ)/θ²` (at `x = 1`). -/
noncomputable def watsonC : ℝ := (1 / 3) ^ 2 / √(1 / 3) + √(1 / 3)

theorem watsonC_eq : watsonC = 4 / (3 * √3) := by
  have h3 : √(1 / 3 : ℝ) = 1 / √3 := by rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_one]
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √3 := by positivity
  unfold watsonC
  rw [h3]
  field_simp
  linear_combination hs

theorem watsonC_le_watsonDF_div {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : watsonC ≤ watsonDF θ / θ ^ 2 :=
  ge_of_deriv_nonneg_of_tendsto (b := π) (fun _ ht => hasDerivAt_watsonDF_div ht)
    (fun _ ht => watsonDF_div_deriv_nonneg ht) tendsto_watsonDF_div hθ

/-- Watson §8.53 (`F(θ)/θ³ ≥ 4/(9√3)`, in the form used): `F(θ, 1) ≥ (C/3) θ³`. -/
theorem watsonF_one_ge {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : watsonC / 3 * θ ^ 3 ≤ watsonF 1 θ := by
  have h := ge_of_deriv_nonneg_of_tendsto (b := π) (L := 0)
    (f := fun θ => watsonF 1 θ - watsonC / 3 * θ ^ 3)
    (f' := fun θ => watsonDF θ - watsonC * θ ^ 2)
    (fun t ht => ((hasDerivAt_watsonF one_pos le_rfl ht).sub
      (((hasDerivAt_id' t).pow 3).const_mul (watsonC / 3))).congr_deriv (by
        simp only [watsonDF]; push_cast; ring))
    (fun t ht => by
      have := watsonC_le_watsonDF_div ht
      have ht2 : 0 < t ^ 2 := by positivity [ht.1]
      rw [le_div_iff₀ ht2] at this
      linarith)
    ?_ hθ
  · linarith
  · have h1 := tendsto_watsonF_zero (x := 1) one_pos
    have h0 : watsonF0 1 = 0 := by simp [watsonF0]
    rw [h0] at h1
    have h2 : Tendsto (fun θ : ℝ => watsonC / 3 * θ ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id_zero.pow 3).const_mul (watsonC / 3)
    simpa using h1.sub h2

theorem watsonC_pos : 0 < watsonC := by unfold watsonC; positivity

/-- `Γ(4/3)Γ(2/3) = 2π/(3√3)`. -/
theorem Gamma_four_thirds_mul_Gamma_two_thirds :
    Real.Gamma (4 / 3) * Real.Gamma (2 / 3) = 2 * π / (3 * √3) := by
  have h1 : Real.Gamma (4 / 3) = 1 / 3 * Real.Gamma (1 / 3) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h2 := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at h2
  rw [h1, mul_assoc, h2]
  have : (0 : ℝ) < √3 := by positivity
  field_simp

/-- **DLMF 10.14.2**: `0 < J_ν(ν) < 2^{1/3} / (3^{2/3} Γ(2/3) ν^{1/3})`, `ν > 0` (Watson §8.53). -/
theorem dlmf_10_14_2 {ν : ℝ} (hν : 0 < ν) :
    (besselJ ν (ν : ℂ)).im = 0 ∧ 0 < (besselJ ν (ν : ℂ)).re ∧
      (besselJ ν (ν : ℂ)).re <
        2 ^ (1 / 3 : ℝ) / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) * ν ^ (1 / 3 : ℝ)) := by
  have hpos := besselJ_mul_pos hν.le one_pos le_rfl
  rw [mul_one] at hpos
  refine ⟨hpos.2, hpos.1, ?_⟩
  have hrep := besselJ_mul_eq_integral_watsonF hν one_pos le_rfl
  rw [mul_one] at hrep
  rw [hrep, ofReal_re]
  have hπ := Real.pi_pos
  set b := ν * (watsonC / 3) with hb
  have hb0 : 0 < b := mul_pos hν (by linarith [watsonC_pos])
  set f : ℝ → ℝ := fun θ => Real.exp (-b * θ ^ (3 : ℝ)) with hf
  have hfi : IntegrableOn f (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3) (by norm_num) (by norm_num) hb0
    simpa [hf] using this
  have hI : ∫ θ in Ioi (0 : ℝ), f θ = b ^ (-1 / 3 : ℝ) * Real.Gamma (1 / 3 + 1) :=
    integral_exp_neg_mul_rpow (by norm_num) hb0
  have hfpos : ∀ θ, 0 < f θ := fun θ => Real.exp_pos _
  have hfii : IntervalIntegrable f volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).2 (hfi.mono_set Ioc_subset_Ioi_self)
  -- step 1: `F(θ,1) ≥ (C/3)θ³`
  have h1 : ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF 1 θ)) ≤ ∫ θ in (0 : ℝ)..π, f θ := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hπ.le
      (intervalIntegrable_exp_watsonF hν.le one_pos le_rfl) hfii fun θ hθ => ?_
    simp only [hf]
    refine Real.exp_le_exp.2 ?_
    rw [show θ ^ (3 : ℝ) = θ ^ 3 by norm_cast]
    have := watsonF_one_ge hθ
    rw [hb]; nlinarith
  -- step 2: the tail `(π, ∞)` is positive
  have h2 : ∫ θ in (0 : ℝ)..π, f θ < ∫ θ in Ioi (0 : ℝ), f θ := by
    rw [intervalIntegral.integral_of_le hπ.le, ← Ioc_union_Ioi_eq_Ioi hπ.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hπ.le))]
    have : 0 < ∫ θ in Ioi π, f θ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun θ => (hfpos θ).le)
        (hfi.mono_set (Ioi_subset_Ioi hπ.le))]
      have hsupp : Function.support f = univ := by
        ext θ; simp [(hfpos θ).ne']
      rw [hsupp, univ_inter, Real.volume_Ioi]; simp
    linarith
  -- step 3: the constant
  have h3 : 1 / π * (b ^ (-1 / 3 : ℝ) * Real.Gamma (1 / 3 + 1)) =
      2 ^ (1 / 3 : ℝ) / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) * ν ^ (1 / 3 : ℝ)) := by
    have hg := Gamma_four_thirds_mul_Gamma_two_thirds
    rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num]
    have hg2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hg4 : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hL : 0 < 1 / π * (b ^ (-1 / 3 : ℝ) * Real.Gamma (4 / 3)) := by positivity
    have hR : 0 < 2 ^ (1 / 3 : ℝ) / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) * ν ^ (1 / 3 : ℝ)) := by
      positivity
    rw [← pow_left_inj₀ hL.le hR.le (by norm_num : (3 : ℕ) ≠ 0)]
    have c1 : (b ^ (-1 / 3 : ℝ)) ^ 3 = b⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; norm_num; exact Real.rpow_neg_one b
    have c2 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have c3 : ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have c4 : (ν ^ (1 / 3 : ℝ)) ^ 3 = ν := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
    rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, c1, c2, c3, c4, hb, watsonC_eq]
    have hG4 : Real.Gamma (4 / 3) = 2 * π / (3 * √3) / Real.Gamma (2 / 3) :=
      eq_div_of_mul_eq hg2.ne' hg
    rw [hG4]
    have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (0 : ℝ) < √3 := by positivity
    field_simp
    linear_combination (-12 : ℝ) * hs3
  calc 1 / π * ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF 1 θ))
      < 1 / π * ∫ θ in Ioi (0 : ℝ), f θ := by gcongr; exact h1.trans_lt h2
    _ = _ := by rw [hI, h3]


/-! ### 10.14.6 -/

/-- Watson §8.5 (6): `∂F/∂x = −(θ − x² sin θ cos θ)/(x√G)`. -/
theorem hasDerivAt_watsonF_x {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun x => watsonF x θ)
      (-((θ - x ^ 2 * Real.sin θ * Real.cos θ) / (x * √(watsonG x θ)))) x := by
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hGp := watsonG_pos hx hx1 hθ
  have hq := sqrt_watsonG_sq hx hx1 hθ
  have hqp : 0 < √(watsonG x θ) := Real.sqrt_pos.2 hGp
  have hGx : HasDerivAt (fun x => watsonG x θ) (-(2 * x * Real.sin θ ^ 2)) x := by
    have := ((hasDerivAt_id' x).pow 2).mul_const (Real.sin θ ^ 2) |>.const_sub (θ ^ 2)
    exact this.congr_deriv (by push_cast; ring)
  have hsq := hGx.sqrt hGp.ne'
  have hR := ((hasDerivAt_const x θ).add hsq).div ((hasDerivAt_id' x).mul_const (Real.sin θ))
    (by positivity)
  have hl := hR.log (by
    show (θ + √(watsonG x θ)) / (x * Real.sin θ) ≠ 0
    exact (watsonR_pos hx hθ).ne')
  have h := hl.sub (hsq.const_mul (Real.cos θ / Real.sin θ))
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, Pi.add_apply]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hθp := hθ.1
  generalize √(watsonG x θ) = q at hq hqp ⊢
  generalize Real.sin θ = s at hs hq hcs ⊢
  generalize Real.cos θ = c at hcs ⊢
  have hs0 : s ≠ 0 := hs.ne'
  have hq0 : q ≠ 0 := hqp.ne'
  have hx0 : x ≠ 0 := hx.ne'
  have hθq : θ + q ≠ 0 := by positivity
  field_simp
  linear_combination (-1 : ℝ) * hq


theorem sin_mul_cos_le_self {θ : ℝ} (hθ : 0 ≤ θ) : Real.sin θ * Real.cos θ ≤ θ := by
  have := Real.sin_le (by linarith : (0 : ℝ) ≤ 2 * θ)
  rw [Real.sin_two_mul] at this; linarith

/-- `(θ + sin θ cos θ)² ≥ 2 sin² θ (1 + cos² θ)` (derivative `4cos² θ (θ − sin θ cos θ)`). -/
theorem watson_lemma7_aux {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 ≤ (θ + Real.sin θ * Real.cos θ) ^ 2 - 2 * Real.sin θ ^ 2 * (1 + Real.cos θ ^ 2) := by
  refine ge_of_deriv_nonneg_of_tendsto (b := π)
    (f := fun θ => (θ + Real.sin θ * Real.cos θ) ^ 2 - 2 * Real.sin θ ^ 2 * (1 + Real.cos θ ^ 2))
    (f' := fun θ => 4 * Real.cos θ ^ 2 * (θ - Real.sin θ * Real.cos θ)) (fun t _ => ?_)
    (fun t ht => by have := sin_mul_cos_le_self ht.1.le; positivity) ?_ hθ
  · have h := (((hasDerivAt_id' t).add ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).pow 2).sub
      ((((Real.hasDerivAt_sin t).pow 2).const_mul 2).mul
        ((hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cos t).pow 2)))
    refine h.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq t
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
    push_cast
    linear_combination (2 * Real.sin t * Real.cos t - 2 * t) * hcs
  · have hs : Tendsto Real.sin (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
      simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ((tendsto_id_zero.add (hs.mul hc)).pow 2).sub
      (((hs.pow 2).const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hc.pow 2)))
    simpa using this


theorem watson_num_nonneg {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    0 ≤ θ - x ^ 2 * Real.sin θ * Real.cos θ := by
  have hsc := sin_mul_cos_le_self hθ.1.le
  have hs := sin_pos_of_mem_Ioo_pi hθ
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  rcases le_or_gt (Real.sin θ * Real.cos θ) 0 with h | h
  · nlinarith [sq_nonneg x, hθ.1]
  · nlinarith [sq_nonneg x]

/-- `g(θ,x) = (θ − x² sin θ cos θ)/√G ≤ √(1 + x²)` (Watson §8.5, proof of (7)). -/
theorem watson_g_le {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    (θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(1 + x ^ 2) ≤ √(watsonG x θ) := by
  have hh := watson_lemma7_aux hθ
  have hn := watson_num_nonneg hx hx1 hθ
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hkey : (θ - x ^ 2 * Real.sin θ * Real.cos θ) ^ 2 ≤ (1 + x ^ 2) * watsonG x θ := by
    unfold watsonG
    have hs2 : 0 ≤ Real.sin θ ^ 2 * (1 + Real.cos θ ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hx2 hs2, sq_nonneg x]
  rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul (watsonG_pos hx hx1 hθ).le]
  exact Real.le_sqrt_of_sq_le (by linarith [hkey, mul_comm (1 + x ^ 2) (watsonG x θ)])

/-- Watson §8.5 (7): `F(θ, x) ≥ F(0, x) + ½ G/√(1 + x²)`. -/
theorem watsonF_ge_lemma7 {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    watsonF0 x + watsonG x θ / (2 * √(1 + x ^ 2)) ≤ watsonF x θ := by
  have hr : 0 < √(1 + x ^ 2) := by positivity
  have h := ge_of_deriv_nonneg_of_tendsto (b := π) (L := watsonF0 x)
    (f := fun θ => watsonF x θ - watsonG x θ / (2 * √(1 + x ^ 2)))
    (f' := fun θ => ((1 - θ * (Real.cos θ / Real.sin θ)) ^ 2 / √(watsonG x θ) + √(watsonG x θ)) -
      (2 * θ - x ^ 2 * (2 * Real.sin θ * Real.cos θ)) / (2 * √(1 + x ^ 2)))
    (fun t ht => (hasDerivAt_watsonF hx hx1 ht).sub ((hasDerivAt_watsonG x t).div_const _))
    (fun t ht => by
      have h1 := watson_g_le hx hx1 ht
      have h2 : 0 ≤ (1 - t * (Real.cos t / Real.sin t)) ^ 2 / √(watsonG x t) := by positivity
      have e : (2 * t - x ^ 2 * (2 * Real.sin t * Real.cos t)) / (2 * √(1 + x ^ 2)) =
          (t - x ^ 2 * Real.sin t * Real.cos t) / √(1 + x ^ 2) := by field_simp
      rw [e]; linarith)
    ?_ hθ
  · linarith
  · have hG : Tendsto (fun θ => watsonG x θ) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun θ => watsonG x θ := by unfold watsonG; fun_prop
      simpa [watsonG] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have := (tendsto_watsonF_zero hx).sub (hG.div_const (2 * √(1 + x ^ 2)))
    simpa using this


theorem watson_g_le' {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    0 ≤ (θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ) ∧
      (θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ) ≤ √(1 + x ^ 2) := by
  have hq : 0 < √(watsonG x θ) := Real.sqrt_pos.2 (watsonG_pos hx hx1 hθ)
  have h := watson_g_le hx hx1 hθ
  have hr : 0 < √(1 + x ^ 2) := by positivity
  refine ⟨div_nonneg (watson_num_nonneg hx hx1 hθ) hq.le, ?_⟩
  rw [div_le_iff₀ hq]
  rw [div_le_iff₀ hr] at h
  linarith

theorem measurable_watsonG (x : ℝ) : Measurable (watsonG x) := by unfold watsonG; fun_prop

theorem intervalIntegrable_exp_watsonG_g {x c : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hc : 0 ≤ c) :
    IntervalIntegrable (fun θ => Real.exp (-(c * watsonG x θ)) *
      ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  refine Measure.integrableOn_of_bounded (M := √(1 + x ^ 2)) (by simp)
    (by
      have := measurable_watsonG x
      exact (by fun_prop : Measurable fun θ => Real.exp (-(c * watsonG x θ)) *
        ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_)
  obtain ⟨h0, h1⟩ := watson_g_le' hx hx1 hθ
  have he : Real.exp (-(c * watsonG x θ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [watsonG_pos hx hx1 hθ])
  rw [Real.norm_of_nonneg (by positivity)]
  calc Real.exp (-(c * watsonG x θ)) * ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))
      ≤ 1 * √(1 + x ^ 2) := mul_le_mul he h1 h0 zero_le_one
    _ = √(1 + x ^ 2) := one_mul _

/-- `∫₀^π e^{−cG} (θ − x² sin θ cos θ)/√G dθ ≤ ½√(π/c)`: the integrand is the derivative of
`θ ↦ ∫₀^{√G(θ)} e^{−cw²} dw`. -/
theorem integral_exp_watsonG_le {x c : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hc : 0 < c) :
    ∫ θ in (0 : ℝ)..π, Real.exp (-(c * watsonG x θ)) *
        ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ)) ≤ √(π / c) / 2 := by
  have hπ := Real.pi_pos
  have hgc : Continuous fun w : ℝ => Real.exp (-c * w ^ 2) := by fun_prop
  set Q : ℝ → ℝ := fun θ => ∫ w in (0 : ℝ)..√(watsonG x θ), Real.exp (-c * w ^ 2) with hQ
  have hGc : Continuous (watsonG x) := by unfold watsonG; fun_prop
  have hQc : Continuous Q := by
    have : Continuous fun u : ℝ => ∫ w in (0 : ℝ)..u, Real.exp (-c * w ^ 2) :=
      continuous_iff_continuousAt.2 fun u =>
        (hgc.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    exact this.comp (Real.continuous_sqrt.comp hGc)
  have hderiv : ∀ θ ∈ Ioo 0 π, HasDerivAt Q (Real.exp (-(c * watsonG x θ)) *
      ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))) θ := by
    intro θ hθ
    have hGp := watsonG_pos hx hx1 hθ
    have hsq := (hasDerivAt_watsonG x θ).sqrt hGp.ne'
    have hp := (hgc.integral_hasStrictDerivAt 0 (√(watsonG x θ))).hasDerivAt
    refine (hp.comp θ hsq).congr_deriv ?_
    rw [Real.sq_sqrt hGp.le]
    have hq : 0 < √(watsonG x θ) := Real.sqrt_pos.2 hGp
    field_simp
  have hint := intervalIntegrable_exp_watsonG_g (c := c) hx hx1 hc.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ.le hQc.continuousOn hderiv hint]
  have hQ0 : Q 0 = 0 := by simp [hQ, watsonG]
  rw [hQ0, sub_zero]
  have hU : 0 ≤ √(watsonG x π) := Real.sqrt_nonneg _
  have hI := integrable_exp_neg_mul_sq hc
  calc Q π = ∫ w in Ioc 0 (√(watsonG x π)), Real.exp (-c * w ^ 2) := by
        rw [hQ]; exact intervalIntegral.integral_of_le hU
    _ ≤ ∫ w in Ioi (0 : ℝ), Real.exp (-c * w ^ 2) :=
        setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun w => (Real.exp_pos _).le)
          (Eventually.of_forall Ioc_subset_Ioi_self)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c


/-- `∂/∂x e^{−νF(θ,x)} = e^{−νF} · ν(θ − x² sin θ cos θ)/(x√G)`. -/
noncomputable def watsonD (ν x θ : ℝ) : ℝ :=
  Real.exp (-(ν * watsonF x θ)) * (ν * ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / (x * √(watsonG x θ))))

theorem hasDerivAt_exp_watsonF_x {ν x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun y => Real.exp (-(ν * watsonF y θ))) (watsonD ν x θ) x := by
  have h := ((hasDerivAt_watsonF_x hx hx1 hθ).const_mul ν).neg.exp
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  unfold watsonD; ring

theorem watsonF0_ge_neg_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : -1 ≤ watsonF0 x := by
  unfold watsonF0
  have hs : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hl : 0 ≤ Real.log ((1 + √(1 - x ^ 2)) / x) :=
    Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith [Real.sqrt_nonneg (1 - x ^ 2)])
  linarith

theorem norm_watsonD_le {ν x θ : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    ‖watsonD ν x θ‖ ≤ Real.exp ν * (ν * (√2 / x)) := by
  obtain ⟨h0, h1⟩ := watson_g_le' hx hx1 hθ
  have he : Real.exp (-(ν * watsonF x θ)) ≤ Real.exp ν := Real.exp_le_exp.2 (by
    nlinarith [watsonF0_le hx hx1 hθ, watsonF0_ge_neg_one hx hx1])
  have hr : √(1 + x ^ 2) ≤ √2 := Real.sqrt_le_sqrt (by nlinarith)
  have e : (θ - x ^ 2 * Real.sin θ * Real.cos θ) / (x * √(watsonG x θ)) =
      (θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ) / x := by rw [div_div, mul_comm x]
  unfold watsonD
  rw [e, Real.norm_of_nonneg (by positivity)]
  have : (θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ) / x ≤ √2 / x :=
    div_le_div_of_nonneg_right (h1.trans hr) hx.le
  have : 0 ≤ (θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ) / x := by positivity
  gcongr

theorem ae_ne_pi_watson : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ π := by
  rw [ae_iff]; simp

/-- Differentiation of Watson's integral in `x` (Watson §8.5, before (2)). -/
theorem hasDerivAt_integral_exp_watsonF {ν x₀ : ℝ} (hν : 0 < ν) (hx₀ : 0 < x₀) (hx₀1 : x₀ < 1) :
    HasDerivAt (fun y => ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF y θ)))
      (∫ θ in (0 : ℝ)..π, watsonD ν x₀ θ) x₀ := by
  set s := Ioo (x₀ / 2) ((1 + x₀) / 2)
  have hs : s ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : ∀ y ∈ s, 0 < y ∧ y ≤ 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmeasF : ∀ y, Measurable fun θ => Real.exp (-(ν * watsonF y θ)) := fun y =>
    (measurable_const.mul (measurable_watsonF y)).neg.exp
  have hmeasD : Measurable (watsonD ν x₀) := by
    have := measurable_watsonF x₀; have := measurable_watsonG x₀
    unfold watsonD; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => Real.exp ν * (ν * (√2 / (x₀ / 2)))) hs
    (Eventually.of_forall fun y => (hmeasF y).aestronglyMeasurable)
    (intervalIntegrable_exp_watsonF hν.le hx₀ hx₀1.le) hmeasD.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [ae_ne_pi_watson] with θ hθπ hθ y hy
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩
    obtain ⟨hy0, hy1⟩ := hsub y hy
    refine (norm_watsonD_le hν.le hy0 hy1 hθ').trans ?_
    gcongr
    exact hy.1.le
  · filter_upwards [ae_ne_pi_watson] with θ hθπ hθ y hy
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩
    obtain ⟨hy0, hy1⟩ := hsub y hy
    exact hasDerivAt_exp_watsonF_x hy0 hy1 hθ'

/-- **Watson §8.5 (2)**: `J_ν′(νx) = (1/π) ∫₀^π e^{−νF} (θ − x² sin θ cos θ)/(x√G) dθ`,
`ν > 0`, `0 < x < 1`. -/
theorem deriv_besselJ_mul_eq {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) (hx1 : x < 1) :
    deriv (besselJ ν) ((ν * x : ℝ) : ℂ) = ((1 / (π * ν) * ∫ θ in (0 : ℝ)..π, watsonD ν x θ : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have hw : ((ν * x : ℝ) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simp; positivity
  have hb := (hasDerivAt_besselJ ν hw).differentiableAt.hasDerivAt
  have hin : HasDerivAt (fun y : ℝ => ((ν * y : ℝ) : ℂ)) (ν : ℂ) x := by
    have := ((hasDerivAt_id' x).const_mul ν).ofReal_comp
    simpa using this
  have hJ := hb.comp x hin
  have hΦ := ((hasDerivAt_integral_exp_watsonF hν hx hx1).const_mul (1 / π)).ofReal_comp
  have hev : (fun y : ℝ => ((1 / π * ∫ θ in (0 : ℝ)..π, Real.exp (-(ν * watsonF y θ)) : ℝ) : ℂ)) =ᶠ[𝓝 x]
      (besselJ (ν : ℂ) ∘ fun y : ℝ => ((ν * y : ℝ) : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hx hx1] with y hy
    exact (besselJ_mul_eq_integral_watsonF hν hy.1 hy.2.le).symm
  have hu := (hΦ.congr_of_eventuallyEq hev.symm).unique hJ
  have hν0 : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  rw [eq_div_of_mul_eq hν0 hu.symm]
  push_cast
  field_simp


theorem watsonD_nonneg {ν x θ : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    0 ≤ watsonD ν x θ := by
  have hn := watson_num_nonneg hx hx1 hθ
  unfold watsonD; positivity

theorem watsonD_le {ν x θ : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) (hθ : θ ∈ Ioo 0 π) :
    watsonD ν x θ ≤ ν / x * Real.exp (-(ν * watsonF0 x)) *
      (Real.exp (-(ν / (2 * √(1 + x ^ 2)) * watsonG x θ)) *
        ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))) := by
  obtain ⟨h0, _⟩ := watson_g_le' hx hx1 hθ
  have h7 := watsonF_ge_lemma7 hx hx1 hθ
  have hr : 0 < √(1 + x ^ 2) := by positivity
  have he : Real.exp (-(ν * watsonF x θ)) ≤
      Real.exp (-(ν * watsonF0 x)) * Real.exp (-(ν / (2 * √(1 + x ^ 2)) * watsonG x θ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ν * (watsonF0 x + watsonG x θ / (2 * √(1 + x ^ 2))) ≤ ν * watsonF x θ :=
      mul_le_mul_of_nonneg_left h7 hν
    have e : ν / (2 * √(1 + x ^ 2)) * watsonG x θ = ν * (watsonG x θ / (2 * √(1 + x ^ 2))) := by ring
    linarith
  have e : watsonD ν x θ = Real.exp (-(ν * watsonF x θ)) *
      (ν / x * ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))) := by
    unfold watsonD; field_simp
  rw [e]
  calc Real.exp (-(ν * watsonF x θ)) * (ν / x * ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ)))
      ≤ (Real.exp (-(ν * watsonF0 x)) * Real.exp (-(ν / (2 * √(1 + x ^ 2)) * watsonG x θ))) *
        (ν / x * ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))) := by gcongr
    _ = _ := by ring

theorem intervalIntegrable_watsonD {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    IntervalIntegrable (watsonD ν x) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  have hm : Measurable (watsonD ν x) := by
    have := measurable_watsonF x; have := measurable_watsonG x
    unfold watsonD; fun_prop
  exact Measure.integrableOn_of_bounded (M := Real.exp ν * (ν * (√2 / x))) (by simp)
    hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => norm_watsonD_le hν hx hx1 hθ)

theorem sqrt_div_two_pi_eq {ν x : ℝ} (hν : 0 < ν) :
    √(π / (ν / (2 * √(1 + x ^ 2)))) / 2 / π = (1 + x ^ 2) ^ (1 / 4 : ℝ) / (2 * π * ν) ^ (1 / 2 : ℝ) := by
  have hπ := Real.pi_pos
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hL : 0 ≤ √(π / (ν / (2 * √(1 + x ^ 2)))) / 2 / π := by positivity
  have hR : 0 ≤ (1 + x ^ 2) ^ (1 / 4 : ℝ) / (2 * π * ν) ^ (1 / 2 : ℝ) := by positivity
  rw [← pow_left_inj₀ hL hR (two_ne_zero)]
  have a1 : ((1 + x ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = √(1 + x ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le, Real.sqrt_eq_rpow]; norm_num
  have a2 : ((2 * π * ν) ^ (1 / 2 : ℝ)) ^ 2 = 2 * π * ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr : 0 < √(1 + x ^ 2) := by positivity
  rw [div_pow, div_pow, div_pow, a1, a2, Real.sq_sqrt (by positivity)]
  field_simp

/-- 10.14.6 for `0 < x < 1`. -/
theorem norm_deriv_besselJ_le_of_lt {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) (hx1 : x < 1) :
    ‖deriv (besselJ ν) ((ν * x : ℝ) : ℂ)‖ ≤
      (1 + x ^ 2) ^ (1 / 4 : ℝ) / (x * (2 * π * ν) ^ (1 / 2 : ℝ)) * Real.exp (-(ν * watsonF0 x)) := by
  have hπ := Real.pi_pos
  set c := ν / (2 * √(1 + x ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  have hint := intervalIntegrable_watsonD hν.le hx hx1.le
  have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..π, watsonD ν x θ := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (f := fun _ => (0 : ℝ)) hπ.le
      intervalIntegrable_const hint (fun θ hθ => watsonD_nonneg hν.le hx hx1.le hθ)
    simpa using this
  have hI1 : ∫ θ in (0 : ℝ)..π, watsonD ν x θ ≤
      ν / x * Real.exp (-(ν * watsonF0 x)) * (√(π / c) / 2) := by
    have hg := integral_exp_watsonG_le hx hx1.le hc0
    have hgi := intervalIntegrable_exp_watsonG_g (c := c) hx hx1.le hc0.le
    calc ∫ θ in (0 : ℝ)..π, watsonD ν x θ
        ≤ ∫ θ in (0 : ℝ)..π, ν / x * Real.exp (-(ν * watsonF0 x)) *
            (Real.exp (-(c * watsonG x θ)) * ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ))) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hπ.le hint (hgi.const_mul _)
            (fun θ hθ => watsonD_le hν.le hx hx1.le hθ)
      _ = ν / x * Real.exp (-(ν * watsonF0 x)) * ∫ θ in (0 : ℝ)..π, Real.exp (-(c * watsonG x θ)) *
            ((θ - x ^ 2 * Real.sin θ * Real.cos θ) / √(watsonG x θ)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr
  rw [deriv_besselJ_mul_eq hν hx hx1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 1 / (π * ν) * ∫ θ in (0 : ℝ)..π, watsonD ν x θ
      ≤ 1 / (π * ν) * (ν / x * Real.exp (-(ν * watsonF0 x)) * (√(π / c) / 2)) := by gcongr
    _ = √(π / c) / 2 / π / x * Real.exp (-(ν * watsonF0 x)) := by field_simp
    _ = _ := by rw [hc, sqrt_div_two_pi_eq hν]; field_simp


/-- **DLMF 10.14.6**: `|J_ν′(νx)| ≤ (1 + x²)^{1/4}/(x(2πν)^{1/2}) · x^ν exp(ν(1−x²)^{1/2})/(1 + (1−x²)^{1/2})^ν`,
`ν > 0`, `0 < x ≤ 1` (Watson §8.5 (10)). -/
theorem dlmf_10_14_6 {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖deriv (besselJ ν) ((ν * x : ℝ) : ℂ)‖ ≤
      (1 + x ^ 2) ^ (1 / 4 : ℝ) / (x * (2 * π * ν) ^ (1 / 2 : ℝ)) *
        (x ^ ν * Real.exp (ν * √(1 - x ^ 2)) / (1 + √(1 - x ^ 2)) ^ ν) := by
  rcases hx1.lt_or_eq with hlt | rfl
  · rw [← exp_neg_watsonF0 ν hx]; exact norm_deriv_besselJ_le_of_lt hν hx hlt
  have hπ := Real.pi_pos
  set K : ℝ → ℝ := fun y => (1 + y ^ 2) ^ (1 / 4 : ℝ) / (y * (2 * π * ν) ^ (1 / 2 : ℝ)) *
    (y ^ ν * Real.exp (ν * √(1 - y ^ 2)) / (1 + √(1 - y ^ 2)) ^ ν) with hK
  have hL : Tendsto (fun y : ℝ => ‖deriv (besselJ ν) ((ν * y : ℝ) : ℂ)‖) (𝓝[<] 1)
      (𝓝 ‖deriv (besselJ ν) ((ν * 1 : ℝ) : ℂ)‖) := by
    have hw : ((ν * 1 : ℝ) : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simp; exact hν
    have ha : AnalyticAt ℂ (besselJ (ν : ℂ)) ((ν * 1 : ℝ) : ℂ) := by
      rw [show besselJ (ν : ℂ) = Complex.besselJ ν from funext (besselJ_eq_complexBesselJ ν)]
      exact Complex.analyticAt_besselJ _ hw
    have hg : ContinuousAt (fun y : ℝ => ((ν * y : ℝ) : ℂ)) 1 := by fun_prop
    have hc : ContinuousAt (fun y : ℝ => ‖deriv (besselJ ν) ((ν * y : ℝ) : ℂ)‖) 1 :=
      (ContinuousAt.comp (g := deriv (besselJ ν)) (f := fun y : ℝ => ((ν * y : ℝ) : ℂ))
        ha.deriv.continuousAt hg).norm
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto K (𝓝[<] 1) (𝓝 (K 1)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    have h1 : ContinuousAt (fun y : ℝ => (1 + y ^ 2) ^ (1 / 4 : ℝ)) 1 :=
      (by fun_prop : ContinuousAt (fun y : ℝ => 1 + y ^ 2) 1).rpow_const (Or.inl (by norm_num))
    have h2 : ContinuousAt (fun y : ℝ => y ^ ν) 1 :=
      continuousAt_id.rpow_const (Or.inl (by norm_num))
    have h3 : ContinuousAt (fun y : ℝ => (1 + √(1 - y ^ 2)) ^ ν) 1 :=
      (by fun_prop : ContinuousAt (fun y : ℝ => 1 + √(1 - y ^ 2)) 1).rpow_const
        (Or.inl (by norm_num))
    have h4 : ContinuousAt (fun y : ℝ => Real.exp (ν * √(1 - y ^ 2))) 1 := by fun_prop
    refine (h1.div (continuousAt_id.mul continuousAt_const) (by norm_num; positivity)).mul
      ((h2.mul h4).div h3 (by norm_num))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
  have := norm_deriv_besselJ_le_of_lt hν hy.1 hy.2
  rw [exp_neg_watsonF0 ν hy.1] at this
  exact this

end Azurite.DLMF
