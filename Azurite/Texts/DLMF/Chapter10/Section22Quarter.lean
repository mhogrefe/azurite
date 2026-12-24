/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Cauchy

@[expose] public section

/-!
# DLMF §10.22(v): quarter-circle contours

For `g` analytic on the closed first quadrant without `0`, with `Re(i g(is)) = 0`, the real part of
`∫₀^R g` is minus that of the integral over the arc `|t| = R`, `0 ≤ ph t ≤ ½π`
(`re_integral_quarter`). On the arc: exact values of exponentials (`arc_exp`) and Jordan's bound
(`norm_quarter_arc_le`). Then `z^{1/2}J_ν(z)` and `z^{1/2}H^{(1)}_ν(z)` (`sJ`, `sH`): leading asymptotics,
bounds on the quadrant, and phases on the imaginary axis (`ν` real).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `Re^{iθ}`. -/
noncomputable def arcPt (R θ : ℝ) : ℂ := R * cexp (θ * I)

theorem arcPt_re (R θ : ℝ) : (arcPt R θ).re = R * Real.cos θ := by
  rw [arcPt, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem arcPt_im (R θ : ℝ) : (arcPt R θ).im = R * Real.sin θ := by
  rw [arcPt, im_ofReal_mul, exp_ofReal_mul_I_im]

theorem norm_arcPt {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖arcPt R θ‖ = R := by
  rw [arcPt, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR]

theorem hasDerivAt_arcPt (R θ : ℝ) : HasDerivAt (arcPt R) (I * arcPt R θ) θ := by
  have h := (((hasDerivAt_id (θ : ℂ)).mul_const I).cexp.const_mul (R : ℂ)).comp_ofReal
  refine h.congr_deriv ?_
  simp only [arcPt, id]; ring

theorem continuous_arcPt (R : ℝ) : Continuous (arcPt R) := by unfold arcPt; fun_prop

/-- The closed first quadrant without `0`. -/
def quadI : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z ≠ 0}

theorem arcPt_mem {R θ : ℝ} (hR : 0 < R) (h : θ ∈ Icc 0 (π / 2)) : arcPt R θ ∈ quadI := by
  refine ⟨?_, ?_, ?_⟩
  · rw [arcPt_re]
    exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩)
  · rw [arcPt_im]
    exact mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, Real.pi_pos]))
  · exact mul_ne_zero (ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _)

theorem quad_slit {z : ℂ} (hz : z ∈ quadI) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hz.1.eq_or_lt with h | h
  · right
    intro h2
    exact hz.2.2 (Complex.ext h.symm h2)
  · exact Or.inl h

theorem quad_mul {z : ℂ} (hz : z ∈ quadI) {c : ℝ} (hc : 0 < c) : (c : ℂ) * z ∈ quadI := by
  refine ⟨?_, ?_, mul_ne_zero (ofReal_ne_zero.2 hc.ne') hz.2.2⟩
  · rw [re_ofReal_mul]; exact mul_nonneg hc.le hz.1
  · rw [im_ofReal_mul]; exact mul_nonneg hc.le hz.2.1

theorem quad_arg {z : ℂ} (hz : z ∈ quadI) : 0 ≤ arg z ∧ arg z ≤ π / 2 :=
  ⟨arg_nonneg_iff.2 hz.2.1, (abs_le.1 (abs_arg_le_pi_div_two_iff.2 hz.1)).2⟩

theorem ofReal_mem_quad {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ quadI :=
  ⟨by rw [ofReal_re]; exact ht.le, by rw [ofReal_im], ofReal_ne_zero.2 ht.ne'⟩

theorem I_mul_mem_quad {t : ℝ} (ht : 0 < t) : I * (t : ℂ) ∈ quadI :=
  ⟨by simp, by simpa using ht.le, mul_ne_zero I_ne_zero (ofReal_ne_zero.2 ht.ne')⟩

/-- The quarter-circle contour: `Re ∫₀^R g = −Re ∫_{arc} g` for `g` analytic on the closed quarter disk
without `0`, `zg(z) → 0` at `0`, `Re(ig(is)) = 0`. -/
theorem re_integral_quarter_le {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : ∀ z ∈ quadI, ‖z‖ ≤ R → DifferentiableAt ℂ g z)
    (him : ∀ s : ℝ, 0 < s → (I * g (I * s)).re = 0)
    (h0 : Tendsto (fun z => z * g z) (𝓝[quadI] 0) (𝓝 0))
    (hi : IntervalIntegrable (fun t : ℝ => g t) volume 0 R) :
    (∫ t in (0 : ℝ)..R, g t).re =
      -(∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * g (arcPt R θ)).re := by
  have hπ := Real.pi_pos
  set h : ℂ → ℂ := fun w => g (cexp w) * cexp w with hh
  have hq : ∀ w : ℂ, w.im ∈ Icc 0 (π / 2) → cexp w ∈ quadI := fun w hw => by
    have h1 := arcPt_mem (Real.exp_pos w.re) hw
    rwa [arcPt, ofReal_exp, ← Complex.exp_add, re_add_im] at h1
  have hdh : ∀ w : ℂ, w.im ∈ Icc 0 (π / 2) → w.re ≤ Real.log R → DifferentiableAt ℂ h w :=
    fun w hw hwR => ((hd _ (hq w hw) (by
      rw [norm_exp, ← Real.exp_log hR]; exact Real.exp_le_exp.2 hwR)).comp w Complex.differentiable_exp.differentiableAt).mul
      Complex.differentiable_exp.differentiableAt
  -- the rectangle
  have hrect : ∀ X : ℝ, -X ≤ Real.log R →
      (∫ x in (-X)..Real.log R, h x) - (∫ x in (-X)..Real.log R, h (x + (π / 2 : ℝ) * I)) +
        I * (∫ y in (0 : ℝ)..π / 2, h (Real.log R + y * I)) -
          I * (∫ y in (0 : ℝ)..π / 2, h ((-X : ℝ) + y * I)) = 0 := fun X hX => by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h ⟨-X, 0⟩
      ⟨Real.log R, π / 2⟩ fun w hw => by
        have h2 := hw.2
        rw [mem_preimage, uIcc_of_le (by positivity)] at h2
        have h1 := hw.1
        rw [mem_preimage, uIcc_of_le hX] at h1
        exact (hdh w h2 h1.2).differentiableWithinAt
    simpa only [ofReal_zero, zero_mul, add_zero, smul_eq_mul] using this
  have htop : ∀ X : ℝ, -X ≤ Real.log R →
      (∫ x in (-X)..Real.log R, h (x + (π / 2 : ℝ) * I)).re = 0 := fun X hX => by
    have hc : ContinuousOn (fun x : ℝ => h (x + (π / 2 : ℝ) * I)) (uIcc (-X) (Real.log R)) := by
      intro x hx
      rw [uIcc_of_le hX] at hx
      exact (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (π / 2 : ℝ) * I) (g := h)
        (hdh _ (by simp; positivity) (by simpa using hx.2)).continuousAt
          (by fun_prop)).continuousWithinAt
    have h3 := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume))
    simp only [reCLM_apply] at h3
    rw [← h3]
    refine (intervalIntegral.integral_congr fun x _ => ?_).trans intervalIntegral.integral_zero
    have e : cexp ((x : ℂ) + (π / 2 : ℝ) * I) = I * (Real.exp x : ℝ) := by
      rw [Complex.exp_add]; push_cast; rw [cexp_pi_div_two_mul_I]; ring
    simp only [hh]
    rw [e, show g (I * (Real.exp x : ℝ)) * (I * (Real.exp x : ℝ)) =
      ((Real.exp x : ℝ) : ℂ) * (I * g (I * (Real.exp x : ℝ))) by ring, re_ofReal_mul,
      him _ (Real.exp_pos x), mul_zero]
  have hbot : ∀ X : ℝ, -X ≤ Real.log R → ∫ x in (-X)..Real.log R, h x =
      ∫ t in (Real.exp (-X))..R, g t := fun X hX => by
    have h4 := intervalIntegral.integral_deriv_smul_comp' (a := -X) (b := Real.log R)
      (f := Real.exp) (f' := Real.exp) (g := fun t : ℝ => g t) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn (by
        rintro _ ⟨x, hx, rfl⟩
        rw [uIcc_of_le hX] at hx
        exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) (g := g)
          (hd _ (ofReal_mem_quad (Real.exp_pos x)) (by
            rw [norm_real, Real.norm_of_nonneg (Real.exp_pos x).le, ← Real.exp_log hR]
            exact Real.exp_le_exp.2 hx.2)).continuousAt
            continuous_ofReal.continuousAt).continuousWithinAt)
    rw [Real.exp_log hR] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hh, Function.comp_apply, real_smul]
    rw [ofReal_exp]; ring
  have hright : I * (∫ y in (0 : ℝ)..π / 2, h (Real.log R + y * I)) =
      ∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * g (arcPt R θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e : cexp ((Real.log R : ℂ) + y * I) = arcPt R y := by
      rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hR, arcPt]
    simp only [hh]; rw [e]; ring
  have hleft : Tendsto (fun X : ℝ => ∫ y in (0 : ℝ)..π / 2, h ((-X : ℝ) + y * I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / π := by positivity
    obtain ⟨d, hd0, hd1⟩ := Metric.mem_nhdsWithin_iff.1 (h0 (Metric.ball_mem_nhds 0 hε2))
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hd0)] with X hX
    rw [dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / π)
      fun y hy => ?_) ?_
    · rw [uIoc_of_le (by positivity)] at hy
      have h6 := hq ((-X : ℝ) + y * I) (by simpa using ⟨hy.1.le, hy.2⟩)
      have h7 : ‖cexp ((-X : ℝ) + y * I)‖ = Real.exp (-X) := by rw [norm_exp]; simp
      have h8 := hd1 ⟨by rw [mem_ball_zero_iff, h7]; exact hX, h6⟩
      rw [mem_preimage, mem_ball_zero_iff, mul_comm] at h8
      exact h8.le
    · rw [sub_zero, abs_of_pos (by positivity)]
      have : ε / π * (π / 2) = ε / 2 := by field_simp
      linarith
  have hprim : Tendsto (fun X : ℝ => ∫ t in (Real.exp (-X))..R, g t) atTop
      (𝓝 (∫ t in (0 : ℝ)..R, g t)) := by
    have h5 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := R)
      (f := fun t : ℝ => g t) (μ := volume) (by
        rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 hi)
    have h6 := h5 0 left_mem_uIcc
    have h7 : Tendsto (fun X : ℝ => Real.exp (-X)) atTop (𝓝[uIcc 0 R] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero, ?_⟩
      filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hR)] with X hX
      rw [uIcc_of_le hR.le]; exact ⟨(Real.exp_pos _).le, hX.le⟩
    have h8 := (h6.tendsto.comp h7).const_sub (∫ t in (0 : ℝ)..R, g t)
    rw [intervalIntegral.integral_same, sub_zero] at h8
    refine h8.congr' ?_
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hR)] with X hX
    have h9 : IntervalIntegrable (fun t : ℝ => g t) volume 0 (Real.exp (-X)) :=
      hi.mono_set (by
        rw [uIcc_of_le (Real.exp_pos _).le, uIcc_of_le hR.le]
        exact Icc_subset_Icc_right hX.le)
    exact intervalIntegral.integral_interval_sub_left hi h9
  have l1 := (Complex.continuous_re.tendsto _).comp hprim
  have l2 := (Complex.continuous_re.tendsto _).comp
    ((hleft.const_mul I).sub_const (∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * g (arcPt R θ)))
  rw [mul_zero, zero_sub, neg_re] at l2
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [eventually_ge_atTop (-Real.log R)] with X hX
  have h9 := congrArg re (hrect X (by linarith))
  rw [hbot X (by linarith), hright] at h9
  simp only [sub_re, add_re, htop X (by linarith), zero_re, Function.comp_apply] at h9 ⊢
  linarith

theorem re_integral_quarter {g : ℂ → ℂ} (hd : ∀ z ∈ quadI, DifferentiableAt ℂ g z)
    (him : ∀ s : ℝ, 0 < s → (I * g (I * s)).re = 0) {C η : ℝ} (hη : 0 < η)
    (h0 : ∀ z ∈ quadI, ‖z‖ ≤ 1 → ‖z * g z‖ ≤ C * ‖z‖ ^ η) {R : ℝ} (hR : 0 < R)
    (hi : IntervalIntegrable (fun t : ℝ => g t) volume 0 R) :
    (∫ t in (0 : ℝ)..R, g t).re =
      -(∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * g (arcPt R θ)).re := by
  refine re_integral_quarter_le hR (fun z hz _ => hd z hz) him ?_ hi
  have h1 : Tendsto (fun z : ℂ => C * ‖z‖ ^ η) (𝓝[quadI] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun z : ℂ => C * ‖z‖ ^ η) 0 :=
      (continuous_norm.continuousAt.rpow_const (Or.inr hη.le)).const_mul C
    have h3 := h2.tendsto
    rw [norm_zero, Real.zero_rpow hη.ne', mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with z hz hz1
  exact h0 z hz (mem_closedBall_zero_iff.1 hz1)

/-- `−∫_{arc}` of `κe^{iλt}`. -/
theorem arc_exp {R lam : ℝ} (hl : lam ≠ 0) (κ : ℂ) :
    -(∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * (κ * cexp (I * (lam * arcPt R θ)))) =
      κ * cexp (I * (R * lam)) / (I * lam) - κ * cexp (-(R * lam)) / (I * lam) := by
  have hlc : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => κ * cexp (I * (lam * arcPt R θ)) / (I * lam))
      (I * arcPt R θ * (κ * cexp (I * (lam * arcPt R θ)))) θ := fun θ => by
    refine (((((hasDerivAt_arcPt R θ).const_mul (lam : ℂ)).const_mul I).cexp.const_mul κ).div_const
      (I * lam)).congr_deriv ?_
    have := I_ne_zero
    field_simp
  have hc := continuous_arcPt R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have e1 : arcPt R (π / 2) = R * I := by
    rw [arcPt]; push_cast; rw [cexp_pi_div_two_mul_I]
  have e2 : arcPt R 0 = R := by simp [arcPt]
  rw [e1, e2, show I * ((lam : ℂ) * (R * I)) = -(R * lam) by linear_combination (lam * R : ℂ) * I_sq,
    show I * ((lam : ℂ) * R) = I * (R * lam) by ring]
  ring

/-- Jordan's bound on the arc. -/
theorem norm_quarter_arc_le {R lam B : ℝ} (hR : 0 < R) (hl : 0 ≤ lam) (hB : 0 ≤ B) {G : ℝ → ℂ}
    (hG : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖G θ‖ ≤ B * Real.exp (-(lam * (R * Real.sin θ)))) :
    ‖∫ θ in (0 : ℝ)..π / 2, G θ‖ ≤ B * (π / 2) ∧
      (0 < lam → ‖∫ θ in (0 : ℝ)..π / 2, G θ‖ ≤ B * (π / (2 * (lam * R)))) := by
  have hπ := Real.pi_pos
  constructor
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2) (C := B)
      (f := G) fun θ hθ => by
        rw [uIoc_of_le (by positivity)] at hθ
        refine (hG θ ⟨hθ.1.le, hθ.2⟩).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 ?_))
        have : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2])
        have : 0 ≤ lam * (R * Real.sin θ) := by positivity
        linarith
    rwa [sub_zero, abs_of_pos (by positivity)] at this
  · intro hl0
    set k := lam * R * (2 / π) with hk
    have hk0 : 0 < k := by positivity
    have h1 : ‖∫ θ in (0 : ℝ)..π / 2, G θ‖ ≤ ∫ θ in (0 : ℝ)..π / 2, B * Real.exp (-k * θ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
        (Eventually.of_forall fun θ hθ => ?_)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      refine (hG θ ⟨hθ.1.le, hθ.2⟩).trans ?_
      have h2 := Real.mul_le_sin hθ.1.le hθ.2
      have h3 : lam * R * (2 / π * θ) ≤ lam * R * Real.sin θ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      gcongr
      rw [hk]; linarith
    refine h1.trans ?_
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun θ => B * (-(Real.exp (-k * θ) / k)))
        (B * Real.exp (-k * θ)) θ := fun θ _ => by
      have := ((((hasDerivAt_id θ).const_mul (-k)).exp.div_const k).neg).const_mul B
      refine this.congr_deriv ?_
      simp only [id, mul_one]; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, Real.exp_zero]
    have h4 := Real.exp_pos (-k * (π / 2))
    have h5 : π / (2 * (lam * R)) = 1 / k := by rw [hk]; field_simp
    rw [h5, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [sub_neg_eq_add, neg_add_le_iff_le_add, le_add_iff_nonneg_left]
    positivity

/-! ### `z^{1/2}J_ν(z)` and `z^{1/2}H^{(1)}_ν(z)` -/

noncomputable def sJ (ν z : ℂ) : ℂ := z ^ (1 / 2 : ℂ) * besselJ ν z
noncomputable def sH (ν z : ℂ) : ℂ := z ^ (1 / 2 : ℂ) * hankelH1 ν z

theorem differentiableAt_sJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ (sJ ν) z := by
  have h : DifferentiableAt ℂ (besselJ ν) z := by
    have e : besselJ ν = cylinderC 1 0 ν := funext fun z => cylinderC_besselJ ν z
    rw [e]; exact (hasDerivAt_cylinderC 1 0 ν hz).differentiableAt
  exact (differentiableAt_id.cpow_const hz).mul h

theorem differentiableAt_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (hankelH1 ν) z := by
  have e : hankelH1 ν = cylinderC 1 I ν := funext fun z => cylinderC_hankelH1 ν z
  rw [e]; exact (hasDerivAt_cylinderC 1 I ν hz).differentiableAt

theorem differentiableAt_sH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ (sH ν) z :=
  (differentiableAt_id.cpow_const hz).mul (differentiableAt_hankelH1 ν hz)

/-- `√(2/π)e^{i(z − ½νπ − ¼π)}`. -/
noncomputable def sH0 (ν z : ℂ) : ℂ := ((√(2 / π) : ℝ) : ℂ) * cexp (I * hankelOmega ν z)
noncomputable def sH0' (ν z : ℂ) : ℂ := ((√(2 / π) : ℝ) : ℂ) * cexp (-(I * hankelOmega ν z))

theorem norm_cexp_omega (ν : ℝ) (z : ℂ) : ‖cexp (I * hankelOmega ν z)‖ = Real.exp (-z.im) ∧
    ‖cexp (-(I * hankelOmega ν z))‖ = Real.exp z.im := by
  have hre : (I * hankelOmega ν z).re = -z.im := by simp [hankelOmega, mul_re]
  exact ⟨by rw [norm_exp, hre], by rw [norm_exp, neg_re, hre, neg_neg]⟩

/-- Leading asymptotics on the quadrant, with exponentially weighted errors. -/
theorem exists_sH_asymp (ν : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ z ∈ quadI, r ≤ ‖z‖ →
    ‖sH ν z - sH0 ν z‖ ≤ C / ‖z‖ * Real.exp (-z.im) ∧
    ‖z ^ (1 / 2 : ℂ) * hankelH2 ν z - sH0' ν z‖ ≤ C / ‖z‖ * Real.exp z.im := by
  have hπ := Real.pi_pos
  obtain ⟨C1, R1, -, h1⟩ := exists_bound_of_isBigODLMF
    (hankelH1_expansion_principal ν (δ := π / 2) (by positivity) le_rfl 1)
  obtain ⟨C2, R2, -, h2⟩ := exists_bound_of_isBigODLMF
    (hankelH2_expansion_principal ν (δ := π / 2) (by positivity) le_rfl 1)
  have hs : 0 ≤ √(2 / π) := Real.sqrt_nonneg _
  refine ⟨√(2 / π) * (|C1| + |C2|), max 1 (max R1 R2), by positivity, le_max_left _ _,
    fun z hz hr => ?_⟩
  obtain ⟨a1, a2⟩ := quad_arg hz
  have hS : z ∈ {z : ℂ | -π + π / 2 ≤ arg z ∧ arg z ≤ π - π / 2} := ⟨by linarith, by linarith⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hr
  have hz0 : 0 < ‖z‖ := by linarith
  have e1 := h1 z hS ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  have e2 := h2 z hS ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
    Nat.cast_one, norm_zpow, zpow_neg_one] at e1 e2
  rw [show hankelA (ν : ℂ) 0 = 1 by simp [hankelA], one_mul] at e1 e2
  have hsq : ((√(2 / π) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = 1 := by
    rw [mul_comm]; exact sqrt_pi_half_mul_sqrt_two_div_pi
  have hE : cexp (I * hankelOmega ν z) * cexp (-(I * hankelOmega ν z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  obtain ⟨n1, n2⟩ := norm_cexp_omega ν z
  constructor
  · have e : sH ν z - sH0 ν z = ((√(2 / π) : ℝ) : ℂ) * cexp (I * hankelOmega ν z) *
        (hankNorm1 ν z - 1) := by
      rw [sH, sH0, hankNorm1]
      linear_combination (-(z ^ (1 / 2 : ℂ) * hankelH1 ν z)) * hsq -
        (z ^ (1 / 2 : ℂ) * hankelH1 ν z * ((√(2 / π) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ)) * hE
    rw [e, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs, n1]
    calc _ ≤ √(2 / π) * Real.exp (-z.im) * ((|C1| + |C2|) * ‖z‖⁻¹) := by
          gcongr
          refine e1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          linarith [le_abs_self C1, abs_nonneg C2]
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have e : z ^ (1 / 2 : ℂ) * hankelH2 ν z - sH0' ν z = ((√(2 / π) : ℝ) : ℂ) *
        cexp (-(I * hankelOmega ν z)) * (hankNorm2 ν z - 1) := by
      rw [sH0', hankNorm2]
      linear_combination (-(z ^ (1 / 2 : ℂ) * hankelH2 ν z)) * hsq -
        (z ^ (1 / 2 : ℂ) * hankelH2 ν z * ((√(2 / π) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ)) * hE
    rw [e, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs, n2]
    calc _ ≤ √(2 / π) * Real.exp z.im * ((|C1| + |C2|) * ‖z‖⁻¹) := by
          gcongr
          refine e2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          linarith [le_abs_self C2, abs_nonneg C1]
      _ = _ := by rw [div_eq_mul_inv]; ring

end Azurite.DLMF
