/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11Saddle
public import Azurite.Texts.DLMF.Chapter8.Section19
public import Azurite.Texts.DLMF.Chapter10.Section13
public import Azurite.Texts.DLMF.Chapter10.Section22WSTail
public import Azurite.Texts.DLMF.Chapter11.Section9

@[expose] public section

/-!
# An integral for Lommel's `S_{μ,ν}`

`lommelI μ ν z = ½π∫₀^∞ (z+s)^μ(J_ν(z)Y_ν(z+s) − Y_ν(z)J_ν(z+s))ds`, `ℜμ < −½`, `|ph z| < π`: variation of parameters from `∞` along the horizontal
half-line from `z`.

* `cylinder_growth`: `|t^{1/2}𝒞_ν(t)|² ≤ (|w(z)|² + |w′(z)|²)e^{2|ν²−¼|/(|z|+ℜz)}` for `t = z + s`, `w = t^{1/2}𝒞_ν(t)`; an energy estimate for 10.13.1, whose
  coefficient `1` leaves `|w|² + |w′|²` constant on horizontal lines. The kernel satisfies it with `w(z) = 0`, `w′(z) = 2z^{−1/2}/π` (`lommel_kernel_bound`).
* `isInhomSolution_lommelI`: `lommelI` solves 11.9.1 for all `ν`.
* `continuousAt_lommelI`, `differentiable_lommelI_nu`, `differentiableOn_lommelI_mu`: regular in the parameters without exception.
* `exists_lommelI_le`: `lommelI μ ν z = O(z^μ)` for `|ph z| ≤ π − δ`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Horizontal half-lines -/

theorem add_nonneg_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) : z + s ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  exact hz.imp (fun h => by linarith) id

theorem norm_add_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < ‖z‖ + z.re := by
  rcases mem_slitPlane_iff.1 hz with h | h
  · linarith [norm_nonneg z]
  · have := (abs_re_lt_norm.2 h); rw [abs_lt] at this; linarith [this.1]

/-- `|z + s|² ≥ (|z| + s)²·(|z| + ℜz)/(2|z|)`. -/
theorem two_norm_mul_norm_add_ofReal_sq_ge (z : ℂ) (s : ℝ) : (‖z‖ + z.re) * (‖z‖ + s) ^ 2 ≤ 2 * ‖z‖ * ‖z + s‖ ^ 2 := by
  have h1 : ‖z + s‖ ^ 2 = ‖z‖ ^ 2 + 2 * s * z.re + s ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; ring
  rw [h1]
  nlinarith [mul_nonneg (sub_nonneg.2 (re_le_norm z)) (sq_nonneg (‖z‖ - s))]

theorem hasDerivAt_horiz {G : ℂ → ℂ} {G' z : ℂ} {s : ℝ} (h : HasDerivAt G G' (z + s)) : HasDerivAt (fun s : ℝ => G (z + s)) G' s :=
  (HasDerivAt.comp_const_add z (s : ℂ) h).comp_ofReal

/-- `t^{1/2}𝒞_ν(t)`. -/
noncomputable def cylSqrt (A B ν t : ℂ) : ℂ := t ^ (1 / 2 : ℂ) * cylinderC A B ν t

theorem cylSqrt_ode (A B ν : ℂ) {t : ℂ} (ht : t ∈ slitPlane) : HasDerivAt (cylSqrt A B ν) (deriv (cylSqrt A B ν) t) t ∧
    HasDerivAt (deriv (cylSqrt A B ν)) (-(1 - (ν ^ 2 - 1 / 4) / t ^ 2) * cylSqrt A B ν t) t := by
  have hd : DifferentiableOn ℂ (cylSqrt A B ν) slitPlane := fun x hx =>
    ((hasDerivAt_cpow_const' (1 / 2) hx).mul (hasDerivAt_cylinderC_ode A B ν hx).1).differentiableAt.differentiableWithinAt
  refine ⟨(hd.differentiableAt (isOpen_slitPlane.mem_nhds ht)).hasDerivAt, ?_⟩
  have h1 := ((hd.deriv isOpen_slitPlane).differentiableAt (isOpen_slitPlane.mem_nhds ht)).hasDerivAt
  have h2 := dlmf_10_13_1 A B ν 1 ht (by rwa [one_mul])
  have e : (fun z : ℂ => z ^ (1 / 2 : ℂ) * cylinderC A B ν (1 * z)) = cylSqrt A B ν := funext fun z => by rw [one_mul, cylSqrt]
  rw [e, one_mul, one_pow] at h2
  exact h1.congr_deriv (by rw [cylSqrt] at *; linear_combination h2)

/-- The energy estimate. -/
theorem cylinder_growth (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    ‖cylSqrt A B ν (z + s)‖ ^ 2 ≤ Real.exp (2 * ‖ν ^ 2 - 1 / 4‖ / (‖z‖ + z.re)) * (‖cylSqrt A B ν z‖ ^ 2 + ‖deriv (cylSqrt A B ν) z‖ ^ 2) := by
  set c := ν ^ 2 - 1 / 4 with hc
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (slitPlane_ne_zero hz)
  have hκ := norm_add_re_pos hz
  set a := 2 * ‖c‖ * r / (r + z.re) with ha
  set f : ℝ → ℂ := fun σ => cylSqrt A B ν (z + σ) with hf
  set g : ℝ → ℂ := fun σ => deriv (cylSqrt A B ν) (z + σ) with hg
  have hd1 : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt f (g σ) σ := fun σ hσ => hasDerivAt_horiz (cylSqrt_ode A B ν (add_nonneg_mem_slitPlane hz hσ)).1
  have hd2 : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt g (-(1 - c / (z + σ) ^ 2) * f σ) σ := fun σ hσ =>
    hasDerivAt_horiz (cylSqrt_ode A B ν (add_nonneg_mem_slitPlane hz hσ)).2
  set E : ℝ → ℝ := fun σ => ‖f σ‖ ^ 2 + ‖g σ‖ ^ 2 with hE
  set h : ℝ → ℝ := fun σ => Real.exp (a / (r + σ)) * E σ with hh
  have hEd : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt E (2 * inner ℝ (f σ) (g σ) + 2 * inner ℝ (g σ) (-(1 - c / (z + σ) ^ 2) * f σ)) σ := fun σ hσ =>
    (hd1 σ hσ).norm_sq.add (hd2 σ hσ).norm_sq
  have hEb : ∀ σ : ℝ, 0 ≤ σ → 2 * inner ℝ (f σ) (g σ) + 2 * inner ℝ (g σ) (-(1 - c / (z + σ) ^ 2) * f σ) ≤ a / (r + σ) ^ 2 * E σ := fun σ hσ => by
    have ht0 : 0 < ‖z + σ‖ := norm_pos_iff.2 (slitPlane_ne_zero (add_nonneg_mem_slitPlane hz hσ))
    have e1 : -(1 - c / (z + σ) ^ 2) * f σ = -f σ + c / (z + σ) ^ 2 * f σ := by ring
    rw [e1, inner_add_right, inner_neg_right, real_inner_comm (f σ) (g σ)]
    have h1 := real_inner_le_norm (g σ) (c / (z + σ) ^ 2 * f σ)
    rw [norm_mul, norm_div, norm_pow] at h1
    have h2 : ‖c‖ / ‖z + σ‖ ^ 2 ≤ a / (r + σ) ^ 2 := by
      have h3 := two_norm_mul_norm_add_ofReal_sq_ge z σ
      rw [ha, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = ‖c‖ * ((r + z.re) * (r + σ) ^ 2) := by ring
        _ ≤ ‖c‖ * (2 * r * ‖z + σ‖ ^ 2) := by gcongr
        _ = _ := by ring
    have h4 : 2 * (‖g σ‖ * (‖c‖ / ‖z + σ‖ ^ 2 * ‖f σ‖)) ≤ ‖c‖ / ‖z + σ‖ ^ 2 * E σ := by
      have : 0 ≤ ‖c‖ / ‖z + σ‖ ^ 2 := by positivity
      simp only [hE]
      nlinarith [mul_nonneg this (sq_nonneg (‖f σ‖ - ‖g σ‖))]
    have h5 : ‖c‖ / ‖z + σ‖ ^ 2 * E σ ≤ a / (r + σ) ^ 2 * E σ := by gcongr
    linarith
  have hhd : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt h (Real.exp (a / (r + σ)) * (-a / (r + σ) ^ 2) * E σ + Real.exp (a / (r + σ)) *
      (2 * inner ℝ (f σ) (g σ) + 2 * inner ℝ (g σ) (-(1 - c / (z + σ) ^ 2) * f σ))) σ := fun σ hσ => by
    have h1 : HasDerivAt (fun σ : ℝ => a / (r + σ)) (-a / (r + σ) ^ 2) σ := by
      refine ((hasDerivAt_const σ a).div ((hasDerivAt_id σ).const_add r) (add_pos_of_pos_of_nonneg hr0 hσ).ne').congr_deriv ?_
      simp
    exact h1.exp.mul (hEd σ hσ)
  have hanti : AntitoneOn h (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun σ hσ => (hhd σ hσ).continuousAt.continuousWithinAt)
      (fun σ hσ => (hhd σ (interior_subset hσ)).differentiableAt.differentiableWithinAt) fun σ hσ => ?_
    have hσ' := interior_subset hσ
    rw [(hhd σ hσ').deriv]
    have h1 := mul_le_mul_of_nonneg_left (hEb σ hσ') (Real.exp_pos (a / (r + σ))).le
    have e : Real.exp (a / (r + σ)) * (-a / (r + σ) ^ 2) * E σ = -(Real.exp (a / (r + σ)) * (a / (r + σ) ^ 2 * E σ)) := by ring
    linarith
  have h0 := hanti (self_mem_Ici) hs hs
  have e0 : a / r = 2 * ‖c‖ / (r + z.re) := by rw [ha]; field_simp
  simp only [hh, hE, hf, hg, ofReal_zero, add_zero] at h0
  rw [e0] at h0
  refine le_trans ?_ h0
  have h6 : 1 ≤ Real.exp (a / (r + s)) := Real.one_le_exp (by positivity)
  have h7 : 0 ≤ ‖deriv (cylSqrt A B ν) (z + s)‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖cylSqrt A B ν (z + s)‖]

theorem norm_cpow_le_rpow_exp_im {t : ℂ} (ht : t ≠ 0) (μ : ℂ) : ‖t ^ μ‖ ≤ Real.exp (π * |μ.im|) * ‖t‖ ^ μ.re := by
  rw [norm_cpow_of_ne_zero ht, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  gcongr
  calc -(arg t * μ.im) ≤ |arg t * μ.im| := neg_le_abs _
    _ = |arg t| * |μ.im| := abs_mul _ _
    _ ≤ _ := by gcongr; exact abs_arg_le_pi t

theorem norm_cpow_mul_cylinder_le (μ A B ν : ℂ) {t : ℂ} (ht : t ≠ 0) {M : ℝ} (h : ‖cylSqrt A B ν t‖ ≤ M) :
    ‖t ^ μ * cylinderC A B ν t‖ ≤ Real.exp (π * |μ.im|) * M * ‖t‖ ^ (μ.re - 1 / 2) := by
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have e : ‖t ^ (1 / 2 : ℂ)‖ = ‖t‖ ^ (1 / 2 : ℝ) := by rw [norm_cpow_of_ne_zero ht]; simp
  rw [cylSqrt, norm_mul, e] at h
  have h1 : ‖cylinderC A B ν t‖ ≤ M * ‖t‖ ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h
  rw [norm_mul]
  calc _ ≤ Real.exp (π * |μ.im|) * ‖t‖ ^ μ.re * (M * ‖t‖ ^ (-(1 / 2) : ℝ)) := by gcongr; exact norm_cpow_le_rpow_exp_im ht μ
    _ = Real.exp (π * |μ.im|) * M * (‖t‖ ^ μ.re * ‖t‖ ^ (-(1 / 2) : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add h0, ← sub_eq_add_neg]

/-- `|z + s| ≥ L(z)(1 + s)`. -/
noncomputable def lommelL (z : ℂ) : ℝ := (‖z‖ + z.re) / (2 * ‖z‖) * min ‖z‖ 1

theorem lommelL_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < lommelL z := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero hz)
  have := norm_add_re_pos hz
  exact mul_pos (by positivity) (lt_min h0 one_pos)

theorem continuousOn_lommelL : ContinuousOn lommelL slitPlane := by
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_) (by fun_prop)
  exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 (slitPlane_ne_zero hz))

theorem norm_add_ofReal_ge_mul {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) : (‖z‖ + z.re) / (2 * ‖z‖) * (‖z‖ + s) ≤ ‖z + s‖ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero hz)
  have h1 := norm_add_re_pos hz
  set κ := (‖z‖ + z.re) / (2 * ‖z‖) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith [re_le_norm z]
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  have h2 : κ * (‖z‖ + s) ^ 2 ≤ ‖z + s‖ ^ 2 := by
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (‖z + s‖ ^ 2)]; exact two_norm_mul_norm_add_ofReal_sq_ge z s
  calc (κ * (‖z‖ + s)) ^ 2 = κ * (κ * (‖z‖ + s) ^ 2) := by ring
    _ ≤ 1 * (κ * (‖z‖ + s) ^ 2) := by gcongr
    _ ≤ _ := by rw [one_mul]; exact h2

theorem lommelL_mul_le {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) : lommelL z * (1 + s) ≤ ‖z + s‖ := by
  refine le_trans ?_ (norm_add_ofReal_ge_mul hz hs)
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero hz)
  have h1 := norm_add_re_pos hz
  rw [lommelL, mul_assoc]
  gcongr
  have h2 := min_le_left ‖z‖ 1
  have h3 := min_le_right ‖z‖ 1
  nlinarith

theorem rpow_add_ofReal_le {z : ℂ} (hz : z ∈ slitPlane) {s e e₁ : ℝ} (hs : 0 ≤ s) (h1 : e ≤ e₁) (h2 : e₁ < -1) : ‖z + s‖ ^ e ≤ lommelL z ^ e * (1 + s) ^ e₁ := by
  have hL := lommelL_pos hz
  calc _ ≤ (lommelL z * (1 + s)) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) (lommelL_mul_le hz hs) (by linarith)
    _ = lommelL z ^ e * (1 + s) ^ e := Real.mul_rpow hL.le (by positivity)
    _ ≤ _ := by gcongr; linarith

theorem integrableOn_const_mul_one_add_rpow {e : ℝ} (he : e < -1) (C : ℝ) : IntegrableOn (fun s : ℝ => C * (1 + s) ^ e) (Ioi 0) := by
  have h := (integrableOn_add_rpow_Ioi_of_lt he (by norm_num : -(1 : ℝ) < 0)).const_mul C
  simp_rw [add_comm (1 : ℝ)]
  exact h

/-! ### Tail integrals on horizontal lines -/

theorem continuousOn_horizontal {G : ℂ → ℂ} (hG : ContinuousOn G slitPlane) {z : ℂ} (hz : z ∈ slitPlane) : ContinuousOn (fun s : ℝ => G (z + s)) (Ici 0) :=
  hG.comp (by fun_prop) fun _ hs => add_nonneg_mem_slitPlane hz hs

/-- `d/dz ∫₀^∞ G(z + s)ds = −G(z)`. -/
theorem hasDerivAt_horiz_tail {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G slitPlane) (hdom : ∀ z₀ ∈ slitPlane, ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ z, ‖z - z₀‖ ≤ δ → z ∈ slitPlane ∧ ∀ s ∈ Ioi (0 : ℝ), ‖G (z + s)‖ ≤ g s) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => ∫ s in Ioi (0 : ℝ), G (z + s)) (-G z) z := by
  have hm : ∀ z ∈ slitPlane, AEStronglyMeasurable (fun s : ℝ => G (z + s)) (volume.restrict (Ioi 0)) := fun z hz =>
    ((continuousOn_horizontal hG.continuousOn hz).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hD : DifferentiableOn ℂ (fun z => ∫ s in Ioi (0 : ℝ), G (z + s)) slitPlane := by
    refine differentiableOn_integral_of_holo (μ := volume.restrict (Ioi 0)) (F := fun z (s : ℝ) => G (z + s)) (F' := fun z (s : ℝ) => deriv G (z + s)) hm (fun z hz =>
      ((continuousOn_horizontal (hG.deriv isOpen_slitPlane).continuousOn hz).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) fun z₀ hz₀ => ?_
    obtain ⟨δ, hδ, g, hg, hb⟩ := hdom z₀ hz₀
    have hball : ∀ z ∈ Metric.closedBall z₀ (2 * (δ / 2)), ‖z - z₀‖ ≤ δ := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz; linarith
    refine ⟨δ / 2, by positivity, fun z hz => (hb z (hball z ?_)).1, g, hg, ?_, ?_⟩
    · exact Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs z hz => ?_)
      have h1 := (hG.differentiableAt (isOpen_slitPlane.mem_nhds (add_nonneg_mem_slitPlane (hb z (hball z hz)).1 (le_of_lt hs)))).hasDerivAt
      exact h1.comp_add_const z (s : ℂ)
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs z hz => (hb z (hball z hz)).2 s hs)
  have h1 := (hD.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  set K := fun z => ∫ s in Ioi (0 : ℝ), G (z + s) with hK
  suffices deriv K z = -G z by rwa [this] at h1
  have hc0 := continuousOn_horizontal hG.continuousOn hz
  have hint : IntegrableOn (fun s : ℝ => G (z + s)) (Ioi 0) := by
    obtain ⟨δ, hδ, g, hg, hb⟩ := hdom z hz
    exact hg.mono' (hm z hz) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => (hb z (by simpa using hδ.le)).2 s hs))
  -- the right derivative along the real axis
  have h2 : HasDerivWithinAt (fun h : ℝ => K (z + h)) (deriv K z) (Ici 0) 0 := by
    have h1' : HasDerivAt K (deriv K z) (z + ((0 : ℝ) : ℂ)) := by rw [ofReal_zero, add_zero]; exact h1
    exact (hasDerivAt_horiz h1').hasDerivWithinAt
  have h3 : HasDerivWithinAt (fun h : ℝ => K z - ∫ s in (0 : ℝ)..h, G (z + s)) (-G z) (Ici 0) 0 := by
    have h4 : HasDerivWithinAt (fun h : ℝ => ∫ s in (0 : ℝ)..h, G (z + s)) (G (z + (0 : ℝ))) (Ici 0) 0 := by
      refine intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0) (by simp) ?_ ((hc0 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      exact ⟨Ioi 0, self_mem_nhdsWithin, hm z hz⟩
    rw [ofReal_zero, add_zero] at h4
    exact h4.const_sub _
  have h5 : ∀ h ∈ Ici (0 : ℝ), K (z + h) = K z - ∫ s in (0 : ℝ)..h, G (z + s) := fun h hh => by
    have h6 := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hh))
    have h7 := integral_Ioi_comp_add_right_complex (fun s : ℝ => G (z + s)) 0 h
    rw [zero_add] at h7
    simp only [hK]
    rw [← h6, ← h7]
    have e : ∀ s : ℝ, G (z + h + s) = G (z + ((s + h : ℝ) : ℂ)) := fun s => by congr 1; push_cast; ring
    simp_rw [e]; ring
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (h2.congr (fun h hh => (h5 h hh).symm) (h5 0 self_mem_Ici).symm) h3

/-- `∫₀^∞ (z+s)^μ𝒞_ν(z+s)ds`. -/
noncomputable def cylTail (μ A B ν z : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), (z + s) ^ μ * cylinderC A B ν (z + s)

theorem differentiableOn_cpow_mul_cylinder (μ A B ν : ℂ) : DifferentiableOn ℂ (fun t => t ^ μ * cylinderC A B ν t) slitPlane := fun _ hx =>
  ((hasDerivAt_cpow_const' μ hx).mul (hasDerivAt_cylinderC_ode A B ν hx).1).differentiableAt.differentiableWithinAt

theorem cylTail_dom {μ : ℂ} (hμ : μ.re < -1 / 2) (A B ν : ℂ) : ∀ z₀ ∈ slitPlane, ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ z, ‖z - z₀‖ ≤ δ → z ∈ slitPlane ∧ ∀ s ∈ Ioi (0 : ℝ), ‖(z + s) ^ μ * cylinderC A B ν (z + s)‖ ≤ g s := fun z₀ hz₀ => by
  set M : ℂ → ℝ := fun z => √(Real.exp (2 * ‖ν ^ 2 - 1 / 4‖ / (‖z‖ + z.re)) * (‖cylSqrt A B ν z‖ ^ 2 + ‖deriv (cylSqrt A B ν) z‖ ^ 2)) with hM
  set Q : ℂ → ℝ := fun z => Real.exp (π * |μ.im|) * M z * lommelL z ^ (μ.re - 1 / 2) with hQ
  have hW1 : ContinuousOn (cylSqrt A B ν) slitPlane := fun z hz => (cylSqrt_ode A B ν hz).1.continuousAt.continuousWithinAt
  have hW2 : ContinuousOn (deriv (cylSqrt A B ν)) slitPlane := fun z hz => (cylSqrt_ode A B ν hz).2.continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q slitPlane := by
    refine (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (ContinuousOn.mul ?_ ((hW1.norm.pow 2).add (hW2.norm.pow 2))))).mul
      (continuousOn_lommelL.rpow_const fun z hz => Or.inl (lommelL_pos hz).ne')
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div (by fun_prop) fun z hz => (norm_add_re_pos hz).ne')
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ slitPlane ∧ Q z < Q z₀ + 1 :=
    (isOpen_slitPlane.eventually_mem hz₀).and
      ((hQc.continuousAt (isOpen_slitPlane.mem_nhds hz₀)).eventually_lt_const (lt_add_one _))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, fun s => (Q z₀ + 1) * (1 + s) ^ (μ.re - 1 / 2), integrableOn_const_mul_one_add_rpow (by linarith) _, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := h (y := z) (by rw [dist_eq_norm]; linarith)
  refine ⟨h1, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  have h3 : ‖cylSqrt A B ν (z + s)‖ ≤ M z := Real.le_sqrt_of_sq_le (cylinder_growth A B ν h1 hs0)
  refine (norm_cpow_mul_cylinder_le μ A B ν (slitPlane_ne_zero (add_nonneg_mem_slitPlane h1 hs0)) h3).trans ?_
  have h4 := rpow_add_ofReal_le h1 (e := μ.re - 1 / 2) (e₁ := μ.re - 1 / 2) hs0 le_rfl (by linarith)
  have h5 : 0 ≤ M z := Real.sqrt_nonneg _
  calc _ ≤ Real.exp (π * |μ.im|) * M z * (lommelL z ^ (μ.re - 1 / 2) * (1 + s) ^ (μ.re - 1 / 2)) := by gcongr
    _ = Q z * (1 + s) ^ (μ.re - 1 / 2) := by simp only [hQ]; ring
    _ ≤ (Q z₀ + 1) * (1 + s) ^ (μ.re - 1 / 2) := by gcongr

theorem hasDerivAt_cylTail {μ : ℂ} (hμ : μ.re < -1 / 2) (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (cylTail μ A B ν) (-(z ^ μ * cylinderC A B ν z)) z :=
  hasDerivAt_horiz_tail (differentiableOn_cpow_mul_cylinder μ A B ν) (cylTail_dom hμ A B ν) hz

theorem integrableOn_cylTail {μ : ℂ} (hμ : μ.re < -1 / 2) (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun s : ℝ => (z + s) ^ μ * cylinderC A B ν (z + s)) (Ioi 0) := by
  obtain ⟨δ, hδ, g, hg, hb⟩ := cylTail_dom hμ A B ν z hz
  exact hg.mono' (((continuousOn_horizontal (differentiableOn_cpow_mul_cylinder μ A B ν).continuousOn hz).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => (hb z (by simpa using hδ.le)).2 s hs))

/-! ### The integral -/

/-- `½π∫₀^∞ (z+s)^μ(J_ν(z)Y_ν(z+s) − Y_ν(z)J_ν(z+s))ds`. -/
noncomputable def lommelI (μ ν z : ℂ) : ℂ := π / 2 * cylTail μ (-besselY ν z) (besselJ ν z) ν z

theorem cylTail_linear {μ : ℂ} (hμ : μ.re < -1 / 2) (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    cylTail μ A B ν z = A * cylTail μ 1 0 ν z + B * cylTail μ 0 1 ν z := by
  rw [cylTail, cylTail, cylTail, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_cylTail hμ 1 0 ν hz).const_mul A) ((integrableOn_cylTail hμ 0 1 ν hz).const_mul B)]
  congr 1; funext s; simp only [cylinderC]; ring

/-- **DLMF 11.9.1** for `lommelI`, all `ν` and `ℜμ < −½`. -/
theorem isInhomSolution_lommelI {μ : ℂ} (hμ : μ.re < -1 / 2) (ν : ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) (lommelI μ ν) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hF : ∀ A B : ℂ, ∀ z ∈ slitPlane, HasDerivAt (fun z => -(π / 2) * cylTail μ A B ν z)
      (cylinderC A B ν z * z ^ (μ - 1) / wronskian (besselJ ν) (besselY ν) z) z := fun A B z hz => by
    have hz0 := slitPlane_ne_zero hz
    refine ((hasDerivAt_cylTail hμ A B ν hz).const_mul (-(π / 2 : ℂ))).congr_deriv ?_
    rw [(dlmf_10_5_2 ν hz).2, cpow_sub _ _ hz0, cpow_one]; field_simp
  have h := dlmf_1_13_10 (r := fun z => z ^ (μ - 1)) isOpen_slitPlane (isODESolution_besselJ ν) (isODESolution_besselY ν) (fun z hz => by
    rw [(dlmf_10_5_2 ν hz).2]; exact div_ne_zero two_ne_zero (mul_ne_zero hπ (slitPlane_ne_zero hz)))
    (F₁ := fun z => -(π / 2) * cylTail μ 1 0 ν z) (F₂ := fun z => -(π / 2) * cylTail μ 0 1 ν z)
    (fun z hz => by simpa [cylinderC] using hF 1 0 z hz) (fun z hz => by simpa [cylinderC] using hF 0 1 z hz)
  refine isInhomSolution_of_hasDerivAt isOpen_slitPlane (w' := deriv fun z => besselY ν z * (-(π / 2) * cylTail μ 1 0 ν z) - besselJ ν z * (-(π / 2) * cylTail μ 0 1 ν z)) fun z hz => ?_
  obtain ⟨d1, d2⟩ := h.hasDerivAt isOpen_slitPlane hz
  have e : ∀ y ∈ slitPlane, lommelI μ ν y = besselY ν y * (-(π / 2) * cylTail μ 1 0 ν y) - besselJ ν y * (-(π / 2) * cylTail μ 0 1 ν y) := fun y hy => by
    rw [lommelI, cylTail_linear hμ _ _ ν hy]; ring
  refine ⟨d1.congr_of_eventuallyEq ?_, by rw [e z hz]; exact d2⟩
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy using e y hy

/-- The bound of the kernel: `w(z) = 0`, `w′(z) = 2z^{−1/2}/π`. -/
theorem lommel_kernel_bound (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    ‖cylSqrt (-besselY ν z) (besselJ ν z) ν (z + s)‖ ≤ Real.exp (‖ν ^ 2 - 1 / 4‖ / (‖z‖ + z.re)) * ‖z ^ (1 / 2 : ℂ) * (2 / (π * z))‖ := by
  have h := cylinder_growth (-besselY ν z) (besselJ ν z) ν hz hs
  have h0 : cylinderC (-besselY ν z) (besselJ ν z) ν z = 0 := by rw [cylinderC]; ring
  have e0 : cylSqrt (-besselY ν z) (besselJ ν z) ν z = 0 := by rw [cylSqrt, h0, mul_zero]
  have e1 : deriv (cylSqrt (-besselY ν z) (besselJ ν z) ν) z = z ^ (1 / 2 : ℂ) * (2 / (π * z)) := by
    have hJ := ((isODESolution_besselJ ν).hasDerivAt isOpen_slitPlane hz).1
    have hY := ((isODESolution_besselY ν).hasDerivAt isOpen_slitPlane hz).1
    have hC : HasDerivAt (cylinderC (-besselY ν z) (besselJ ν z) ν) (2 / (π * z)) z := by
      refine ((hJ.const_mul (-besselY ν z)).add (hY.const_mul (besselJ ν z))).congr_deriv ?_
      rw [← (dlmf_10_5_2 ν hz).2, wronskian]; ring
    have h1 := ((hasDerivAt_cpow_const' (1 / 2) hz).mul hC).deriv
    rw [h0, mul_zero, zero_add] at h1
    exact h1
  rw [e0, e1, norm_zero, zero_pow two_ne_zero, zero_add] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans (le_of_eq ?_))
  rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

/-- `(2/π)|z^{−1/2}|·e^{…}`, the factor in the bound of the integrand of `lommelI`. -/
noncomputable def lommelQ (μ ν z : ℂ) : ℝ := Real.exp (π * |μ.im|) * (Real.exp (‖ν ^ 2 - 1 / 4‖ / (‖z‖ + z.re)) * ‖z ^ (1 / 2 : ℂ) * (2 / (π * z))‖)

theorem lommelQ_nonneg (μ ν z : ℂ) : 0 ≤ lommelQ μ ν z := by unfold lommelQ; positivity

theorem lommel_integrand_bound (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    ‖(z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)‖ ≤ lommelQ μ ν z * ‖z + s‖ ^ (μ.re - 1 / 2) :=
  norm_cpow_mul_cylinder_le μ _ _ ν (slitPlane_ne_zero (add_nonneg_mem_slitPlane hz hs)) (lommel_kernel_bound ν hz hs)

/-- Domination, locally uniform in `(μ, ν)`. -/
theorem lommelI_dom {μ₀ : ℂ} (hμ : μ₀.re < -1 / 2) (ν₀ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ μ ν : ℂ, ‖μ - μ₀‖ ≤ δ → ‖ν - ν₀‖ ≤ δ → ∀ s ∈ Ioi (0 : ℝ), ‖(z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)‖ ≤ g s := by
  set e₁ := (μ₀.re - 1 / 2 + -1) / 2 with he₁
  set Q : ℂ × ℂ → ℝ := fun p => lommelQ p.1 p.2 z * lommelL z ^ (p.1.re - 1 / 2) with hQ
  have hQc : Continuous Q := by
    unfold Q lommelQ
    refine Continuous.mul (by fun_prop) ?_
    exact Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl (lommelL_pos hz).ne'
  have hev : ∀ᶠ p in 𝓝 (μ₀, ν₀), p.1.re - 1 / 2 < e₁ ∧ Q p < Q (μ₀, ν₀) + 1 := by
    refine Filter.Eventually.and ?_ (hQc.continuousAt.eventually_lt_const (lt_add_one _))
    exact (by fun_prop : Continuous fun p : ℂ × ℂ => p.1.re - 1 / 2).continuousAt.eventually_lt_const (by simp only [he₁]; linarith)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, fun s => (Q (μ₀, ν₀) + 1) * (1 + s) ^ e₁, integrableOn_const_mul_one_add_rpow (by linarith) _, fun μ ν h1 h2 s hs => ?_⟩
  obtain ⟨h3, h4⟩ := h (y := (μ, ν)) (by rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]; constructor <;> simp only <;> linarith)
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  have h5 := lommelQ_nonneg μ ν z
  calc _ ≤ lommelQ μ ν z * (lommelL z ^ (μ.re - 1 / 2) * (1 + s) ^ e₁) :=
        (lommel_integrand_bound μ ν hz hs0).trans (by gcongr; exact rpow_add_ofReal_le hz hs0 h3.le (by linarith))
    _ = Q (μ, ν) * (1 + s) ^ e₁ := by simp only [hQ]; ring
    _ ≤ (Q (μ₀, ν₀) + 1) * (1 + s) ^ e₁ := by gcongr

theorem aestronglyMeasurable_lommelI (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AEStronglyMeasurable (fun s : ℝ => (z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)) (volume.restrict (Ioi 0)) :=
  ((continuousOn_horizontal (differentiableOn_cpow_mul_cylinder μ _ _ ν).continuousOn hz).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

theorem differentiable_kernel_nu (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    Differentiable ℂ fun ν => (z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s) := by
  have hz0 := slitPlane_ne_zero hz
  have ht0 := slitPlane_ne_zero (add_nonneg_mem_slitPlane hz hs)
  unfold cylinderC
  exact (((dlmf_10_2_3_entire_nu hz0).neg.mul (dlmf_10_2_2_entire_nu ht0)).add ((dlmf_10_2_2_entire_nu hz0).mul (dlmf_10_2_3_entire_nu ht0))).const_mul _

theorem differentiable_const_cpow {t : ℂ} (ht : t ≠ 0) : Differentiable ℂ fun μ : ℂ => t ^ μ := fun μ =>
  (differentiableAt_id (𝕜 := ℂ) (x := μ)).const_cpow (Or.inl ht)

/-- `lommelI` is entire in `ν`. -/
theorem differentiable_lommelI_nu {μ : ℂ} (hμ : μ.re < -1 / 2) {z : ℂ} (hz : z ∈ slitPlane) : Differentiable ℂ fun ν => lommelI μ ν z := by
  have h : DifferentiableOn ℂ (fun ν => ∫ s in Ioi (0 : ℝ), (z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)) univ := by
    refine differentiableOn_param_integral measurableSet_Ioi isOpen_univ (fun ν => aestronglyMeasurable_lommelI μ ν hz)
      (fun s hs => differentiable_kernel_nu μ hz (le_of_lt hs)) fun ν₀ _ => ?_
    obtain ⟨δ, hδ, g, hg, hb⟩ := lommelI_dom hμ ν₀ hz
    exact ⟨δ, hδ, g, hg, fun ν hν s hs => hb μ ν (by simpa using hδ.le) hν s hs⟩
  exact (differentiableOn_univ.1 h).const_mul _

/-- `lommelI` is holomorphic in `μ`, `ℜμ < −½`. -/
theorem differentiableOn_lommelI_mu (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableOn ℂ (fun μ => lommelI μ ν z) {μ : ℂ | μ.re < -1 / 2} := by
  have h : DifferentiableOn ℂ (fun μ => ∫ s in Ioi (0 : ℝ), (z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)) {μ : ℂ | μ.re < -1 / 2} := by
    refine differentiableOn_param_integral measurableSet_Ioi (isOpen_lt continuous_re continuous_const) (fun μ => aestronglyMeasurable_lommelI μ ν hz)
      (fun s hs => (differentiable_const_cpow (slitPlane_ne_zero (add_nonneg_mem_slitPlane hz (le_of_lt hs)))).mul_const _) fun μ₀ hμ₀ => ?_
    obtain ⟨δ, hδ, g, hg, hb⟩ := lommelI_dom hμ₀ ν hz
    exact ⟨δ, hδ, g, hg, fun μ hμ s hs => hb μ ν hμ (by simpa using hδ.le) s hs⟩
  exact h.const_mul _

/-- `lommelI` is continuous in `(μ, ν)`. -/
theorem continuousAt_lommelI {μ₀ : ℂ} (hμ : μ₀.re < -1 / 2) (ν₀ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ => lommelI p.1 p.2 z) (μ₀, ν₀) := by
  obtain ⟨δ, hδ, g, hg, hb⟩ := lommelI_dom hμ ν₀ hz
  have h : ContinuousAt (fun p : ℂ × ℂ => ∫ s in Ioi (0 : ℝ), (z + s) ^ p.1 * cylinderC (-besselY p.2 z) (besselJ p.2 z) p.2 (z + s)) (μ₀, ν₀) := by
    refine continuousAt_of_dominated (bound := g) (Eventually.of_forall fun p => aestronglyMeasurable_lommelI p.1 p.2 hz) ?_ hg ?_
    · filter_upwards [Metric.closedBall_mem_nhds (μ₀, ν₀) hδ] with p hp
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at hp
      exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => hb p.1 p.2 hp.1 hp.2 s hs)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have h1 := (differentiable_const_cpow (slitPlane_ne_zero (add_nonneg_mem_slitPlane hz (le_of_lt hs)))).continuous.comp continuous_fst (X := ℂ × ℂ)
      have h2 := (differentiable_kernel_nu 0 hz (le_of_lt hs)).continuous.comp continuous_snd (X := ℂ × ℂ)
      simp only [cpow_zero, one_mul] at h2
      exact (h1.mul h2).continuousAt
  exact h.const_mul _

/-- `lommelI μ ν z = O(z^μ)`, `|ph z| ≤ π − δ`, `|z| ≥ 1`. -/
theorem exists_lommelI_le {μ : ℂ} (hμ : μ.re < -1 / 2) (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → 1 ≤ ‖z‖ →
    ‖lommelI μ ν z‖ ≤ C * ‖z‖ ^ μ.re := by
  have hπ := Real.pi_pos
  by_cases hδπ : π < δ
  · exact ⟨0, le_rfl, fun z hz => absurd (abs_nonneg (arg z)) (by linarith)⟩
  push Not at hδπ
  set κ₀ := 1 - Real.cos δ with hκ₀
  have hκ : 0 < κ₀ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ hδ
    rw [Real.cos_zero] at this; linarith
  set e := μ.re - 1 / 2 with he
  have he1 : e < -1 := by simp only [he]; linarith
  set C := Real.exp (π * |μ.im|) * Real.exp (‖ν ^ 2 - 1 / 4‖ / κ₀) * (κ₀ / 2) ^ e * (1 / (-e - 1)) with hC
  have hC0 : 0 ≤ C := by have : 0 < -e - 1 := by linarith
                         positivity
  refine ⟨π / 2 * C, by positivity, fun z hz hz1 => ?_⟩
  have h0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 h0
  have hsl : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨fun h => by rw [h, abs_of_pos hπ] at hz; linarith, hz0⟩
  have hre : κ₀ * ‖z‖ ≤ ‖z‖ + z.re := by
    have h1 : Real.cos (π - δ) ≤ Real.cos (arg z) := by
      rw [← Real.cos_abs (arg z)]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz
    rw [Real.cos_pi_sub] at h1
    have h2 : z.re = ‖z‖ * Real.cos (arg z) := (norm_mul_cos_arg z).symm
    rw [h2]; nlinarith
  have hQ : lommelQ μ ν z ≤ Real.exp (π * |μ.im|) * (Real.exp (‖ν ^ 2 - 1 / 4‖ / κ₀) * ‖z‖ ^ (-(1 / 2) : ℝ)) := by
    have h1 : ‖z ^ (1 / 2 : ℂ) * (2 / (π * z))‖ ≤ ‖z‖ ^ (-(1 / 2) : ℝ) := by
      have e1 : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by rw [norm_cpow_of_ne_zero hz0]; simp
      have e2 : ‖z‖ ^ (-(1 / 2) : ℝ) = ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖⁻¹ := by rw [← Real.rpow_neg_one, ← Real.rpow_add h0]; congr 1; norm_num
      rw [norm_mul, e1, e2, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_two]
      gcongr
      rw [← one_div, div_le_div_iff₀ (by positivity) h0]
      nlinarith [Real.pi_gt_three]
    unfold lommelQ
    gcongr
    exact (le_mul_of_one_le_right hκ.le hz1).trans hre
  have hb : ∀ s ∈ Ioi (0 : ℝ), ‖(z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)‖ ≤ lommelQ μ ν z * (κ₀ / 2) ^ e * (s + ‖z‖) ^ e := fun s hs => by
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    refine (lommel_integrand_bound μ ν hsl hs0).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) (lommelQ_nonneg _ _ _)
    refine le_trans ?_ (norm_add_ofReal_ge_mul hsl hs0)
    have h8 : κ₀ / 2 ≤ (‖z‖ + z.re) / (2 * ‖z‖) := by rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
    rw [add_comm s]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  have hint : IntegrableOn (fun s : ℝ => (s + ‖z‖) ^ e) (Ioi 0) := integrableOn_add_rpow_Ioi_of_lt he1 (by linarith)
  have hval : ∫ s in Ioi (0 : ℝ), (s + ‖z‖) ^ e = 1 / (-e - 1) * ‖z‖ ^ (e + 1) := by
    rw [integral_Ioi_comp_add_right (fun t : ℝ => t ^ e) 0 ‖z‖, zero_add, integral_Ioi_rpow_of_lt he1 h0]
    have : e + 1 ≠ 0 := by linarith
    have : -e - 1 ≠ 0 := by linarith
    field_simp; ring
  have h2 : ‖cylTail μ (-besselY ν z) (besselJ ν z) ν z‖ ≤ lommelQ μ ν z * (κ₀ / 2) ^ e * (1 / (-e - 1) * ‖z‖ ^ (e + 1)) := by
    rw [← hval, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
  have h3 : ‖z‖ ^ (-(1 / 2) : ℝ) * ‖z‖ ^ (e + 1) = ‖z‖ ^ μ.re := by rw [← Real.rpow_add h0]; congr 1; simp only [he]; ring
  have h4 : 0 < 1 / (-e - 1) := one_div_pos.2 (by linarith)
  have h5 : ‖(π / 2 : ℂ)‖ = π / 2 := by rw [norm_div, norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_two]
  rw [lommelI, norm_mul, h5, mul_assoc]
  gcongr
  calc _ ≤ Real.exp (π * |μ.im|) * (Real.exp (‖ν ^ 2 - 1 / 4‖ / κ₀) * ‖z‖ ^ (-(1 / 2) : ℝ)) * (κ₀ / 2) ^ e * (1 / (-e - 1) * ‖z‖ ^ (e + 1)) := h2.trans (by gcongr)
    _ = C * (‖z‖ ^ (-(1 / 2) : ℝ) * ‖z‖ ^ (e + 1)) := by simp only [hC]; ring
    _ = _ := by rw [h3]

end Azurite.DLMF
