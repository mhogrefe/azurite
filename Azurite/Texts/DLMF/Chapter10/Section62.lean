/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section31
public import Azurite.Texts.DLMF.Chapter10.Section32
public import Azurite.Texts.DLMF.Chapter10.Section37
public import Azurite.Texts.DLMF.Chapter10.Section61

@[expose] public section

/-!
# DLMF §10.62: Graphs of the Kelvin functions

The section consists of four figures (order `0`, `0 ≤ x ≤ 8`). Formalized is what they display; for `ker`, `kei` for
every real order where possible.

* **Figure 10.62.1** (`ber`, `bei` and derivatives): the values at `0`; the zeros of `ber` and `bei` are distinct and interlace;
  there are infinitely many of each; until `ber` has its first zero, `bei > 0` is increasing and `ber` is decreasing.
* **Figure 10.62.2** (`ker`, `kei` and derivatives): `ker x → ∞`, `kei x → −π/4`, `ker′x → −∞`, `kei′x → 0` as `x → 0⁺`; interlacing and infinitely many
  zeros; decay.
* **Figure 10.62.3** (`e^{−x/√2}M(x)`): `M = √(ber² + bei²)` increases strictly from `M(0) = 1`, and `M(x) ≤ e^{x/√2}`, so
  that the three curves stay in `[−1, 1]`.
* **Figure 10.62.4** (`e^{x/√2}N(x)`): `N_ν = √(ker_ν² + kei_ν²)`, and even `e^{x/√2}N_ν(x)`, is strictly decreasing, for every
  real `ν`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `M_ν(x) = √(ber_ν² + bei_ν²)` (10.68.1). -/
noncomputable def kelvinM (ν x : ℝ) : ℝ := √(kelvinBer ν x ^ 2 + kelvinBei ν x ^ 2)

/-- `N_ν(x) = √(ker_ν² + kei_ν²)` (10.68.2). -/
noncomputable def kelvinN (ν x : ℝ) : ℝ := √(kelvinKer ν x ^ 2 + kelvinKei ν x ^ 2)

theorem kelvinM_eq_norm (ν x : ℝ) : kelvinM ν x = ‖kelvinJ ν x‖ := by
  rw [kelvinM, kelvinBer, kelvinBei, Complex.norm_eq_sqrt_sq_add_sq]

theorem kelvinN_eq_norm (ν x : ℝ) : kelvinN ν x = ‖kelvinK ν x‖ := by
  rw [kelvinN, kelvinKer, kelvinKei, Complex.norm_eq_sqrt_sq_add_sq]

/-- `M` and `N` are envelopes. -/
theorem kelvin_envelope (ν x : ℝ) :
    |kelvinBer ν x| ≤ kelvinM ν x ∧ |kelvinBei ν x| ≤ kelvinM ν x ∧
    |kelvinKer ν x| ≤ kelvinN ν x ∧ |kelvinKei ν x| ≤ kelvinN ν x := by
  rw [kelvinM_eq_norm, kelvinN_eq_norm]
  exact ⟨abs_re_le_norm _, abs_im_le_norm _, abs_re_le_norm _, abs_im_le_norm _⟩

/-! ### Interlacing of zeros -/

/-- If `fg′ − gf′ ≠ 0` on `(0, ∞)`, then `f` and `g` have no common zero, and `g` has a zero between two zeros of `f`. -/
theorem zero_between_of_wronskian {f g f' g' : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (g' x) x) (hW : ∀ x, 0 < x → f x * g' x - g x * f' x ≠ 0) :
    (∀ x, 0 < x → ¬(f x = 0 ∧ g x = 0)) ∧
    ∀ a b, 0 < a → a < b → f a = 0 → f b = 0 → ∃ c ∈ Ioo a b, g c = 0 := by
  have h1 : ∀ x, 0 < x → ¬(f x = 0 ∧ g x = 0) := fun x hx h => hW x hx (by rw [h.1, h.2]; ring)
  refine ⟨h1, fun a b ha hab fa fb => ?_⟩
  by_contra hne
  push Not at hne
  have hg0 : ∀ x ∈ Icc a b, g x ≠ 0 := fun x hx h0 => by
    rcases eq_or_lt_of_le hx.1 with rfl | h2
    · exact h1 _ ha ⟨fa, h0⟩
    rcases eq_or_lt_of_le hx.2 with rfl | h3
    · exact h1 _ (ha.trans hab) ⟨fb, h0⟩
    exact hne x ⟨h2, h3⟩ h0
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun y => f y / g y) ((f' x * g x - f x * g' x) / g x ^ 2) x :=
    fun x hx => (hf x (ha.trans_le hx.1)).div (hg x (ha.trans_le hx.1)) (hg0 x hx)
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (by rw [fa, fb, zero_div, zero_div]) fun x hx => hd x (Ioo_subset_Icc_self hx)
  have hc' := Ioo_subset_Icc_self hc
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact hW c (ha.trans hc.1) (by linarith)
  · exact pow_ne_zero 2 (hg0 c hc') h0

/-- The real and imaginary parts along a jet. -/
theorem KelvinJet.parts {ν : ℝ} {w w1 : ℝ → ℂ} (h : KelvinJet ν w w1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (w t).re) (w1 x).re x ∧ HasDerivAt (fun t => (w t).im) (w1 x).im x :=
  ⟨reCLM.hasFDerivAt.comp_hasDerivAt x (h x hx).1, imCLM.hasFDerivAt.comp_hasDerivAt x (h x hx).1⟩

/-- `x(uv′ − vu′)` for `w = u + iv` has the derivative `x|w|²`. -/
theorem KelvinJet.hasDerivAt_wronskian {ν : ℝ} {w w1 : ℝ → ℂ} (h : KelvinJet ν w w1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * ((w t).re * (w1 t).im - (w t).im * (w1 t).re)) (x * ‖w x‖ ^ 2) x := by
  obtain ⟨a, b⟩ := h.parts hx
  have c : HasDerivAt (fun t => (w1 t).re) _ x := reCLM.hasFDerivAt.comp_hasDerivAt x (h x hx).2
  have d : HasDerivAt (fun t => (w1 t).im) _ x := imCLM.hasFDerivAt.comp_hasDerivAt x (h x hx).2
  refine ((hasDerivAt_id x).mul ((a.mul d).sub (b.mul c))).congr_deriv ?_
  have e : -(w1 x) / x + (I + ν ^ 2 / x ^ 2) * w x =
      ((-1 / x : ℝ) : ℂ) * w1 x + I * w x + ((ν ^ 2 / x ^ 2 : ℝ) : ℂ) * w x := by push_cast; ring
  rw [reCLM_apply, imCLM_apply, e, ← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_mul_re, I_mul_im, id_eq, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-! ### `ber` and `bei` (Figures 10.62.1, 10.62.3) -/

/-- The derivative of `ber + i bei`. -/
noncomputable def kelvinJ0D (x : ℝ) : ℂ := besselI 1 (x * cexp (π / 4 * I)) * cexp (π / 4 * I)

theorem differentiable_besselI_zero : Differentiable ℂ (besselI 0) := by simpa using besselI_entire_int 0

theorem kelvinJ_zero_eq (x : ℝ) : kelvinJ 0 x = besselI 0 (x * cexp (π / 4 * I)) := by
  rcases le_or_gt 0 x with hx | hx
  · have h := (dlmf_10_61_1 0 hx).2.2.1
    rw [kelvinBer_add_bei] at h
    simpa using h
  · have h := (dlmf_10_61_1 0 (neg_nonneg.2 hx.le)).2.2.1
    rw [kelvinBer_add_bei] at h
    have a : kelvinJ 0 (-x) = kelvinJ 0 x := by
      have h1 := besselJ_int_neg 0 (x * cexp (3 * π / 4 * I))
      simpa [kelvinJ] using h1
    have b : besselI 0 (-(x * cexp (π / 4 * I))) = besselI 0 (x * cexp (π / 4 * I)) := by
      rw [(dlmf_10_32_1 _).1, (dlmf_10_32_1 _).2.1]; simp only [neg_mul]
    rw [a] at h
    rw [h, ofReal_neg, neg_mul, ofReal_zero, b]; simp

theorem hasDerivAt_kelvinJ_zero {x : ℝ} (hx : 0 < x) : HasDerivAt (kelvinJ 0) (kelvinJ0D x) x := by
  have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * cexp (π / 4 * I)) (cexp (π / 4 * I)) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.mul_const (cexp (π / 4 * I))
  have h := (differentiable_besselI_zero (x * cexp (π / 4 * I))).hasDerivAt.comp x hl
  rw [(dlmf_10_29_3 (ray_mem_slitPlane hx)).1] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall kelvinJ_zero_eq)

theorem kelvinJet_zero : KelvinJet 0 (kelvinJ 0) kelvinJ0D := by
  obtain ⟨w1, h⟩ := kelvinJet_kelvinJ 0
  have e : ∀ t, 0 < t → w1 t = kelvinJ0D t := fun t ht => (h t ht).1.unique (hasDerivAt_kelvinJ_zero ht)
  intro t ht
  rw [← e t ht]
  refine ⟨(h t ht).1, (h t ht).2.congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds ht] with s hs using (e s hs).symm

theorem continuous_kelvinJ_zero : Continuous (kelvinJ 0) := by
  rw [show kelvinJ 0 = fun x : ℝ => besselI 0 (x * cexp (π / 4 * I)) from funext kelvinJ_zero_eq]
  exact differentiable_besselI_zero.continuous.comp (by fun_prop)

theorem continuous_kelvinJ0D : Continuous kelvinJ0D := by
  have h : Differentiable ℂ (besselI 1) := by simpa using besselI_entire_int 1
  exact (h.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) * cexp (π / 4 * I))).mul continuous_const

/-- **Figure 10.62.1**: `ber 0 = 1`, `bei 0 = 0`, `ber′ 0 = bei′ 0 = 0`. -/
theorem dlmf_figure_10_62_1_zero :
    kelvinBer 0 0 = 1 ∧ kelvinBei 0 0 = 0 ∧ HasDerivAt (kelvinBer 0) 0 0 ∧ HasDerivAt (kelvinBei 0) 0 0 := by
  have h0 : kelvinJ 0 0 = 1 := by simp [kelvinJ, besselJ_eq_mul_besselE, besselE_zero]
  have he : ∀ x, kelvinJ 0 (-x) = kelvinJ 0 x := fun x => by
    have h1 := besselJ_int_neg 0 (x * cexp (3 * π / 4 * I))
    simpa [kelvinJ] using h1
  have hd : HasDerivAt (kelvinJ 0) 0 0 := by
    have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * cexp (π / 4 * I)) (cexp (π / 4 * I)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (cexp (π / 4 * I))
    have h := ((differentiable_besselI_zero _).hasDerivAt.comp 0 hl).congr_of_eventuallyEq
      (Eventually.of_forall kelvinJ_zero_eq)
    have h2 := deriv_comp_neg (kelvinJ 0) 0
    rw [show (fun x => kelvinJ 0 (-x)) = kelvinJ 0 from funext he, neg_zero, h.deriv] at h2
    have h3 := self_eq_neg.1 h2
    rwa [h3] at h
  exact ⟨by rw [kelvinBer, h0, one_re], by rw [kelvinBei, h0, one_im],
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd, imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd⟩

/-- `d/dx (x ℜ(w̄w′)) = x|w′|²`, order `0`. -/
theorem hasDerivAt_kelvinF {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * ((kelvinJ 0 t).re * (kelvinJ0D t).re + (kelvinJ 0 t).im * (kelvinJ0D t).im))
      (x * ‖kelvinJ0D x‖ ^ 2) x := by
  have h := kelvinJet_zero
  obtain ⟨a, b⟩ := h.parts hx
  have c : HasDerivAt (fun t => (kelvinJ0D t).re) _ x := reCLM.hasFDerivAt.comp_hasDerivAt x (h x hx).2
  have d : HasDerivAt (fun t => (kelvinJ0D t).im) _ x := imCLM.hasFDerivAt.comp_hasDerivAt x (h x hx).2
  refine ((hasDerivAt_id x).mul ((a.mul c).add (b.mul d))).congr_deriv ?_
  have e : -(kelvinJ0D x) / x + (I + ((0 : ℝ) : ℂ) ^ 2 / x ^ 2) * kelvinJ 0 x =
      ((-1 / x : ℝ) : ℂ) * kelvinJ0D x + I * kelvinJ 0 x := by push_cast; ring
  rw [reCLM_apply, imCLM_apply, e, ← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_mul_re, I_mul_im, id_eq, Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

/-- A continuous function with `f(0) = 0` and `f′ > 0` on `(0, ∞)` is positive there. -/
theorem pos_of_deriv_pos_Ioi {f f' : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hp : ∀ x, 0 < x → 0 < f' x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have h := strictMonoOn_of_deriv_pos (convex_Ici 0) hc fun y hy => by
    rw [interior_Ici] at hy; rw [(hd y hy).deriv]; exact hp y hy
  have := h self_mem_Ici (mem_Ici.2 hx.le) hx
  rwa [h0] at this

/-- `x ℜ(w̄w′) ≥ 0` and `M ≥ 1` for `x ≥ 0`. -/
theorem kelvinF_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * ((kelvinJ 0 x).re * (kelvinJ0D x).re + (kelvinJ 0 x).im * (kelvinJ0D x).im) := by
  have hc := continuous_kelvinJ_zero
  have hc' := continuous_kelvinJ0D
  have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (f := fun t => t * ((kelvinJ 0 t).re * (kelvinJ0D t).re + (kelvinJ 0 t).im * (kelvinJ0D t).im))
    (by fun_prop) (fun y hy => by
      rw [interior_Ici] at hy; exact (hasDerivAt_kelvinF hy).differentiableAt.differentiableWithinAt)
    fun y hy => by
      rw [interior_Ici] at hy; rw [(hasDerivAt_kelvinF hy).deriv]; exact mul_nonneg (le_of_lt hy) (sq_nonneg _)
  simpa using h self_mem_Ici (mem_Ici.2 hx) hx

theorem hasDerivAt_kelvinM_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => ‖kelvinJ 0 t‖ ^ 2)
      (2 * ((kelvinJ 0 x).re * (kelvinJ0D x).re + (kelvinJ 0 x).im * (kelvinJ0D x).im)) x := by
  obtain ⟨a, b⟩ := kelvinJet_zero.parts hx
  refine (((a.mul a).add (b.mul b)).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← normSq_eq_norm_sq, normSq_apply]; rfl

theorem one_le_norm_kelvinJ {x : ℝ} (hx : 0 ≤ x) : 1 ≤ ‖kelvinJ 0 x‖ ^ 2 := by
  have hc := continuous_kelvinJ_zero
  have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (f := fun t => ‖kelvinJ 0 t‖ ^ 2)
    (by fun_prop) (fun y hy => by
      rw [interior_Ici] at hy; exact (hasDerivAt_kelvinM_sq hy).differentiableAt.differentiableWithinAt)
    fun y hy => by
      rw [interior_Ici] at hy; rw [(hasDerivAt_kelvinM_sq hy).deriv]
      have hy' : (0 : ℝ) < y := hy
      have := nonneg_of_mul_nonneg_right (kelvinF_nonneg hy'.le) hy'
      linarith
  have h0 : ‖kelvinJ 0 0‖ ^ 2 = 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply, ← kelvinBer, ← kelvinBei, dlmf_figure_10_62_1_zero.1,
      dlmf_figure_10_62_1_zero.2.1]; norm_num
  have := h self_mem_Ici (mem_Ici.2 hx) hx
  simpa only [h0] using this

/-- `ber x bei′x − bei x ber′x > 0` for `x > 0`: the phase of `ber + i bei` increases. -/
theorem kelvinJ_wronskian_pos {x : ℝ} (hx : 0 < x) :
    0 < (kelvinJ 0 x).re * (kelvinJ0D x).im - (kelvinJ 0 x).im * (kelvinJ0D x).re := by
  have hc := continuous_kelvinJ_zero
  have hc' := continuous_kelvinJ0D
  have h := pos_of_deriv_pos_Ioi
    (f := fun t => t * ((kelvinJ 0 t).re * (kelvinJ0D t).im - (kelvinJ 0 t).im * (kelvinJ0D t).re))
    (by fun_prop) (by simp) (fun y hy => kelvinJet_zero.hasDerivAt_wronskian hy)
    (fun y hy => mul_pos hy (zero_lt_one.trans_le (one_le_norm_kelvinJ hy.le))) hx
  exact pos_of_mul_pos_right h hx.le

/-- **Figure 10.62.3**: `M(x)` increases strictly from `M(0) = 1`. -/
theorem kelvinM_strictMonoOn : kelvinM 0 0 = 1 ∧ StrictMonoOn (kelvinM 0) (Ici 0) := by
  have hc := continuous_kelvinJ_zero
  have hc' := continuous_kelvinJ0D
  refine ⟨by rw [kelvinM, dlmf_figure_10_62_1_zero.1, dlmf_figure_10_62_1_zero.2.1]; norm_num, ?_⟩
  have h : StrictMonoOn (fun t => ‖kelvinJ 0 t‖ ^ 2) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy' : (0 : ℝ) < y := hy
    rw [(hasDerivAt_kelvinM_sq hy').deriv]
    have h1 := pos_of_deriv_pos_Ioi
      (f := fun t => t * ((kelvinJ 0 t).re * (kelvinJ0D t).re + (kelvinJ 0 t).im * (kelvinJ0D t).im))
      (by fun_prop) (by simp) (fun z hz => hasDerivAt_kelvinF hz) (fun z hz => by
        have h2 := kelvinJ_wronskian_pos hz
        have h3 : kelvinJ0D z ≠ 0 := fun h0 => by rw [h0, zero_re, zero_im, mul_zero, mul_zero, sub_zero] at h2; exact lt_irrefl _ h2
        have := norm_pos_iff.2 h3
        positivity) hy'
    have := pos_of_mul_pos_right h1 hy'.le
    linarith
  intro x hx y hy hxy
  rw [kelvinM_eq_norm, kelvinM_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h hx hy hxy)

/-- **Figure 10.62.1**: `ber` and `bei` have no common zero, and their zeros interlace. -/
theorem kelvin_ber_bei_interlace :
    (∀ x, 0 < x → ¬(kelvinBer 0 x = 0 ∧ kelvinBei 0 x = 0)) ∧
    (∀ a b, 0 < a → a < b → kelvinBer 0 a = 0 → kelvinBer 0 b = 0 → ∃ c ∈ Ioo a b, kelvinBei 0 c = 0) ∧
    ∀ a b, 0 < a → a < b → kelvinBei 0 a = 0 → kelvinBei 0 b = 0 → ∃ c ∈ Ioo a b, kelvinBer 0 c = 0 := by
  have h1 := zero_between_of_wronskian (fun x hx => (kelvinJet_zero.parts hx).1)
    (fun x hx => (kelvinJet_zero.parts hx).2) fun x hx => (kelvinJ_wronskian_pos hx).ne'
  have h2 := zero_between_of_wronskian (fun x hx => (kelvinJet_zero.parts hx).2)
    (fun x hx => (kelvinJet_zero.parts hx).1) fun x hx => by
      have := kelvinJ_wronskian_pos hx
      exact ne_of_lt (by linarith)
  exact ⟨h1.1, h1.2, h2.2⟩

/-- **Figure 10.62.1**, the first arcs: as long as `ber > 0`, `bei` is positive and increasing and `ber` is decreasing. -/
theorem kelvin_first_arc {x : ℝ} (hx : 0 < x) (h : ∀ t, 0 < t → t < x → 0 < kelvinBer 0 t) :
    0 < kelvinBei 0 x ∧ 0 < deriv (kelvinBei 0) x ∧ deriv (kelvinBer 0) x < 0 := by
  have hc := continuous_kelvinJ_zero
  have hc' := continuous_kelvinJ0D
  have step {f f' : ℝ → ℝ} {y : ℝ} (hy : 0 < y) (hf : Continuous f) (h0 : f 0 = 0)
      (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hp : ∀ t, 0 < t → t < y → 0 < f' t) : 0 < f y := by
    have h := strictMonoOn_of_deriv_pos (convex_Icc 0 y) hf.continuousOn fun t ht => by
      rw [interior_Icc] at ht; rw [(hd t ht.1).deriv]; exact hp t ht.1 ht.2
    have := h (left_mem_Icc.2 hy.le) (right_mem_Icc.2 hy.le) hy
    rwa [h0] at this
  -- `(x w′)′ = i x w`
  have d1 (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => s * (kelvinJ0D s).im) (t * (kelvinJ 0 t).re) t := by
    have d : HasDerivAt (fun t => (kelvinJ0D t).im) _ t := imCLM.hasFDerivAt.comp_hasDerivAt t (kelvinJet_zero t ht).2
    refine ((hasDerivAt_id t).mul d).congr_deriv ?_
    have e : -(kelvinJ0D t) / t + (I + ((0 : ℝ) : ℂ) ^ 2 / t ^ 2) * kelvinJ 0 t =
      ((-1 / t : ℝ) : ℂ) * kelvinJ0D t + I * kelvinJ 0 t := by push_cast; ring
    rw [imCLM_apply, e, add_im, im_ofReal_mul, I_mul_im, id_eq]
    field_simp; ring
  have d2 (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => -(s * (kelvinJ0D s).re)) (t * (kelvinJ 0 t).im) t := by
    have d : HasDerivAt (fun t => (kelvinJ0D t).re) _ t := reCLM.hasFDerivAt.comp_hasDerivAt t (kelvinJet_zero t ht).2
    refine ((hasDerivAt_id t).mul d).neg.congr_deriv ?_
    have e : -(kelvinJ0D t) / t + (I + ((0 : ℝ) : ℂ) ^ 2 / t ^ 2) * kelvinJ 0 t =
      ((-1 / t : ℝ) : ℂ) * kelvinJ0D t + I * kelvinJ 0 t := by push_cast; ring
    rw [reCLM_apply, e, add_re, re_ofReal_mul, I_mul_re, id_eq]
    field_simp; ring
  have h1 (y : ℝ) (hy : 0 < y) (hyx : y ≤ x) : 0 < (kelvinJ0D y).im :=
    pos_of_mul_pos_right (step (f := fun s => s * (kelvinJ0D s).im) hy (by fun_prop) (by simp) d1 fun t ht hty =>
      mul_pos ht (h t ht (hty.trans_le hyx))) hy.le
  have h2 (y : ℝ) (hy : 0 < y) (hyx : y ≤ x) : 0 < (kelvinJ 0 y).im :=
    step (f := fun t => (kelvinJ 0 t).im) hy (by fun_prop) dlmf_figure_10_62_1_zero.2.1
      (fun t ht => (kelvinJet_zero.parts ht).2) fun t ht hty => h1 t ht (hty.le.trans hyx)
  have h3 : 0 < x * -(kelvinJ0D x).re := by
    have := step hx (by fun_prop) (by simp) d2 fun t ht htx => mul_pos ht (h2 t ht htx.le)
    linarith
  have p := kelvinJet_zero.parts hx
  refine ⟨h2 x hx le_rfl, ?_, ?_⟩
  · have e : deriv (kelvinBei 0) x = (kelvinJ0D x).im := p.2.deriv
    rw [e]; exact h1 x hx le_rfl
  · have e : deriv (kelvinBer 0) x = (kelvinJ0D x).re := p.1.deriv
    rw [e]; have := pos_of_mul_pos_right h3 hx.le; linarith

/-- `ℜ(xe^{πi/4}) = x/√2`, `ℑ(xe^{πi/4}) = x/√2`, `|xe^{πi/4}| = |x|`. -/
theorem kelvin_ray_parts (x : ℝ) :
    ((x : ℂ) * cexp (π / 4 * I)).re = x / √2 ∧ ((x : ℂ) * cexp (π / 4 * I)).im = x / √2 ∧
    ‖(x : ℂ) * cexp (π / 4 * I)‖ = |x| := by
  have e : (√2 / 2 : ℝ) = 1 / √2 := by
    rw [div_eq_div_iff (by norm_num) (by positivity), Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, re_ofReal_mul, im_ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_pi_div_four, Real.sin_pi_div_four, e, norm_mul,
    norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
  exact ⟨by ring, by ring, rfl⟩

/-- `|I₀(z)| ≤ e^{|ℜz|}`. -/
theorem norm_besselI_zero_le (z : ℂ) : ‖besselI 0 z‖ ≤ Real.exp |z.re| := by
  have hp := Real.pi_pos
  rw [(dlmf_10_32_1 z).1, norm_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π)
    (f := fun θ : ℝ => cexp (z * Real.cos θ)) (C := Real.exp |z.re|) fun θ _ => by
      rw [Complex.norm_exp, re_mul_ofReal]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  rw [sub_zero, abs_of_pos hp] at h
  have e : ‖(1 / π : ℂ)‖ = 1 / π := by
    rw [show (1 / π : ℂ) = ((1 / π : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e]
  calc 1 / π * _ ≤ 1 / π * (Real.exp |z.re| * π) := by gcongr
    _ = _ := by field_simp

/-- **Figure 10.62.3**: `e^{−x/√2}M(x) ≤ 1`, and so the three curves are in `[−1, 1]`, `x ≥ 0`. -/
theorem kelvinM_scaled_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(x / √2)) * kelvinM 0 x ≤ 1 ∧ |Real.exp (-(x / √2)) * kelvinBer 0 x| ≤ 1 ∧
    |Real.exp (-(x / √2)) * kelvinBei 0 x| ≤ 1 := by
  have h : Real.exp (-(x / √2)) * kelvinM 0 x ≤ 1 := by
    rw [kelvinM_eq_norm, kelvinJ_zero_eq, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    refine (norm_besselI_zero_le _).trans ?_
    rw [(kelvin_ray_parts x).1, abs_of_nonneg (by positivity)]
  have he := Real.exp_pos (-(x / √2))
  have hE := kelvin_envelope 0 x
  refine ⟨h, ?_, ?_⟩ <;> rw [abs_mul, abs_of_pos he]
  · exact (mul_le_mul_of_nonneg_left hE.1 he.le).trans h
  · exact (mul_le_mul_of_nonneg_left hE.2.1 he.le).trans h

/-! ### `ker` and `kei` (Figures 10.62.2, 10.62.4) -/

theorem kelvinN_eq (ν x : ℝ) : kelvinN ν x = ‖besselK ν (x * cexp (π / 4 * I))‖ := by
  rw [kelvinN_eq_norm, kelvinK, norm_mul,
    show -((ν : ℂ) * π * I / 2) = ((-(ν * π / 2) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]

/-- `N_ν(x)² = ½∫₀^∞ e^{−xs/2}K_ν(x/s)ds/s`, with the integrand integrable. -/
theorem kelvinN_sq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => Real.exp (-(x * s / 2)) * besselKr ν (x / s) / s) (Ioi 0) ∧
    kelvinN ν x ^ 2 = 1 / 2 * ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s / 2)) * besselKr ν (x / s) / s := by
  obtain ⟨p1, p2, p3⟩ := kelvin_ray_parts x
  have hz : 0 < ((x : ℂ) * cexp (π / 4 * I)).re := by rw [p1]; positivity
  have h2 : (((x : ℂ) * cexp (π / 4 * I)) ^ 2).re = 0 := by rw [sq, mul_re, p1, p2]; ring
  have e : ∀ s ∈ Ioi (0 : ℝ), x * besselKq ν (x * cexp (π / 4 * I)) (x * s) =
      Real.exp (-(x * s / 2)) * besselKr ν (x / s) / s := fun s hs => by
    have hs' : (0 : ℝ) < s := hs
    rw [besselKq, h2, p3, sq_abs, show x ^ 2 / (x * s) = x / s by field_simp, zero_div, sub_zero]
    field_simp
  have hi := integrableOn_besselKq ν hz
  have hi2 : IntegrableOn (fun s => besselKq ν (x * cexp (π / 4 * I)) (x * s)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (besselKq ν (x * cexp (π / 4 * I))) 0 hx).2 (by rwa [mul_zero])
    exact this
  refine ⟨IntegrableOn.congr_fun (hi2.const_mul x) e measurableSet_Ioi, ?_⟩
  rw [kelvinN_eq, norm_sq_besselK ν hz, ← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  have := integral_comp_mul_left_Ioi (besselKq ν (x * cexp (π / 4 * I))) 0 hx
  rw [this, mul_zero, smul_eq_mul]
  field_simp

/-- **Figure 10.62.4**: `e^{x/√2}N_ν(x)` is strictly decreasing, for every real `ν`. -/
theorem kelvinN_scaled_strictAntiOn (ν : ℝ) :
    StrictAntiOn (fun x => Real.exp (x / √2) * kelvinN ν x) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) ?_
  have key (t : ℝ) (ht : 0 < t) : (Real.exp (t / √2) * kelvinN ν t) ^ 2 =
      1 / 2 * ∫ s in Ioi (0 : ℝ), Real.exp (√2 * t) * (Real.exp (-(t * s / 2)) * besselKr ν (t / s) / s) := by
    rw [mul_pow, (kelvinN_sq ν ht).2, integral_const_mul, ← Real.exp_natCast_mul]
    have e : ((2 : ℕ) : ℝ) * (t / √2) = √2 * t := by field_simp; push_cast; linarith
    rw [e]; ring
  rw [key x hx', key y hy']
  refine mul_lt_mul_of_pos_left (setIntegral_Ioi_lt ((kelvinN_sq ν hy').1.const_mul _)
    ((kelvinN_sq ν hx').1.const_mul _) fun s hs => ?_) (by norm_num)
  have form (t : ℝ) : Real.exp (√2 * t) * (Real.exp (-(t * s / 2)) * besselKr ν (t / s) / s) =
      Real.exp (-(t * ((s - √2) ^ 2 / (2 * s)))) * (Real.exp (t / s) * besselKr ν (t / s)) / s := by
    have e : √2 * t + -(t * s / 2) = -(t * ((s - √2) ^ 2 / (2 * s))) + t / s := by
      field_simp; linear_combination t * hs2
    calc _ = Real.exp (√2 * t + -(t * s / 2)) * besselKr ν (t / s) / s := by rw [Real.exp_add]; ring
      _ = _ := by rw [e, Real.exp_add]; ring
  rw [form, form]
  have h3 := exp_mul_besselKr_strictAntiOn ν (mem_Ioi.2 (div_pos hx' hs)) (mem_Ioi.2 (div_pos hy' hs))
    (div_lt_div_of_pos_right hxy hs)
  have h4 : Real.exp (-(y * ((s - √2) ^ 2 / (2 * s)))) ≤ Real.exp (-(x * ((s - √2) ^ 2 / (2 * s)))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hxy.le (by positivity)))
  have h5 : 0 < Real.exp (y / s) * besselKr ν (y / s) := mul_pos (Real.exp_pos _) (besselKr_pos ν (div_pos hy' hs))
  refine div_lt_div_of_pos_right ?_ hs
  exact (mul_le_mul_of_nonneg_right h4 h5.le).trans_lt (mul_lt_mul_of_pos_left h3 (Real.exp_pos _))

/-- **Figures 10.62.2, 10.62.4**: `N_ν(x)` is positive and strictly decreasing. -/
theorem kelvinN_strictAntiOn (ν : ℝ) : StrictAntiOn (kelvinN ν) (Ioi 0) ∧ ∀ x, 0 < x → 0 < kelvinN ν x := by
  have h := kelvinN_scaled_strictAntiOn ν
  have hp : ∀ x, 0 < x → 0 < kelvinN ν x := fun x hx => by
    have h1 := h (mem_Ioi.2 hx) (mem_Ioi.2 (by linarith : 0 < x + 1)) (by linarith)
    have h2 : 0 ≤ Real.exp ((x + 1) / √2) * kelvinN ν (x + 1) := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    exact pos_of_mul_pos_right (h2.trans_lt h1) (Real.exp_pos _).le
  refine ⟨fun x hx y hy hxy => ?_, hp⟩
  have h1 : Real.exp (y / √2) * kelvinN ν y < Real.exp (x / √2) * kelvinN ν x := h hx hy hxy
  have h2 : Real.exp (x / √2) ≤ Real.exp (y / √2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hxy.le (Real.sqrt_nonneg _))
  by_contra hc
  exact absurd h1 (not_lt.2 (mul_le_mul h2 (not_lt.1 hc) (hp x hx).le (Real.exp_pos _).le))

/-- `|K_ν(xe^{πi/4})| ≤ Ce^{−x/√2}` for `x ≥ 1`. -/
theorem exists_kelvinN_le (ν : ℝ) : ∃ C, 0 < C ∧ ∀ x, 1 ≤ x → kelvinN ν x ≤ C * Real.exp (-(x / √2)) := by
  refine ⟨Real.exp (1 / √2) * kelvinN ν 1, mul_pos (Real.exp_pos _) ((kelvinN_strictAntiOn ν).2 1 one_pos),
    fun x hx => ?_⟩
  have h : Real.exp (x / √2) * kelvinN ν x ≤ Real.exp (1 / √2) * kelvinN ν 1 :=
    (kelvinN_scaled_strictAntiOn ν).antitoneOn (mem_Ioi.2 one_pos) (mem_Ioi.2 (one_pos.trans_le hx)) hx
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

/-- The derivative of `ker_ν + i kei_ν`. -/
noncomputable def kelvinKD (ν x : ℝ) : ℂ :=
  cexp (-(ν * π * I / 2)) * (deriv (besselK ν) (x * cexp (π / 4 * I)) * cexp (π / 4 * I))

theorem kelvinJet_K (ν : ℝ) : KelvinJet ν (kelvinK ν) (kelvinKD ν) :=
  kelvinJet_of_modBessel (isModBesselSol_besselK ν) (cexp (-(ν * π * I / 2)))

theorem norm_kelvinKD_le (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) : ‖kelvinKD ν x‖ ≤ kelvinN (ν + 1) x + |ν| * kelvinN ν x := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have h1 : ‖cexp (-(ν * π * I / 2))‖ = 1 := by
    rw [show -((ν : ℂ) * π * I / 2) = ((-(ν * π / 2) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have h2 : ‖cexp (π / 4 * I)‖ = 1 := by
    rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, norm_exp_ofReal_mul_I]
  rw [kelvinKD, norm_mul, norm_mul, h1, h2, one_mul, mul_one, besselK_deriv_add _ (ray_mem_slitPlane hx0),
    kelvinN_eq, kelvinN_eq, ofReal_add, ofReal_one]
  refine (norm_add_le _ _).trans (add_le_add (norm_neg _).le ?_)
  rw [norm_mul, norm_div, (kelvin_ray_parts x).2.2, abs_of_pos hx0, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hx) (norm_nonneg _)

/-- `ker_ν kei_ν′ − kei_ν ker_ν′ < 0` for `x > 0`: the phase of `ker_ν + i kei_ν` decreases. -/
theorem kelvinK_wronskian_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (kelvinK ν x).re * (kelvinKD ν x).im - (kelvinK ν x).im * (kelvinKD ν x).re < 0 := by
  set G : ℝ → ℝ := fun t => t * ((kelvinK ν t).re * (kelvinKD ν t).im - (kelvinK ν t).im * (kelvinKD ν t).re) with hG
  have hd : ∀ t, 0 < t → HasDerivAt G (t * ‖kelvinK ν t‖ ^ 2) t := fun t ht => (kelvinJet_K ν).hasDerivAt_wronskian ht
  have hmono : StrictMonoOn G (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [interior_Ioi] at ht
      have ht' : (0 : ℝ) < t := ht
      have := (kelvinN_strictAntiOn ν).2 t ht'
      rw [kelvinN_eq_norm] at this
      rw [(hd t ht').deriv]; positivity
  obtain ⟨C, hC, h1⟩ := exists_kelvinN_le ν
  obtain ⟨D, hD, h2⟩ := exists_kelvinN_le (ν + 1)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => 2 * C * (D + |ν| * C) * √2 * ((t / √2) ^ 1 * Real.exp (-(t / √2)))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_div_const (show (0 : ℝ) < √2 by positivity))
      simpa using this.const_mul (2 * C * (D + |ν| * C) * √2)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := one_pos.trans_le ht
    have e1 : Real.exp (-(t / √2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have a1 := h1 t ht
    have a2 := h2 t ht
    have a3 : ‖kelvinKD ν t‖ ≤ D + |ν| * C := by
      refine (norm_kelvinKD_le ν ht).trans (add_le_add (a2.trans (mul_le_of_le_one_right hD.le e1))
        (mul_le_mul_of_nonneg_left (a1.trans (mul_le_of_le_one_right hC.le e1)) (abs_nonneg _)))
    rw [kelvinN_eq_norm] at a1
    have b : |(kelvinK ν t).re * (kelvinKD ν t).im - (kelvinK ν t).im * (kelvinKD ν t).re| ≤
        2 * (‖kelvinK ν t‖ * ‖kelvinKD ν t‖) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add (mul_le_mul (abs_re_le_norm _) (abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (abs_im_le_norm _) (abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _))
    rw [Real.norm_eq_abs, hG, abs_mul, abs_of_pos ht0]
    calc _ ≤ t * (2 * ((C * Real.exp (-(t / √2))) * (D + |ν| * C))) := by gcongr; exact b.trans (by gcongr)
      _ = _ := by field_simp
  have h3 : G (x + 1) ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (x + 1)] with t ht
    exact hmono.monotoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) ht)
  have h4 : G x < 0 := (hmono (mem_Ioi.2 hx) (mem_Ioi.2 (by linarith)) (by linarith)).trans_le h3
  exact neg_of_mul_neg_right h4 hx.le

/-- **Figure 10.62.2**: `ker_ν` and `kei_ν` have no common zero, and their zeros interlace, for every real `ν`. -/
theorem kelvin_ker_kei_interlace (ν : ℝ) :
    (∀ x, 0 < x → ¬(kelvinKer ν x = 0 ∧ kelvinKei ν x = 0)) ∧
    (∀ a b, 0 < a → a < b → kelvinKer ν a = 0 → kelvinKer ν b = 0 → ∃ c ∈ Ioo a b, kelvinKei ν c = 0) ∧
    ∀ a b, 0 < a → a < b → kelvinKei ν a = 0 → kelvinKei ν b = 0 → ∃ c ∈ Ioo a b, kelvinKer ν c = 0 := by
  have h1 := zero_between_of_wronskian (fun x hx => ((kelvinJet_K ν).parts hx).1)
    (fun x hx => ((kelvinJet_K ν).parts hx).2) fun x hx => (kelvinK_wronskian_neg ν hx).ne
  have h2 := zero_between_of_wronskian (fun x hx => ((kelvinJet_K ν).parts hx).2)
    (fun x hx => ((kelvinJet_K ν).parts hx).1) fun x hx => by
      have := kelvinK_wronskian_neg ν hx
      exact ne_of_gt (by linarith)
  exact ⟨h1.1, h1.2, h2.2⟩

/-! ### Large `x`: decay and infinitely many zeros -/

theorem kelvin_ray_log {x : ℝ} (hx : 0 < x) :
    log (x * cexp (π / 4 * I)) = Real.log x + π / 4 * I ∧
    cexp (log (x * cexp (π / 4 * I)) / 2) = √x * cexp (π / 8 * I) ∧
    (x : ℂ) * cexp (π / 4 * I) = ((x / √2 : ℝ) : ℂ) + (x / √2 : ℝ) * I := by
  have h := (kelvin_ray hx (θ := π / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).2
  push_cast at h
  refine ⟨h, ?_, ?_⟩
  · rw [h, show ((Real.log x : ℂ) + π / 4 * I) / 2 = ((Real.log x * (1 / 2) : ℝ) : ℂ) + π / 8 * I by push_cast; ring,
      Complex.exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos hx, Real.sqrt_eq_rpow]
  · obtain ⟨a, b, -⟩ := kelvin_ray_parts x
    conv_lhs => rw [← re_add_im ((x : ℂ) * cexp (π / 4 * I)), a, b]

/-- `√(2πx)e^{−x/√2}·e^{−i(x/√2−π/8)}(ber x + i bei x) → 1` as `x → ∞`. -/
theorem tendsto_kelvinJ_scaled : Tendsto (fun x : ℝ => ((√(2 * π) * √x * Real.exp (-(x / √2)) : ℝ) : ℂ) *
    cexp (-(((1 / √2 * x + -(π / 8) : ℝ) : ℂ) * I)) * kelvinJ 0 x) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_30_4_L 0 (δ := π / 4) (by positivity) (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun x : ℝ => C * x⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Real.exp R)] with x hx hxR
  obtain ⟨e1, e2, e3⟩ := kelvin_ray_log hx
  have hz := slitPlane_ne_zero (ray_mem_slitPlane hx)
  have him : (log (x * cexp (π / 4 * I))).im = π / 4 := by
    rw [e1, show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl]; simp
  have hre : (log (x * cexp (π / 4 * I))).re = Real.log x := by
    rw [e1, show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl]; simp
  have h1 := h (log (x * cexp (π / 4 * I))) (by rw [him, abs_of_pos (by positivity)]; linarith)
    (by rw [hre, ← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos R) hxR)
  rw [besselIL_log _ hz, Complex.exp_log hz, e2, hre, Real.exp_neg, Real.exp_log hx] at h1
  refine le_of_eq_of_le ?_ h1
  rw [kelvinJ_zero_eq]
  congr 2
  have e4 : cexp (π / 8 * I) * cexp (-(x * cexp (π / 4 * I))) =
      ((Real.exp (-(x / √2)) : ℝ) : ℂ) * cexp (-(((1 / √2 * x + -(π / 8) : ℝ) : ℂ) * I)) := by
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, e3]; congr 1; push_cast; ring
  push_cast at e4 ⊢
  linear_combination (((√(2 * π) : ℝ) : ℂ) * (√x : ℝ) * besselI 0 (x * cexp (π / 4 * I))) * -e4

/-- `√(2x/π)e^{x/√2}·e^{i(x/√2+νπ/2+π/8)}(ker_ν x + i kei_ν x) → 1` as `x → ∞`. -/
theorem tendsto_kelvinK_scaled (ν : ℝ) : Tendsto (fun x : ℝ => ((√(2 / π) * √x * Real.exp (x / √2) : ℝ) : ℂ) *
    cexp (((1 / √2 * x + (ν * π / 2 + π / 8) : ℝ) : ℂ) * I) * kelvinK ν x) atTop (𝓝 1) := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ) * cexp (π / 4 * I)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_abs_atTop_atTop.congr fun x => (kelvin_ray_parts x).2.2.symm
  refine ((dlmf_10_25_3_principal ν).comp hc).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  obtain ⟨e1, e2, e3⟩ := kelvin_ray_log hx
  have hz := slitPlane_ne_zero (ray_mem_slitPlane hx)
  have e4 : cexp (π / 8 * I) * cexp (x * cexp (π / 4 * I)) = ((Real.exp (x / √2) : ℝ) : ℂ) *
      cexp (((1 / √2 * x + (ν * π / 2 + π / 8) : ℝ) : ℂ) * I) * cexp (-(ν * π * I / 2)) := by
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, e3]; congr 1; push_cast; ring
  rw [Function.comp_apply, cpow_def_of_ne_zero hz,
    show log (x * cexp (π / 4 * I)) * (1 / 2) = log (x * cexp (π / 4 * I)) / 2 by ring, e2, kelvinK]
  push_cast at e4 ⊢
  linear_combination (((√(2 / π) : ℝ) : ℂ) * (√x : ℝ) * besselK ν (x * cexp (π / 4 * I))) * e4

theorem cexp_add_pi_div_two_mul_I (z : ℂ) : cexp (z + π / 2 * I) = cexp z * I := by
  rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I]

/-- If `A(x)e^{−i(ax+δ)}w(x) → 1` with `A > 0`, `a > 0`, then `ℜw` has arbitrarily large zeros. -/
theorem frequently_re_eq_zero {w : ℝ → ℂ} {A : ℝ → ℝ} {a δ : ℝ} (ha : 0 < a) (hA : ∀ x, 0 < x → 0 < A x)
    (hw : ContinuousOn w (Ioi 0))
    (h : Tendsto (fun x : ℝ => (A x : ℂ) * cexp (-(((a * x + δ : ℝ) : ℂ) * I)) * w x) atTop (𝓝 1)) (R : ℝ) :
    ∃ x > R, (w x).re = 0 := by
  have h1 : ∀ᶠ x : ℝ in atTop, 0 < ((A x : ℂ) * cexp (-(((a * x + δ : ℝ) : ℂ) * I)) * w x).re :=
    ((continuous_re.tendsto 1).comp h).eventually (lt_mem_nhds (by norm_num))
  obtain ⟨X, hX⟩ := eventually_atTop.1 h1
  obtain ⟨n, hn⟩ := exists_nat_gt ((a * (|X| + |R| + 1) + |δ|) / (2 * π))
  have hp := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at hn
  have hδ := neg_abs_le δ
  have hδ' := le_abs_self δ
  have hXR : |X| + |R| + 1 < (n * (2 * π) - δ) / a := by rw [lt_div_iff₀ ha]; linarith
  set x₀ := (n * (2 * π) - δ) / a with hx₀
  set x₁ := (n * (2 * π) + π - δ) / a with hx₁
  have h01 : x₀ < x₁ := div_lt_div_of_pos_right (by linarith) ha
  have hX' := le_abs_self X
  have hR' := le_abs_self R
  have hX0 := abs_nonneg X
  have hR0 := abs_nonneg R
  have p0 : 0 < (w x₀).re := by
    have h2 := hX x₀ (by linarith)
    have e : cexp (-(((a * x₀ + δ : ℝ) : ℂ) * I)) = 1 := by
      rw [show a * x₀ + δ = n * (2 * π) by rw [hx₀]; field_simp; ring, Complex.exp_neg, inv_eq_one]
      have := Complex.exp_nat_mul_two_pi_mul_I n
      rw [← this]; congr 1; push_cast; ring
    rw [e, mul_one, re_ofReal_mul] at h2
    exact pos_of_mul_pos_right h2 (hA x₀ (by linarith)).le
  have p1 : (w x₁).re < 0 := by
    have h2 := hX x₁ (by linarith)
    have e : cexp (-(((a * x₁ + δ : ℝ) : ℂ) * I)) = -1 := by
      rw [show a * x₁ + δ = n * (2 * π) + π by rw [hx₁]; field_simp; ring, Complex.exp_neg,
        show (((n * (2 * π) + π : ℝ) : ℂ)) * I = n * (2 * π * I) + π * I by push_cast; ring, Complex.exp_add,
        Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      norm_num
    rw [e, mul_neg_one, neg_mul, neg_re, re_ofReal_mul, neg_pos] at h2
    exact neg_of_mul_neg_right h2 (hA x₁ (by linarith)).le
  have hc : ContinuousOn (fun x => (w x).re) (Icc x₀ x₁) :=
    continuous_re.comp_continuousOn (hw.mono fun x hx => mem_Ioi.2 (by linarith [hx.1]))
  obtain ⟨x, hx, h3⟩ := intermediate_value_Icc' h01.le hc ⟨p1.le, p0.le⟩
  exact ⟨x, by linarith [hx.1], h3⟩

/-- **Figure 10.62.1**: `ber` and `bei` have arbitrarily large zeros. -/
theorem kelvin_ber_bei_zeros (R : ℝ) : (∃ x > R, kelvinBer 0 x = 0) ∧ ∃ x > R, kelvinBei 0 x = 0 := by
  have h2 : (0 : ℝ) < 1 / √2 := by positivity
  have hA : ∀ x : ℝ, 0 < x → 0 < √(2 * π) * √x * Real.exp (-(x / √2)) := fun x hx => by
    have := Real.pi_pos; positivity
  have hc := continuous_kelvinJ_zero
  refine ⟨frequently_re_eq_zero h2 hA hc.continuousOn tendsto_kelvinJ_scaled R, ?_⟩
  obtain ⟨x, hx, h⟩ := frequently_re_eq_zero (w := fun x => -I * kelvinJ 0 x) (δ := -(π / 8) - π / 2) h2 hA
    (by fun_prop) (tendsto_kelvinJ_scaled.congr fun x => by
      have e : cexp (-(((1 / √2 * x + (-(π / 8) - π / 2) : ℝ) : ℂ) * I)) =
          cexp (-(((1 / √2 * x + -(π / 8) : ℝ) : ℂ) * I)) * I := by
        rw [← cexp_add_pi_div_two_mul_I]; congr 1; push_cast; ring
      rw [e]
      linear_combination ((√(2 * π) * √x * Real.exp (-(x / √2)) : ℝ) : ℂ) *
        cexp (-(((1 / √2 * x + -(π / 8) : ℝ) : ℂ) * I)) * kelvinJ 0 x * I_sq) R
  refine ⟨x, hx, ?_⟩
  rw [neg_mul, neg_re, I_mul_re, neg_neg] at h
  exact h

/-- **Figure 10.62.2**: `ker_ν` and `kei_ν` have arbitrarily large zeros, for every real `ν`. -/
theorem kelvin_ker_kei_zeros (ν R : ℝ) : (∃ x > R, kelvinKer ν x = 0) ∧ ∃ x > R, kelvinKei ν x = 0 := by
  have h2 : (0 : ℝ) < 1 / √2 := by positivity
  have hA : ∀ x : ℝ, 0 < x → 0 < √(2 / π) * √x * Real.exp (x / √2) := fun x hx => by
    have := Real.pi_pos; positivity
  have hc : ContinuousOn (kelvinK ν) (Ioi 0) := fun x hx => (kelvinJet_K ν x hx).1.continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun x => conj (kelvinK ν x)) (Ioi 0) := continuous_conj.comp_continuousOn hc
  have ht : Tendsto (fun x : ℝ => ((√(2 / π) * √x * Real.exp (x / √2) : ℝ) : ℂ) *
      cexp (-(((1 / √2 * x + (ν * π / 2 + π / 8) : ℝ) : ℂ) * I)) * conj (kelvinK ν x)) atTop (𝓝 1) := by
    have := (continuous_conj.tendsto 1).comp (tendsto_kelvinK_scaled ν)
    rw [map_one] at this
    refine this.congr fun x => ?_
    rw [Function.comp_apply, map_mul, map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  constructor
  · obtain ⟨x, hx, h⟩ := frequently_re_eq_zero h2 hA hc' ht R
    exact ⟨x, hx, by rwa [conj_re] at h⟩
  · obtain ⟨x, hx, h⟩ := frequently_re_eq_zero (w := fun x => -I * conj (kelvinK ν x))
      (δ := ν * π / 2 + π / 8 - π / 2) h2 hA (continuousOn_const.mul hc') (ht.congr fun x => by
      have e : cexp (-(((1 / √2 * x + (ν * π / 2 + π / 8 - π / 2) : ℝ) : ℂ) * I)) =
          cexp (-(((1 / √2 * x + (ν * π / 2 + π / 8) : ℝ) : ℂ) * I)) * I := by
        rw [← cexp_add_pi_div_two_mul_I]; congr 1; push_cast; ring
      rw [e]
      linear_combination ((√(2 / π) * √x * Real.exp (x / √2) : ℝ) : ℂ) *
        cexp (-(((1 / √2 * x + (ν * π / 2 + π / 8) : ℝ) : ℂ) * I)) * conj (kelvinK ν x) * I_sq) R
    refine ⟨x, hx, ?_⟩
    rw [neg_mul, neg_re, I_mul_re, neg_neg, conj_im, neg_eq_zero] at h
    exact h

/-- **Figures 10.62.3, 10.62.4**: `e^{−x/√2}M(x) → 0` and `e^{x/√2}N_ν(x) → 0` as `x → ∞`. -/
theorem tendsto_kelvin_scaled (ν : ℝ) :
    Tendsto (fun x => Real.exp (-(x / √2)) * kelvinM 0 x) atTop (𝓝 0) ∧
    Tendsto (fun x => Real.exp (x / √2) * kelvinN ν x) atTop (𝓝 0) := by
  have hp := Real.pi_pos
  have key {c : ℝ} (hc : 0 < c) {E n : ℝ → ℝ} (h : Tendsto (fun x => √c * √x * E x * n x) atTop (𝓝 1)) :
      Tendsto (fun x => E x * n x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (√c * √x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop (Real.sqrt_pos.2 hc))
    have h2 := h1.mul h
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := (mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hx)).ne'
    field_simp
  constructor
  · refine key (show 0 < 2 * π by positivity) ?_
    have := tendsto_kelvinJ_scaled.norm
    rw [norm_one] at this
    refine this.congr fun x => ?_
    rw [norm_mul, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity), kelvinM_eq_norm]
  · refine key (show 0 < 2 / π by positivity) ?_
    have := (tendsto_kelvinK_scaled ν).norm
    rw [norm_one] at this
    refine this.congr fun x => ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity), kelvinN_eq_norm]

/-! ### `ker` and `kei` at `0` -/

theorem harmonic_le_factorial (k : ℕ) : (harmonic k : ℝ) ≤ (k.factorial : ℝ) := by
  have h : (harmonic k : ℝ) ≤ k := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [harmonic_succ]; push_cast
      have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      linarith
  exact h.trans (by exact_mod_cast Nat.self_le_factorial k)

theorem harmonic_nonneg' (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  rw [harmonic]; push_cast; exact Finset.sum_nonneg fun i _ => by positivity

/-- The series in 10.31.2 tends to `0` as `z → 0`. -/
theorem tendsto_harmonic_series : Tendsto (fun z : ℂ => ∑' k : ℕ, (harmonic k : ℂ) * (1 / 4 * z ^ 2) ^ k /
    (k.factorial : ℂ) ^ 2) (𝓝 0) (𝓝 0) := by
  have hs : Summable fun k : ℕ => (1 : ℝ) ^ k / k.factorial := Real.summable_pow_div_factorial 1
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0 : ℂ)) (g := fun _ : ℕ => (0 : ℂ)) hs
    (f := fun (z : ℂ) (k : ℕ) => (harmonic k : ℂ) * (1 / 4 * z ^ 2) ^ k / (k.factorial : ℂ) ^ 2) (fun k => by
      have hc : Continuous fun z : ℂ => (harmonic k : ℂ) * (1 / 4 * z ^ 2) ^ k / (k.factorial : ℂ) ^ 2 := by fun_prop
      have h0 := hc.tendsto 0
      rcases k with _ | k
      · simp
      · simpa using h0) ?_
  · simpa using h
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz k
    rw [mem_ball_zero_iff] at hz
    have hu : ‖(1 / 4 * z ^ 2 : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_pow]; norm_num
      nlinarith [norm_nonneg z]
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_natCast,
      show ((harmonic k : ℚ) : ℂ) = ((harmonic k : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (harmonic_nonneg' k), one_pow, div_le_div_iff₀ (by positivity) hf]
    calc _ ≤ (k.factorial : ℝ) * 1 * k.factorial := by
          gcongr
          · exact harmonic_le_factorial k
          · exact pow_le_one₀ (norm_nonneg _) hu
      _ = _ := by ring

/-- `ker x`, `kei x` near `0`, with an `o(1)` term. -/
theorem exists_kelvinK_zero : ∃ T : ℝ → ℂ, Tendsto T (𝓝[>] 0) (𝓝 0) ∧ ∀ x : ℝ, 0 < x →
    kelvinKer 0 x = -(Real.log x + (Real.eulerMascheroniConstant - Real.log 2)) * kelvinBer 0 x +
      π / 4 * kelvinBei 0 x + (T x).re ∧
    kelvinKei 0 x = -(Real.log x + (Real.eulerMascheroniConstant - Real.log 2)) * kelvinBei 0 x -
      π / 4 * kelvinBer 0 x + (T x).im := by
  have hl : Tendsto (fun x : ℝ => (x : ℂ) * cexp (π / 4 * I)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => (x : ℂ) * cexp (π / 4 * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨_, tendsto_harmonic_series.comp hl, fun x hx => ?_⟩
  have hz := slitPlane_ne_zero (ray_mem_slitPlane hx)
  have h := dlmf_10_31_2 hz
  have hlog : log (1 / 2 * (x * cexp (π / 4 * I))) + Real.eulerMascheroniConstant =
      ((Real.log x + (Real.eulerMascheroniConstant - Real.log 2) : ℝ) : ℂ) + (π / 4 : ℝ) * I := by
    rw [log_half_mul hz, (kelvin_ray_log hx).1, one_div, Real.log_inv]; push_cast; ring
  rw [hlog, ← kelvinJ_zero_eq] at h
  have hK : kelvinK 0 x = besselK 0 (x * cexp (π / 4 * I)) := by simp [kelvinK]
  rw [← hK] at h
  constructor
  · rw [kelvinKer, h, add_re, neg_mul, neg_re, add_mul, add_re, re_ofReal_mul, mul_assoc, re_ofReal_mul, I_mul_re,
      ← kelvinBer, ← kelvinBei, Function.comp_apply]
    ring
  · rw [kelvinKei, h, add_im, neg_mul, neg_im, add_mul, add_im, im_ofReal_mul, mul_assoc, im_ofReal_mul, I_mul_im,
      ← kelvinBer, ← kelvinBei, Function.comp_apply]
    ring

/-- `x ln x → 0` and `ln x · bei x → 0` as `x → 0⁺`. -/
theorem tendsto_log_mul_bei : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ => Real.log x * kelvinBei 0 x) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨h1, ?_⟩
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 dlmf_figure_10_62_1_zero.2.2.2).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := ne_of_gt hx
  rw [zero_add, dlmf_figure_10_62_1_zero.2.1, sub_zero, smul_eq_mul]
  field_simp

/-- **Figure 10.62.2**: `ker x → ∞` and `kei x → −π/4` as `x → 0⁺`. -/
theorem dlmf_figure_10_62_2_zero :
    Tendsto (kelvinKer 0) (𝓝[>] 0) atTop ∧ Tendsto (kelvinKei 0) (𝓝[>] 0) (𝓝 (-(π / 4))) := by
  obtain ⟨T, hT, h⟩ := exists_kelvinK_zero
  have hc := continuous_kelvinJ_zero
  have hber : Tendsto (kelvinBer 0) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Continuous (kelvinBer 0) := continuous_re.comp hc
    simpa only [dlmf_figure_10_62_1_zero.1] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbei : Tendsto (kelvinBei 0) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous (kelvinBei 0) := continuous_im.comp hc
    simpa only [dlmf_figure_10_62_1_zero.2.1] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hTr : Tendsto (fun x => (T x).re) (𝓝[>] 0) (𝓝 0) := (continuous_re.tendsto 0).comp hT
  have hTi : Tendsto (fun x => (T x).im) (𝓝[>] 0) (𝓝 0) := (continuous_im.tendsto 0).comp hT
  set c := Real.eulerMascheroniConstant - Real.log 2
  constructor
  · have h1 : Tendsto (fun x => -(Real.log x + c)) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ c Real.tendsto_log_nhdsGT_zero)
    have h2 := (h1.atTop_mul_pos one_pos hber).atTop_add ((hbei.const_mul (π / 4)).add hTr)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(h x hx).1]; ring
  · have h2 := (((tendsto_log_mul_bei.2.neg).sub (hbei.const_mul c)).sub (hber.const_mul (π / 4))).add hTi
    rw [show -(0 : ℝ) - c * 0 - π / 4 * 1 + 0 = -(π / 4) by ring] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(h x hx).2]; ring

/-- `x(ker′x + i kei′x) → −1` as `x → 0⁺`. -/
theorem tendsto_mul_kelvinKD_zero : Tendsto (fun x : ℝ => (x : ℂ) * kelvinKD 0 x) (𝓝[>] 0) (𝓝 (-1)) := by
  have hl : Tendsto (fun x : ℝ => (x : ℂ) * cexp (π / 4 * I)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => (x : ℂ) * cexp (π / 4 * I) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using slitPlane_ne_zero (ray_mem_slitPlane hx)
  have h1 := dlmf_10_30_2 (ν := 1) (by norm_num)
  have h2 : Tendsto (fun z : ℂ => z * besselK 1 z) (𝓝[≠] 0) (𝓝 1) := by
    have hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (1 / 2 * Gamma 1 * (1 / 2 * z) ^ (-1 : ℂ) : ℂ) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 0 := hz
      rw [Gamma_one, cpow_neg_one]; simp [hz']
    refine ((Asymptotics.isEquivalent_iff_tendsto_one hg).1 h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    rw [Pi.div_apply, Gamma_one, cpow_neg_one]; field_simp
  have h3 := (h2.comp hl).neg
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.comp_apply, kelvinKD, ofReal_zero, (dlmf_10_29_3 (ray_mem_slitPlane hx)).2]
  simp only [zero_mul, zero_div, neg_zero, Complex.exp_zero, one_mul]
  ring

/-- **Figure 10.62.2**: `ker′x → −∞` and `kei′x → 0` as `x → 0⁺`. -/
theorem dlmf_figure_10_62_2_deriv_zero :
    Tendsto (deriv (kelvinKer 0)) (𝓝[>] 0) atBot ∧ Tendsto (deriv (kelvinKei 0)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_mul_kelvinKD_zero
  have hr : Tendsto (fun x : ℝ => x * (kelvinKD 0 x).re) (𝓝[>] 0) (𝓝 (-1)) := by
    have := (continuous_re.tendsto (-1)).comp h
    rw [neg_re, one_re] at this
    exact this.congr fun x => by rw [Function.comp_apply, re_ofReal_mul]
  have hi : Tendsto (fun x : ℝ => x * (kelvinKD 0 x).im) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_im.tendsto (-1)).comp h
    rw [neg_im, one_im, neg_zero] at this
    exact this.congr fun x => by rw [Function.comp_apply, im_ofReal_mul]
  constructor
  · refine (hr.neg_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have e : deriv (kelvinKer 0) x = (kelvinKD 0 x).re := ((kelvinJet_K 0).parts hx').1.deriv
    rw [e]; field_simp
  · -- `(x kei′)′ = x ker x → 0`
    have d (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => s * (kelvinKD 0 s).im) (t * kelvinKer 0 t) t := by
      have d : HasDerivAt (fun t => (kelvinKD 0 t).im) _ t :=
        imCLM.hasFDerivAt.comp_hasDerivAt t (kelvinJet_K 0 t ht).2
      refine ((hasDerivAt_id t).mul d).congr_deriv ?_
      have e : -(kelvinKD 0 t) / t + (I + ((0 : ℝ) : ℂ) ^ 2 / t ^ 2) * kelvinK 0 t =
        ((-1 / t : ℝ) : ℂ) * kelvinKD 0 t + I * kelvinK 0 t := by push_cast; ring
      rw [imCLM_apply, e, add_im, im_ofReal_mul, I_mul_im, id_eq, kelvinKer]
      field_simp; ring
    have hk : Tendsto (fun x : ℝ => x * kelvinKer 0 x) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨T, hT, hK⟩ := exists_kelvinK_zero
      have hc := continuous_kelvinJ_zero
      have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hber : Tendsto (kelvinBer 0) (𝓝[>] 0) (𝓝 (kelvinBer 0 0)) :=
        ((continuous_re.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
      have hbei : Tendsto (kelvinBei 0) (𝓝[>] 0) (𝓝 (kelvinBei 0 0)) :=
        ((continuous_im.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
      have hTr : Tendsto (fun x => (T x).re) (𝓝[>] 0) (𝓝 0) := (continuous_re.tendsto 0).comp hT
      have h2 := ((tendsto_log_mul_bei.1.add (hx0.mul_const
        (Real.eulerMascheroniConstant - Real.log 2))).neg.mul hber).add (hx0.mul ((hbei.const_mul (π / 4)).add hTr))
      simp only [zero_mul, add_zero, neg_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [(hK x hx).1]; ring
    rw [Metric.tendsto_nhdsWithin_nhds] at hk ⊢
    intro ε hε
    obtain ⟨r, hr0, hr1⟩ := hk (ε / 2) (by positivity)
    refine ⟨r, hr0, fun x hx hxr => ?_⟩
    have hx' : (0 : ℝ) < x := hx
    rw [Real.dist_0_eq_abs, abs_of_pos hx'] at hxr
    have e : deriv (kelvinKei 0) x = (kelvinKD 0 x).im := ((kelvinJet_K 0).parts hx').2.deriv
    have hb : ∀ s ∈ Ioo 0 x, ‖x * (kelvinKD 0 x).im - s * (kelvinKD 0 s).im‖ ≤ ε / 2 * x := fun s hs => by
      have h3 := (convex_Icc s x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => s * (kelvinKD 0 s).im) (f' := fun t => t * kelvinKer 0 t) (C := ε / 2) (x := s) (y := x)
        (fun t (ht : t ∈ Icc s x) => (d t (hs.1.trans_le ht.1)).hasDerivWithinAt) (fun t (ht : t ∈ Icc s x) => by
          have ht0 : 0 < t := hs.1.trans_le ht.1
          have := hr1 (mem_Ioi.2 ht0) (by rw [Real.dist_0_eq_abs, abs_of_pos ht0]; linarith [ht.2])
          rw [dist_zero_right] at this
          exact this.le) (left_mem_Icc.2 hs.2.le) (right_mem_Icc.2 hs.2.le)
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs.2)]; linarith [hs.1]
    have h4 : ‖x * (kelvinKD 0 x).im - 0‖ ≤ ε / 2 * x := by
      refine le_of_tendsto ((tendsto_const_nhds.sub hi).norm) ?_
      filter_upwards [Ioo_mem_nhdsGT hx'] with s hs using hb s hs
    rw [sub_zero, norm_mul, Real.norm_of_nonneg hx'.le, mul_comm] at h4
    rw [e, dist_zero_right]
    linarith [le_of_mul_le_mul_right h4 hx']

end Azurite.DLMF
