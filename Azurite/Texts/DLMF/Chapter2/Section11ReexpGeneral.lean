/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7Late
public import Azurite.Texts.DLMF.Chapter2.Section11Resurgence

@[expose] public section

/-!
# DLMF 2.11.22–2.11.23 for a general rank-one equation

Olde Daalhuis and Olver (1994), Theorem 2.2, in the logarithmic variable `ζ` (`z = e^ζ`), for the
normalized equation `λ₂ − λ₁ = 1`. Main theorem `RankOneData.dlmf_2_11_22_23`.

* A Cauchy integral formula on the half-strip `ℜζ > R₀`, `θ < ℑζ < θ + 2π` with the kernel
  `e^{ζ₀}/(e^ζ − e^{ζ₀})` (the `t`-plane kernel `dt/(t − z)`): `rect_cauchy`, `halfstrip_cauchy`.
  Applied to `(v − ∑_{k<n} Aₖ e^{−kζ}) e^{nζ}` it gives their representation (3.9) of the
  remainder (`stripRem_repr`); the polynomial part drops out of the left side
  (`integral_pow_cauchyK_left`).
* The terminant as `∫ e^{qx − e^x}/(e^x + z) dx` (`integral_gexp_div`, their (5.3)), the pole
  subtraction of their Lemma 6.1 (`pole_sub_bound`), and the growth bounds `superexp_le`,
  `gamma_rpow_le` give `reexp_bound`: the re-expansion with error `O(e^{−ρ}|e^{−z}|ρ^{−m})` for
  `|ph z| < π`, uniformly up to the Stokes lines, which are then reached by continuity. Their §6
  rotation of the integration ray is not needed.
* Beyond the Stokes lines, the connection formulas 2.7.17 give `reexpRem₁_conn`,
  `reexpRem₂_conn`, with `m` terms of the other solution's expansion, so their §7 detour through
  the late-coefficient bounds of Theorem 2.1 is not needed either.
-/

open Complex Filter Topology Set Metric Finset MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The Cauchy kernel in the logarithmic variable -/

/-- `e^{ζ₀}/(e^ζ − e^{ζ₀})`, the kernel `z/(t − z)` with `t = e^ζ`, `z = e^{ζ₀}`. -/
noncomputable def cauchyK (ζ₀ ζ : ℂ) : ℂ := cexp ζ₀ / (cexp ζ - cexp ζ₀)

theorem cauchyK_add_two_pi_I (ζ₀ ζ : ℂ) : cauchyK ζ₀ (ζ + 2 * π * I) = cauchyK ζ₀ ζ := by
  simp [cauchyK, Complex.exp_add]

theorem cexp_ne_cexp_of_im {ζ₀ ζ : ℂ} (hne : ζ ≠ ζ₀) (him : |ζ.im - ζ₀.im| < 2 * π) :
    cexp ζ ≠ cexp ζ₀ := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have himn : ζ.im - ζ₀.im = n * (2 * π) := by
    have := congrArg Complex.im hn; simp at this; linarith
  rcases eq_or_ne n 0 with h0 | h0
  · exact hne (by rw [hn, h0]; simp)
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    rw [himn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
    nlinarith [Real.pi_pos]

theorem one_sub_mem_slitPlane_of_norm {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have := Complex.re_le_norm w
  simp only [sub_re, one_re]; linarith

/-- `∫_θ^{θ+2π} e^{ζ₀}/(e^{x+iy} − e^{ζ₀}) dy = 0` for `x > ℜζ₀`. -/
theorem integral_cauchyK_right {ζ₀ : ℂ} {x : ℝ} (hx : ζ₀.re < x) (θ : ℝ) :
    ∫ y in θ..θ + 2 * π, cauchyK ζ₀ (x + y * I) = 0 := by
  set w : ℝ → ℂ := fun y => cexp (ζ₀ - (x + y * I))
  have hw : ∀ y, ‖w y‖ < 1 := fun y => by
    simp only [w, Complex.norm_exp, sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
    simp only [mul_zero, mul_one, sub_self, add_zero]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hK : ∀ y : ℝ, cauchyK ζ₀ (x + y * I) = w y / (1 - w y) := by
    intro y
    have h1 : cexp ((x : ℂ) + y * I) ≠ 0 := Complex.exp_ne_zero _
    simp only [cauchyK, w, Complex.exp_sub]
    have h2 : cexp ((x : ℂ) + y * I) - cexp ζ₀ ≠ 0 := by
      intro h
      have := hw y
      simp only [w, Complex.exp_sub] at this
      rw [show cexp ζ₀ = cexp ((x : ℂ) + y * I) by linear_combination -h, div_self h1,
        norm_one] at this
      exact lt_irrefl _ this
    field_simp
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -I * Complex.log (1 - w y))
      (cauchyK ζ₀ (x + y * I)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - w y) (I * w y) y := by
      have : HasDerivAt (fun y : ℝ => ζ₀ - (x + y * I)) (-I) y := by
        have := ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
        simpa using this.const_sub ζ₀
      have := (this.cexp).const_sub 1
      convert this using 1; simp only [w]; ring
    have h2 := h1.clog_real (one_sub_mem_slitPlane_of_norm (hw y))
    convert h2.const_mul (-I) using 1
    rw [hK]
    have : 1 - w y ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm (hw y))
    field_simp
    ring_nf; rw [I_sq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
  · have : w (θ + 2 * π) = w θ := by
      simp only [w]
      rw [show ζ₀ - ((x : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I) = ζ₀ - (x + θ * I) + -(2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
        mul_one]
    simp only [this, sub_self]
  · apply Continuous.intervalIntegrable
    have : Continuous fun y : ℝ => w y / (1 - w y) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
      exact Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm (hw y))
    exact this.congr fun y => (hK y).symm

/-- `∫_θ^{θ+2π} e^{ζ₀}/(e^{x+iy} − e^{ζ₀}) dy = −2π` for `x < ℜζ₀`. -/
theorem integral_cauchyK_left {ζ₀ : ℂ} {x : ℝ} (hx : x < ζ₀.re) (θ : ℝ) :
    ∫ y in θ..θ + 2 * π, cauchyK ζ₀ (x + y * I) = -(2 * π) := by
  set w : ℝ → ℂ := fun y => cexp ((x + y * I) - ζ₀)
  have hw : ∀ y, ‖w y‖ < 1 := fun y => by
    simp only [w, Complex.norm_exp, sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
    simp only [mul_zero, mul_one, sub_self, add_zero]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hK : ∀ y : ℝ, cauchyK ζ₀ (x + y * I) = -1 - w y / (1 - w y) := by
    intro y
    have h1 : cexp ζ₀ ≠ 0 := Complex.exp_ne_zero _
    have h3 : 1 - w y ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm (hw y))
    have h2 : cexp ((x : ℂ) + y * I) - cexp ζ₀ ≠ 0 := by
      intro h
      apply h3
      simp only [w, Complex.exp_sub]
      rw [show cexp ((x : ℂ) + y * I) = cexp ζ₀ by linear_combination h, div_self h1, sub_self]
    have h2' : cexp ζ₀ - cexp ((x : ℂ) + y * I) ≠ 0 := fun h => h2 (by linear_combination -h)
    simp only [cauchyK, w, Complex.exp_sub] at h3 ⊢
    field_simp
    ring
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -(y : ℂ) - I * Complex.log (1 - w y))
      (cauchyK ζ₀ (x + y * I)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - w y) (-(I * w y)) y := by
      have : HasDerivAt (fun y : ℝ => ((x : ℂ) + y * I) - ζ₀) I y := by
        have := ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
        simpa using this.sub_const ζ₀
      have := (this.cexp).const_sub 1
      convert this using 1; simp only [w]; ring
    have h2 := (h1.clog_real (one_sub_mem_slitPlane_of_norm (hw y))).const_mul I
    have h0 : HasDerivAt (fun y : ℝ => -(y : ℂ)) (-1) y := by
      simpa using (hasDerivAt_id (y : ℝ)).ofReal_comp.fun_neg
    have h3 := h0.fun_sub h2
    convert h3 using 1
    rw [hK]
    have : 1 - w y ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm (hw y))
    field_simp
    ring_nf; rw [I_sq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
  · have : w (θ + 2 * π) = w θ := by
      simp only [w]
      rw [show ((x : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I) - ζ₀ = ((x : ℂ) + θ * I - ζ₀) + 2 * π * I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [this]; push_cast; ring
  · apply Continuous.intervalIntegrable
    have : Continuous fun y : ℝ => -1 - w y / (1 - w y) := by
      refine continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) fun y => ?_)
      exact Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm (hw y))
    exact this.congr fun y => (hK y).symm

theorem cexp_ne_cexp_rect {ζ₀ ζ : ℂ} {θ : ℝ} (h2 : θ < ζ₀.im) (h3 : ζ₀.im < θ + 2 * π)
    (hζ1 : θ ≤ ζ.im) (hζ2 : ζ.im ≤ θ + 2 * π) (hne : ζ ≠ ζ₀) : cexp ζ ≠ cexp ζ₀ :=
  cexp_ne_cexp_of_im hne (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- **Cauchy's integral formula on a rectangle** `R₀ ≤ ℜζ ≤ R`, `θ ≤ ℑζ ≤ θ + 2π` with the
kernel `e^{ζ₀}/(e^ζ − e^{ζ₀})` (whose residue at `ζ₀` is `1`). -/
theorem rect_cauchy {g : ℂ → ℂ} {b R₀ R θ : ℝ} (hg : DifferentiableOn ℂ g {ζ | b < ζ.re})
    (hb : b < R₀) {ζ₀ : ℂ} (h1 : R₀ < ζ₀.re) (h1' : ζ₀.re < R) (h2 : θ < ζ₀.im)
    (h3 : ζ₀.im < θ + 2 * π) :
    (∫ x in R₀..R, g (x + θ * I) * cauchyK ζ₀ (x + θ * I)) -
      (∫ x in R₀..R, g (x + (θ + 2 * π : ℝ) * I) * cauchyK ζ₀ (x + (θ + 2 * π : ℝ) * I)) +
      I * (∫ y in θ..θ + 2 * π, g (R + y * I) * cauchyK ζ₀ (R + y * I)) -
      I * (∫ y in θ..θ + 2 * π, g (R₀ + y * I) * cauchyK ζ₀ (R₀ + y * I)) = 2 * π * I * g ζ₀ := by
  set S : Set ℂ := {ζ | b < ζ.re}
  have hSo : IsOpen S := isOpen_lt continuous_const continuous_re
  have hζ₀S : ζ₀ ∈ S := show b < ζ₀.re by linarith
  set D := dslope g ζ₀
  set DE := dslope cexp ζ₀
  have hD : DifferentiableOn ℂ D S := (differentiableOn_dslope (hSo.mem_nhds hζ₀S)).mpr hg
  have hDE : DifferentiableOn ℂ DE univ :=
    (differentiableOn_dslope Filter.univ_mem).mpr Complex.differentiable_exp.differentiableOn
  set Rect := uIcc R₀ R ×ℂ uIcc θ (θ + 2 * π)
  have hRS : Rect ⊆ S := fun ζ hζ => by
    rw [mem_reProdIm, Set.uIcc_of_le (by linarith)] at hζ
    show b < ζ.re; linarith [hζ.1.1]
  have hmem : ∀ ζ ∈ Rect, θ ≤ ζ.im ∧ ζ.im ≤ θ + 2 * π := fun ζ hζ => by
    rw [mem_reProdIm, Set.uIcc_of_le (by linarith [Real.pi_pos] : θ ≤ θ + 2 * π)] at hζ
    exact hζ.2
  have hslope : ∀ ζ, ζ ≠ ζ₀ → DE ζ = (cexp ζ - cexp ζ₀) / (ζ - ζ₀) := fun ζ h => by
    show dslope cexp ζ₀ ζ = _
    rw [dslope_of_ne _ h, slope_def_field]
  have hDE0 : ∀ ζ ∈ Rect, DE ζ ≠ 0 := by
    intro ζ hζ
    by_cases h : ζ = ζ₀
    · rw [h]; show dslope cexp ζ₀ ζ₀ ≠ 0
      rw [dslope_same, Complex.deriv_exp]; exact Complex.exp_ne_zero _
    · rw [hslope ζ h]
      exact div_ne_zero (sub_ne_zero.mpr (cexp_ne_cexp_rect h2 h3 (hmem ζ hζ).1 (hmem ζ hζ).2 h))
        (sub_ne_zero.mpr h)
  set h : ℂ → ℂ := fun ζ => D ζ * (cexp ζ₀ / DE ζ)
  have hh : DifferentiableOn ℂ h Rect :=
    (hD.mono hRS).mul ((differentiableOn_const _).div (hDE.mono (subset_univ _)) hDE0)
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn h (R₀ + θ * I)
    (R + (θ + 2 * π : ℝ) * I) (by
      convert hh using 2 <;> simp)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
  -- off `ζ₀`, `h = (g − g(ζ₀)) K`
  have hhK : ∀ ζ, ζ ≠ ζ₀ → θ ≤ ζ.im → ζ.im ≤ θ + 2 * π →
      h ζ = g ζ * cauchyK ζ₀ ζ - g ζ₀ * cauchyK ζ₀ ζ := by
    intro ζ hne hi1 hi2
    have he : cexp ζ - cexp ζ₀ ≠ 0 := sub_ne_zero.mpr (cexp_ne_cexp_rect h2 h3 hi1 hi2 hne)
    have hz : ζ - ζ₀ ≠ 0 := sub_ne_zero.mpr hne
    simp only [h, D, hslope ζ hne, dslope_of_ne _ hne, slope_def_field, cauchyK]
    field_simp
  -- the four edges
  have hgc : ContinuousOn g S := hg.continuousOn
  have edge_h : ∀ (f : ℝ → ℂ) (a c : ℝ), Continuous f →
      (∀ t ∈ uIcc a c, f t ≠ ζ₀ ∧ θ ≤ (f t).im ∧ (f t).im ≤ θ + 2 * π ∧ b < (f t).re) →
      ∫ t in a..c, h (f t) = (∫ t in a..c, g (f t) * cauchyK ζ₀ (f t)) -
        g ζ₀ * ∫ t in a..c, cauchyK ζ₀ (f t) := by
    intro f a c hf hP
    have hK : ContinuousOn (fun t => cauchyK ζ₀ (f t)) (uIcc a c) :=
      continuousOn_const.div (by fun_prop) fun t ht => sub_ne_zero.mpr
        (cexp_ne_cexp_rect h2 h3 (hP t ht).2.1 (hP t ht).2.2.1 (hP t ht).1)
    have hG : ContinuousOn (fun t => g (f t)) (uIcc a c) :=
      hgc.comp hf.continuousOn fun t ht => (hP t ht).2.2.2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun t ht =>
        hhK (f t) (hP t ht).1 (hP t ht).2.1 (hP t ht).2.2.1
    · exact (hG.mul hK).intervalIntegrable
    · exact (continuousOn_const.mul hK).intervalIntegrable
  have hθ2 : θ ≤ θ + 2 * π := by linarith [Real.pi_pos]
  have hR : R₀ ≤ R := by linarith
  have eb := edge_h (fun x : ℝ => (x : ℂ) + θ * I) R₀ R (by fun_prop) fun t ht => by
    rw [Set.uIcc_of_le hR] at ht
    refine ⟨fun h' => ?_, by simp, by simp; linarith [Real.pi_pos], by simp; linarith [ht.1]⟩
    have := congrArg Complex.im h'; simp at this; linarith
  have et := edge_h (fun x : ℝ => (x : ℂ) + (θ + 2 * π : ℝ) * I) R₀ R (by fun_prop) fun t ht => by
    rw [Set.uIcc_of_le hR] at ht
    refine ⟨fun h' => ?_, by simp; linarith [Real.pi_pos], by simp, by simp; linarith [ht.1]⟩
    have := congrArg Complex.im h'; simp at this; linarith
  have er := edge_h (fun y : ℝ => (R : ℂ) + y * I) θ (θ + 2 * π) (by fun_prop) fun t ht => by
    rw [Set.uIcc_of_le hθ2] at ht
    refine ⟨fun h' => ?_, by simpa using ht.1, by simpa using ht.2, by simp; linarith⟩
    have := congrArg Complex.re h'; simp at this; linarith
  have el := edge_h (fun y : ℝ => (R₀ : ℂ) + y * I) θ (θ + 2 * π) (by fun_prop) fun t ht => by
    rw [Set.uIcc_of_le hθ2] at ht
    refine ⟨fun h' => ?_, by simpa using ht.1, by simpa using ht.2, by simp; linarith⟩
    have := congrArg Complex.re h'; simp at this; linarith
  have kb : ∫ x in R₀..R, cauchyK ζ₀ ((x : ℂ) + (θ + 2 * π : ℝ) * I) =
      ∫ x in R₀..R, cauchyK ζ₀ ((x : ℂ) + θ * I) := by
    congr 1; funext x
    rw [show (x : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I = (x + θ * I) + 2 * π * I by push_cast; ring,
      cauchyK_add_two_pi_I]
  have kr := integral_cauchyK_right h1' θ
  have kl := integral_cauchyK_left h1 θ
  push_cast at hrect eb et er el kb ⊢
  rw [eb, et, er, el, kb, kr, kl] at hrect
  linear_combination hrect

theorem norm_cauchyK_le {ζ₀ ζ : ℂ} (h : ζ₀.re < ζ.re) :
    ‖cauchyK ζ₀ ζ‖ ≤ Real.exp ζ₀.re / (Real.exp ζ.re - Real.exp ζ₀.re) := by
  have hlt : Real.exp ζ₀.re < Real.exp ζ.re := Real.exp_lt_exp.mpr h
  have hd : Real.exp ζ.re - Real.exp ζ₀.re ≤ ‖cexp ζ - cexp ζ₀‖ := by
    have := norm_sub_norm_le (cexp ζ) (cexp ζ₀)
    rwa [Complex.norm_exp, Complex.norm_exp] at this
  rw [cauchyK, norm_div, Complex.norm_exp]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hd

/-- **Cauchy's integral formula on the half-strip** `ℜζ > R₀`, `θ < ℑζ < θ + 2π`, for `g`
bounded at `ℜζ → +∞`: the right side of the rectangle drops out. -/
theorem halfstrip_cauchy {g : ℂ → ℂ} {b R₀ θ : ℝ} (hg : DifferentiableOn ℂ g {ζ | b < ζ.re})
    (hb : b < R₀) {ζ₀ : ℂ} (h1 : R₀ < ζ₀.re) (h2 : θ < ζ₀.im) (h3 : ζ₀.im < θ + 2 * π)
    (hbd : ∃ M R₁ : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R₁ ≤ ζ.re → ‖g ζ‖ ≤ M)
    (hint : IntegrableOn (fun x : ℝ => (g (x + (θ + 2 * π : ℝ) * I) - g (x + θ * I)) *
      cauchyK ζ₀ (x + θ * I)) (Ioi R₀)) :
    2 * π * I * g ζ₀ = -(∫ x in Ioi R₀, (g (x + (θ + 2 * π : ℝ) * I) - g (x + θ * I)) *
      cauchyK ζ₀ (x + θ * I)) - I * ∫ y in θ..θ + 2 * π, g (R₀ + y * I) * cauchyK ζ₀ (R₀ + y * I) := by
  obtain ⟨M, R₁, hM⟩ := hbd
  set J := fun x : ℝ => (g (x + (θ + 2 * π : ℝ) * I) - g (x + θ * I)) * cauchyK ζ₀ (x + θ * I)
  set L := I * ∫ y in θ..θ + 2 * π, g (R₀ + y * I) * cauchyK ζ₀ (R₀ + y * I)
  set Rt := fun R : ℝ => I * ∫ y in θ..θ + 2 * π, g (R + y * I) * cauchyK ζ₀ (R + y * I)
  have hθ2 : θ ≤ θ + 2 * π := by linarith [Real.pi_pos]
  have key : ∀ R : ℝ, ζ₀.re < R → 2 * π * I * g ζ₀ = -(∫ x in R₀..R, J x) + Rt R - L := by
    intro R hR
    have h := rect_cauchy hg hb h1 hR h2 h3
    have hRR : R₀ ≤ R := by linarith
    have hcK : ∀ y : ℝ, θ < y → y < θ + 2 * π + 1 → True := fun _ _ _ => trivial
    have hint1 : IntervalIntegrable (fun x : ℝ => g (x + θ * I) * cauchyK ζ₀ (x + θ * I))
        volume R₀ R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (hg.continuousOn.comp (by fun_prop : Continuous fun x : ℝ =>
        (x : ℂ) + θ * I).continuousOn fun x hx => ?_).mul ?_
      · rw [Set.uIcc_of_le hRR] at hx; show b < _; simp; linarith [hx.1]
      · refine continuousOn_const.div (by fun_prop) fun x _ => sub_ne_zero.mpr ?_
        exact cexp_ne_cexp_rect h2 h3 (by simp) (by simp; linarith [Real.pi_pos])
          (fun h' => by have := congrArg Complex.im h'; simp at this; linarith)
    have hint2 : IntervalIntegrable (fun x : ℝ => g (x + (θ + 2 * π : ℝ) * I) *
        cauchyK ζ₀ (x + θ * I)) volume R₀ R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (hg.continuousOn.comp (by fun_prop : Continuous fun x : ℝ =>
        (x : ℂ) + (θ + 2 * π : ℝ) * I).continuousOn fun x hx => ?_).mul ?_
      · rw [Set.uIcc_of_le hRR] at hx; show b < _; simp; linarith [hx.1]
      · refine continuousOn_const.div (by fun_prop) fun x _ => sub_ne_zero.mpr ?_
        exact cexp_ne_cexp_rect h2 h3 (by simp) (by simp; linarith [Real.pi_pos])
          (fun h' => by have := congrArg Complex.im h'; simp at this; linarith)
    have hper : ∀ x : ℝ, cauchyK ζ₀ ((x : ℂ) + (θ + 2 * π : ℝ) * I) = cauchyK ζ₀ (x + θ * I) :=
      fun x => by
        rw [show (x : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I = (x + θ * I) + 2 * π * I by push_cast; ring,
          cauchyK_add_two_pi_I]
    have hJ : ∫ x in R₀..R, J x = (∫ x in R₀..R, g (x + (θ + 2 * π : ℝ) * I) *
        cauchyK ζ₀ (x + (θ + 2 * π : ℝ) * I)) -
        ∫ x in R₀..R, g (x + θ * I) * cauchyK ζ₀ (x + θ * I) := by
      simp only [hper]
      rw [← intervalIntegral.integral_sub hint2 hint1]
      congr 1; funext x; simp only [J]; ring
    rw [hJ]
    simp only [Rt, L]
    linear_combination -h
  have hRt : Tendsto Rt atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set c := Real.exp ζ₀.re
    have hlim : Tendsto (fun R : ℝ => 2 * π * (max M 0 * (c / (Real.exp R - c)))) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.exp R - c) atTop atTop :=
        tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop
      have := (h1.inv_tendsto_atTop).const_mul (2 * π * (max M 0 * c))
      simp only [mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Pi.inv_apply, div_eq_mul_inv]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (max R₁ ζ₀.re)] with R hR
    have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR.le
    have hR2 : ζ₀.re < R := (le_max_right _ _).trans_lt hR
    simp only [Rt, norm_mul, norm_I, one_mul]
    have hb' : ∀ y ∈ Set.uIoc θ (θ + 2 * π), ‖g (R + y * I) * cauchyK ζ₀ (R + y * I)‖ ≤
        max M 0 * (c / (Real.exp R - c)) := by
      intro y hy
      rw [Set.uIoc_of_le hθ2] at hy
      rw [norm_mul]
      have hK := norm_cauchyK_le (ζ := (R : ℂ) + y * I) (by simpa using hR2)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero] at hK
      have hc : 0 ≤ c / (Real.exp R - c) := div_nonneg (Real.exp_pos _).le
        (by linarith [Real.exp_lt_exp.mpr hR2])
      exact mul_le_mul ((hM _ (by simpa using hy.1.le) (by simpa using hy.2) (by simpa using hR1)).trans
        (le_max_left _ _)) hK (norm_nonneg _) (le_max_right _ _)
    calc _ ≤ max M 0 * (c / (Real.exp R - c)) * |θ + 2 * π - θ| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb'
      _ = _ := by rw [show θ + 2 * π - θ = 2 * π by ring, abs_of_pos (by positivity)]; ring
  have hlim : Tendsto (fun R : ℝ => -(∫ x in R₀..R, J x) + Rt R - L) atTop
      (𝓝 (-(∫ x in Ioi R₀, J x) + 0 - L)) :=
    (((intervalIntegral_tendsto_integral_Ioi R₀ hint tendsto_id).neg).add hRt).sub_const L
  have hconst : Tendsto (fun R : ℝ => -(∫ x in R₀..R, J x) + Rt R - L) atTop
      (𝓝 (2 * π * I * g ζ₀)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop ζ₀.re).mono fun R hR => key R hR)
  rw [tendsto_nhds_unique hconst hlim]
  simp only [J, L]; ring

/-! ### The terminant as an integral in the logarithmic variable -/

theorem norm_exp_add_cexp_polarW_ge {ρ φ : ℝ} (hρ : 0 < ρ) {m : ℝ}
    (hm : ∀ u : ℝ, 0 ≤ u → m ≤ ‖cexp (φ * I) + u‖) (x : ℝ) :
    ρ * m ≤ ‖(Real.exp x : ℂ) + cexp (polarW ρ φ)‖ := by
  rw [cexp_polarW hρ]
  have h := hm (Real.exp x / ρ) (by positivity)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have e : (Real.exp x : ℂ) + ρ * cexp (φ * I) = ρ * (cexp (φ * I) + ((Real.exp x / ρ : ℝ) : ℂ)) := by
    push_cast; field_simp; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  exact mul_le_mul_of_nonneg_left h hρ.le

theorem exp_add_cexp_polarW_ne {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : |φ| < π) (x : ℝ) :
    (Real.exp x : ℂ) + cexp (polarW ρ φ) ≠ 0 := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_norm_cexp_add hφ
  intro h
  have := norm_exp_add_cexp_polarW_ge hρ hmle x
  rw [h, norm_zero] at this
  nlinarith

theorem integrable_gexp_div {q : ℂ} (hq : 0 < q.re) {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : |φ| < π) :
    Integrable fun x : ℝ => gexp q x / ((Real.exp x : ℂ) + cexp (polarW ρ φ)) := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_norm_cexp_add hφ
  refine ((integrable_gexp hq).norm.const_mul (ρ * m)⁻¹).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((continuous_gexp q).div (by fun_prop)
      (exp_add_cexp_polarW_ne hρ hφ)).aestronglyMeasurable
  · rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (norm_pos_iff.mpr
      (exp_add_cexp_polarW_ne hρ hφ x)) (by positivity)).mpr
        (norm_exp_add_cexp_polarW_ge hρ hmle x)) (norm_nonneg _)

/-- `∫_ℝ e^{qx − e^x}/(e^x + z) dx = 2π z^{q−1} e^z F_q(z)` (Olde Daalhuis–Olver 1994, (5.3),
with `t = e^x`), `z = e^W`, `|ph z| < π`. -/
theorem integral_gexp_div {q : ℂ} (hq : 0 < q.re) {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : |φ| < π) :
    ∫ x : ℝ, gexp q x / ((Real.exp x : ℂ) + cexp (polarW ρ φ)) =
      2 * π * cexp ((q - 1) * polarW ρ φ) * cexp (cexp (polarW ρ φ)) *
        terminant q (polarW ρ φ) := by
  set W := polarW ρ φ
  have hW : cexp W = ρ * cexp (φ * I) := cexp_polarW hρ φ
  set Jq := ∫ u in Ioi (0 : ℝ), cexp (-(ρ * u)) * (u : ℂ) ^ (q - 1) / (cexp (φ * I) + u)
  have h := gamma_mul_eiP_rotated hq hρ hφ
  set g : ℝ → ℂ := fun T => cexp (-(T : ℂ)) * (T : ℂ) ^ (q - 1) / ((T : ℂ) + cexp W)
  -- `x ↦ e^x`
  have h1 : ∫ x : ℝ, gexp q x / ((Real.exp x : ℂ) + cexp W) = ∫ T in Ioi (0 : ℝ), g T := by
    rw [← integral_comp_exp]
    congr 1; funext x
    simp only [g, gexp, Complex.real_smul, ofReal_exp_cpow]
    rw [ofReal_exp]
    field_simp
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring_nf
  -- `T = ρu`
  have h2 : ∫ T in Ioi (0 : ℝ), g T = (ρ : ℂ) ^ (q - 1) * Jq := by
    have hs := integral_comp_mul_left_Ioi g 0 hρ
    rw [mul_zero] at hs
    have hs' : ∫ T in Ioi (0 : ℝ), g T = ρ * ∫ u in Ioi (0 : ℝ), g (ρ * u) := by
      rw [hs, Complex.real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hρ.ne'),
        one_mul]
    rw [hs', ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) < u := hu
    simp only [g]
    rw [ofReal_mul, Complex.ofReal_mul_cpow hρ.le, hW]
    have hne : cexp (φ * I) + (u : ℂ) ≠ 0 := by
      obtain ⟨m, hm, hmle⟩ := exists_pos_le_norm_cexp_add hφ
      intro h0; have := hmle u hu0.le; rw [h0, norm_zero] at this; linarith
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have e : (ρ : ℂ) * u + ρ * cexp (φ * I) = ρ * (cexp (φ * I) + u) := by ring
    rw [e]
    field_simp
  rw [h1, h2, terminant,
    show Complex.Gamma q / (2 * π) * eiP q W = (Complex.Gamma q * eiP q W) / (2 * π) by ring, h,
    ← hW]
  have hπ : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hρpow : (ρ : ℂ) ^ (q - 1) = cexp ((q - 1) * Real.log ρ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hρ.ne'), ← ofReal_log hρ.le]; ring_nf
  have e : 2 * π * cexp ((q - 1) * W) * cexp (cexp W) *
      (cexp (-cexp W) * cexp ((1 - q) * (φ * I)) * Jq / (2 * π)) =
      cexp ((q - 1) * W + cexp W + -cexp W + (1 - q) * (φ * I)) * Jq := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
    field_simp
  rw [hρpow, e]
  congr 2
  simp only [W, polarW]; ring

/-- The lower tail `∫_{−∞}^{X₀} e^{px − e^x}/(e^x + z) dx` is `O(e^{X₀ ℜp}/(ρ − e^{X₀}))`. -/
theorem norm_integral_Iic_gexp_div_le {p : ℂ} (hp : 0 < p.re) {ρ φ X₀ : ℝ}
    (hX : Real.exp X₀ < ρ) :
    ‖∫ x in Iic X₀, gexp p x / ((Real.exp x : ℂ) + cexp (polarW ρ φ))‖ ≤
      Real.exp (p.re * X₀) / (p.re * (ρ - Real.exp X₀)) := by
  have hρ : 0 < ρ := (Real.exp_pos _).trans hX
  have hd : 0 < ρ - Real.exp X₀ := by linarith
  have hb : ∀ x ∈ Iic X₀, ‖gexp p x / ((Real.exp x : ℂ) + cexp (polarW ρ φ))‖ ≤
      Real.exp (p.re * x) / (ρ - Real.exp X₀) := by
    intro x hx
    have hx' : x ≤ X₀ := hx
    have h1 : ρ - Real.exp X₀ ≤ ‖(Real.exp x : ℂ) + cexp (polarW ρ φ)‖ := by
      have := norm_sub_norm_le (cexp (polarW ρ φ)) (-(Real.exp x : ℂ))
      rw [norm_neg, sub_neg_eq_add, add_comm, cexp_polarW hρ, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hρ.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
      rw [cexp_polarW hρ]
      linarith [Real.exp_le_exp.mpr hx']
    rw [norm_div, norm_gexp]
    calc _ ≤ Real.exp (p.re * x) / ‖(Real.exp x : ℂ) + cexp (polarW ρ φ)‖ :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [Real.exp_pos x]))
            (norm_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le hd h1
  calc _ ≤ ∫ x in Iic X₀, Real.exp (p.re * x) / (ρ - Real.exp X₀) :=
        norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hp X₀).div_const _)
          ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hb))
    _ = _ := by
        rw [integral_div, integral_exp_mul_Iic hp X₀]; field_simp

/-! ### Subtracting the pole (Olde Daalhuis–Olver 1994, Lemma 6.1) -/

theorem exists_pos_le_norm_cexp_sub_one :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℂ, |w.im| ≤ π → 1 / 2 ≤ ‖w‖ → c₀ ≤ ‖cexp w - 1‖ := by
  set K : Set ℂ := (Icc (-1 : ℝ) 1 ×ℂ Icc (-π) π) ∩ {w | 1 / 2 ≤ ‖w‖}
  have hK : IsCompact K :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_le continuous_const continuous_norm)
  have hpos : ∀ w ∈ K, 0 < ‖cexp w - 1‖ := by
    intro w hw
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have him := congrArg Complex.im hn
    simp at him
    have hw1 := hw.1
    rw [mem_reProdIm] at hw1
    have hwim : |w.im| ≤ π := abs_le.mpr hw1.2
    rcases eq_or_ne n 0 with h0 | h0
    · have : w = 0 := by rw [hn, h0]; simp
      have := hw.2; simp only [Set.mem_ofPred_eq] at this; rw [‹w = 0›, norm_zero] at this; linarith
    · have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hwim
      nlinarith [Real.pi_pos]
  by_cases hne : K.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne (by fun_prop : Continuous fun w : ℂ =>
      ‖cexp w - 1‖).continuousOn
    refine ⟨min (‖cexp w₀ - 1‖) (1 - Real.exp (-1)), lt_min (hpos w₀ hw₀)
      (by have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0) ; linarith), fun w hw hw2 => ?_⟩
    by_cases hre : |w.re| ≤ 1
    · exact (min_le_left _ _).trans (hmin ⟨by rw [mem_reProdIm]; exact ⟨abs_le.mp hre, abs_le.mp hw⟩,
        hw2⟩)
    · refine (min_le_right _ _).trans ?_
      have h1 : |Real.exp w.re - 1| ≤ ‖cexp w - 1‖ := by
        have := abs_norm_sub_norm_le (cexp w) 1
        rwa [Complex.norm_exp, norm_one] at this
      refine le_trans ?_ h1
      rcases le_or_gt 0 w.re with h | h
      · rw [abs_of_nonneg h] at hre; push Not at hre
        rw [abs_of_nonneg (by linarith [Real.add_one_le_exp w.re])]
        have := Real.add_one_le_exp w.re
        have := Real.exp_pos (-1)
        have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      · rw [abs_of_neg h] at hre; push Not at hre
        rw [abs_of_neg (by linarith [Real.exp_lt_exp.mpr (show w.re < -1 by linarith),
          Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)])]
        linarith [Real.exp_lt_exp.mpr (show w.re < -1 by linarith)]
  · refine ⟨1 - Real.exp (-1), ?_, fun w hw hw2 => ?_⟩
    · have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith
    by_cases hre : |w.re| ≤ 1
    · exact absurd ⟨w, by rw [mem_reProdIm]; exact ⟨abs_le.mp hre, abs_le.mp hw⟩, hw2⟩ hne
    · have h1 : |Real.exp w.re - 1| ≤ ‖cexp w - 1‖ := by
        have := abs_norm_sub_norm_le (cexp w) 1
        rwa [Complex.norm_exp, norm_one] at this
      refine le_trans ?_ h1
      rcases le_or_gt 0 w.re with h | h
      · rw [abs_of_nonneg h] at hre; push Not at hre
        rw [abs_of_nonneg (by linarith [Real.add_one_le_exp w.re])]
        have := Real.add_one_le_exp w.re
        have := Real.exp_pos (-1)
        linarith
      · rw [abs_of_neg h] at hre; push Not at hre
        rw [abs_of_neg (by linarith [Real.exp_lt_exp.mpr (show w.re < -1 by linarith),
          Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)])]
        linarith [Real.exp_lt_exp.mpr (show w.re < -1 by linarith)]

/-- A holomorphic `G`, bounded on `|ℑξ| ≤ 5π/4`, `ℜξ ≥ R`, satisfies
`|G(x) − G(ξ)| ≤ Ψ |e^{x−ξ} − 1|` for real `x` and `|ℑξ| ≤ π` (the `t`-plane estimate
`|φ(t) − φ(ζ)| ≤ Ψ|t − ζ|` of Lemma 6.1). -/
theorem pole_sub_bound {G : ℂ → ℂ} {b R C : ℝ} (hbR : b < R)
    (hG : DifferentiableOn ℂ G {ξ | b < ξ.re})
    (hC : ∀ ξ : ℂ, |ξ.im| ≤ 5 * π / 4 → R ≤ ξ.re → ‖G ξ‖ ≤ C) :
    ∃ Ψ : ℝ, 0 ≤ Ψ ∧ ∀ x : ℝ, R + 1 ≤ x → ∀ ξ : ℂ, |ξ.im| ≤ π → R + 1 ≤ ξ.re →
      ‖G x - G ξ‖ ≤ Ψ * ‖cexp (x - ξ) - 1‖ := by
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_norm_cexp_sub_one
  set C' := max C 0
  refine ⟨max (8 * C') (2 * C' / c₀), by positivity, fun x hx ξ hξ hξr => ?_⟩
  set Ω : Set ℂ := {c : ℂ | c.im ≤ π} ∩ {c : ℂ | -π ≤ c.im} ∩ {c : ℂ | R + 1 ≤ c.re}
  have hΩ : Convex ℝ Ω := Convex.inter (Convex.inter (convex_halfSpace_im_le π)
    (convex_halfSpace_im_ge (-π))) (convex_halfSpace_re_ge (R + 1))
  have hxΩ : (x : ℂ) ∈ Ω := ⟨⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩, by simpa using hx⟩
  have hξΩ : ξ ∈ Ω := ⟨⟨(abs_le.mp hξ).2, (abs_le.mp hξ).1⟩, hξr⟩
  have hπ := Real.pi_pos
  have hderiv : ∀ c ∈ Ω, ‖deriv G c‖ ≤ C' / (1 / 4) := by
    intro c hc
    have hc1 : c.im ≤ π := hc.1.1
    have hc2 : -π ≤ c.im := hc.1.2
    have hc3 : R + 1 ≤ c.re := hc.2
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ?_ fun z hz => ?_
    · refine DifferentiableOn.diffContOnCl ?_
      refine hG.mono ?_
      rw [closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      intro z hz
      have h1 := Complex.abs_re_le_norm (z - c)
      rw [← dist_eq_norm] at h1
      have h2 : dist z c ≤ 1 / 4 := hz
      show b < z.re
      have : c.re - z.re ≤ 1 / 4 := by
        have := abs_le.mp (h1.trans h2); simp only [sub_re] at this; linarith
      linarith
    · have h1 := Complex.abs_re_le_norm (z - c)
      have h2 := Complex.abs_im_le_norm (z - c)
      rw [mem_sphere_iff_norm] at hz
      rw [hz] at h1 h2
      simp only [sub_re, sub_im] at h1 h2
      refine (hC z ?_ ?_).trans (le_max_left _ _)
      · rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith [Real.pi_gt_three]
      · linarith [(abs_le.mp h1).1]
  have hdiff : ∀ c ∈ Ω, DifferentiableAt ℂ G c := by
    intro c hc
    have hc3 : R + 1 ≤ c.re := hc.2
    exact hG.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show b < c.re by linarith))
  have hw : |(((x : ℂ) - ξ)).im| ≤ π := by simpa using hξ
  by_cases hsmall : ‖(x : ℂ) - ξ‖ ≤ 1 / 2
  · have h1 := hΩ.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hξΩ hxΩ
    have h2 : ‖(x : ℂ) - ξ‖ / 2 ≤ ‖cexp ((x : ℂ) - ξ) - 1‖ := by
      have := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ) - ξ) (by linarith)
      have h3 : ‖(x : ℂ) - ξ‖ - ‖cexp ((x : ℂ) - ξ) - 1 - ((x : ℂ) - ξ)‖ ≤
          ‖cexp ((x : ℂ) - ξ) - 1‖ := by
        have := norm_sub_norm_le ((x : ℂ) - ξ) (-(cexp ((x : ℂ) - ξ) - 1 - ((x : ℂ) - ξ)))
        rw [norm_neg] at this
        calc _ ≤ ‖(x : ℂ) - ξ - -(cexp ((x : ℂ) - ξ) - 1 - ((x : ℂ) - ξ))‖ := this
          _ = _ := by congr 1; ring
      nlinarith [norm_nonneg ((x : ℂ) - ξ)]
    calc ‖G x - G ξ‖ ≤ C' / (1 / 4) * ‖(x : ℂ) - ξ‖ := h1
      _ ≤ 8 * C' * ‖cexp ((x : ℂ) - ξ) - 1‖ := by
          have hC' : 0 ≤ C' := le_max_right _ _
          rw [show C' / (1 / 4) = 4 * C' by ring]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · push Not at hsmall
    have h1 := hc₀le _ hw hsmall.le
    have hb1 : ‖G x - G ξ‖ ≤ 2 * C' := by
      have := norm_sub_le (G x) (G ξ)
      have hx' := (hC x (by simp; linarith) (by simp; linarith)).trans (le_max_left C 0)
      have hξ' := (hC ξ (by linarith [abs_le.mp hξ]) (by linarith)).trans (le_max_left C 0)
      linarith
    calc ‖G x - G ξ‖ ≤ 2 * C' := hb1
      _ ≤ 2 * C' / c₀ * ‖cexp ((x : ℂ) - ξ) - 1‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-! ### Growth estimates -/

/-- `(c/ρ)^n ρ^a ≤ e^{−ρ}` for `|n − ρ| ≤ B`, `ρ` large. -/
theorem superexp_le (c a B : ℝ) (hc : 0 < c) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ B →
      (c / ρ) ^ n * ρ ^ a ≤ Real.exp (-ρ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos).eventually
    (gt_mem_nhds (show (0 : ℝ) < Real.exp (-2 * |B|) from Real.exp_pos _))
  obtain ⟨ρ₁, hρ₁⟩ := eventually_atTop.mp ht
  refine ⟨max (max ρ₁ (c * Real.exp 2)) 1, by positivity, fun ρ hρ n hn => ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_max_right _ _) hρ
  have hρ0 : 0 < ρ := by linarith
  have hρc : c * Real.exp 2 ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hρ
  have hq : c / ρ ≤ Real.exp (-2) := by
    rw [div_le_iff₀ hρ0, Real.exp_neg]
    have := Real.exp_pos 2
    rw [inv_mul_eq_div, le_div_iff₀ this]; linarith
  have hq0 : 0 ≤ c / ρ := by positivity
  have h1 : (c / ρ) ^ n ≤ Real.exp (-2 * (ρ - |B|)) := by
    calc (c / ρ) ^ n ≤ Real.exp (-2) ^ n := pow_le_pow_left₀ hq0 hq n
      _ = Real.exp (-2 * n) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have := (abs_le.mp hn).1; have := neg_abs_le B; nlinarith [le_abs_self B])
  have h2 := hρ₁ ρ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hρ)
  rw [neg_one_mul] at h2
  calc (c / ρ) ^ n * ρ ^ a ≤ Real.exp (-2 * (ρ - |B|)) * ρ ^ a :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (-ρ) * (ρ ^ a * Real.exp (-ρ) * Real.exp (2 * |B|)) := by
        rw [show -2 * (ρ - |B|) = -ρ + -ρ + 2 * |B| by ring, Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (-ρ) * (Real.exp (-2 * |B|) * Real.exp (2 * |B|)) := by gcongr
    _ = Real.exp (-ρ) := by rw [← Real.exp_add]; simp

/-- `Γ(ρ + α)ρ^{−ρ−α} = O(e^{−ρ}ρ^{−1/2})`, uniformly for `|α| ≤ A`. -/
theorem gamma_rpow_le (A : ℝ) : ∃ K ρ₀ : ℝ, 0 ≤ K ∧ A + 1 ≤ ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ →
    ∀ α : ℝ, |α| ≤ A → Real.Gamma (ρ + α) * ρ ^ (-(ρ + α)) ≤ K * Real.exp (-ρ) / Real.sqrt ρ := by
  obtain ⟨K, ρ₀, hK, hρ₀, h⟩ := gMom_zero_le_sqrt A
  refine ⟨K, ρ₀, hK, hρ₀, fun ρ hρ α hα => ?_⟩
  have hρ0 : 0 < ρ := by have := abs_nonneg α; linarith
  have hs : 0 < ρ + α := by have := neg_abs_le α; linarith
  have e : gMom ρ α 0 = Real.Gamma (ρ + α) * ρ ^ (-(ρ + α)) := by
    unfold gMom; simp only [pow_zero, mul_one]
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hρ0
    rw [show (fun u : ℝ => Real.exp (-(ρ * u)) * u ^ (ρ + α - 1)) =
      fun u => u ^ (ρ + α - 1) * Real.exp (-(ρ * u)) by funext u; ring, this,
      one_div, Real.inv_rpow hρ0.le, Real.rpow_neg hρ0.le]
    ring
  rw [← e]; exact h ρ hρ α hα

/-- On the left side the powers `e^{jζ}`, `j ≥ 1`, integrate to zero against the kernel:
`∮ t^j z/(t − z) dt/t = 0` around `|t| < |z|`. -/
theorem integral_pow_cauchyK_left {ζ₀ : ℂ} {x : ℝ} (hx : x < ζ₀.re) (θ : ℝ) {j : ℕ}
    (hj : 1 ≤ j) :
    ∫ y in θ..θ + 2 * π, cexp (x + y * I) ^ j * cauchyK ζ₀ (x + y * I) = 0 := by
  set z := cexp ζ₀
  have hne : ∀ y : ℝ, cexp ((x : ℂ) + y * I) - z ≠ 0 := by
    intro y h
    have h1 := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_exp, Complex.norm_exp] at h1
    simp at h1; linarith
  have hid : ∀ y : ℝ, cexp ((x : ℂ) + y * I) ^ j * cauchyK ζ₀ (x + y * I) =
      z ^ j * cauchyK ζ₀ (x + y * I) +
        z * ∑ i ∈ range j, cexp ((x : ℂ) + y * I) ^ i * z ^ (j - 1 - i) := by
    intro y
    set t := cexp ((x : ℂ) + y * I)
    have hg := geom_sum₂_mul t z j
    have ht : t - z ≠ 0 := hne y
    have hK : cauchyK ζ₀ (x + y * I) = z / (t - z) := rfl
    rw [hK, show t ^ j = z ^ j + (∑ i ∈ range j, t ^ i * z ^ (j - 1 - i)) * (t - z) by
      linear_combination -hg]
    field_simp
  simp_rw [hid]
  have hc : Continuous fun y : ℝ => cauchyK ζ₀ (x + y * I) :=
    continuous_const.div (by fun_prop) hne
  rw [intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cauchyK_left hx θ,
    intervalIntegral.integral_finsetSum fun i _ => by apply Continuous.intervalIntegrable; fun_prop]
  simp_rw [intervalIntegral.integral_mul_const, integral_cexp_pow_period]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 k, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by simp]
  simp only [↓reduceIte, zero_add, Nat.add_sub_cancel, Nat.sub_zero]
  rw [show z ^ (k + 1) = z * z ^ k by ring]
  ring

/-! ### The representation of the remainder (Olde Daalhuis–Olver 1994, (3.9)) -/

/-- The remainder `v(ζ) − ∑_{k<n} Aₖ e^{−kζ}`. -/
noncomputable def stripRem (v : ℂ → ℂ) (A : ℕ → ℂ) (n : ℕ) (ζ : ℂ) : ℂ :=
  v ζ - ∑ k ∈ range n, A k * (cexp ζ)⁻¹ ^ k

theorem cauchyK_bottom {ρ φ θ : ℝ} (hρ : 0 < ρ) (hφ : |φ| < π) (x : ℝ) :
    cauchyK (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) (x + θ * I) =
      -cexp (polarW ρ φ) / ((Real.exp x : ℂ) + cexp (polarW ρ φ)) := by
  have hne := exp_add_cexp_polarW_ne hρ hφ x
  have hθ : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp ((x : ℂ) + θ * I) = Real.exp x * cexp (θ * I) := by
    rw [Complex.exp_add, ofReal_exp]
  have e2 : cexp (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) = -(cexp (polarW ρ φ) * cexp (θ * I)) := by
    rw [show polarW ρ φ + ((θ + π : ℝ) : ℂ) * I = polarW ρ φ + θ * I + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [cauchyK, e1, e2]
  rw [show (Real.exp x : ℂ) * cexp (θ * I) - -(cexp (polarW ρ φ) * cexp (θ * I)) =
    ((Real.exp x : ℂ) + cexp (polarW ρ φ)) * cexp (θ * I) by ring]
  field_simp

theorem differentiableOn_stripRem {v : ℂ → ℂ} {b : ℝ} (hv : DifferentiableOn ℂ v {ζ | b < ζ.re})
    (A : ℕ → ℂ) (n : ℕ) : DifferentiableOn ℂ (stripRem v A n) {ζ | b < ζ.re} := by
  refine hv.sub (DifferentiableOn.fun_sum fun k _ => ?_)
  exact (differentiableOn_const _).mul ((Complex.differentiable_exp.differentiableOn.inv
    fun ζ _ => Complex.exp_ne_zero ζ).pow k)

theorem stripRem_add_two_pi_I (v : ℂ → ℂ) (A : ℕ → ℂ) (n : ℕ) (ζ : ℂ) :
    stripRem v A n (ζ + 2 * π * I) - stripRem v A n ζ = v (ζ + 2 * π * I) - v ζ := by
  simp only [stripRem, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; ring

/-- **The representation (3.9)** of Olde Daalhuis–Olver (1994) in the logarithmic variable: for
`ζ₀ = W + i(θ + π)`, `W = ln ρ + iφ`, `|φ| < π`, the remainder after `n` terms is
`(−1)ⁿ e^{−nW}/(2πi) (L e^W ∫_{R₀}^∞ e^{(n+κ)x − e^x} u(x)/(e^x + e^W) dx − i e^{−inθ} ∮)`,
the last integral over the left side `ℜζ = R₀` of the strip. -/
theorem stripRem_repr {v u : ℂ → ℂ} {A : ℕ → ℂ} {b θ R₀ : ℝ} {κ L : ℂ}
    (hv : DifferentiableOn ℂ v {ζ | b < ζ.re}) (hbR : b < R₀)
    (hA : ∀ K : ℕ, ∃ C R : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R ≤ ζ.re →
      ‖v ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k‖ ≤ C * Real.exp (-(K * ζ.re)))
    (hjump : ∀ x : ℝ, b < x → v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I) = L * gexp κ x * u x)
    (huc : ContinuousOn u {ζ | b < ζ.re}) {Cu : ℝ} (hCu : ∀ x : ℝ, R₀ ≤ x → ‖u x‖ ≤ Cu)
    (n : ℕ) (hn : 0 < ((n : ℂ) + κ).re) {ρ φ : ℝ} (hρ : Real.exp R₀ < ρ) (hφ : |φ| < π) :
    stripRem v A n (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) =
      (-1) ^ n * cexp (-(n * polarW ρ φ)) / (2 * π * I) *
        (L * cexp (polarW ρ φ) * (∫ x in Ioi R₀, gexp (n + κ) x * u x /
          ((Real.exp x : ℂ) + cexp (polarW ρ φ))) -
          I * cexp (-(n * (θ * I))) * ∫ y in θ..θ + 2 * π, v (R₀ + y * I) * cexp (n * (R₀ + y * I)) *
            cauchyK (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) (R₀ + y * I)) := by
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans hρ
  set W := polarW ρ φ
  set ζ₀ := W + ((θ + π : ℝ) : ℂ) * I
  have hre : ζ₀.re = Real.log ρ := by simp [ζ₀, W, polarW]
  have him : ζ₀.im = φ + θ + π := by simp [ζ₀, W, polarW]; ring
  have h1 : R₀ < ζ₀.re := by rw [hre]; exact (Real.lt_log_iff_exp_lt hρ0).mpr hρ
  have h2 : θ < ζ₀.im := by rw [him]; linarith [(abs_lt.mp hφ).1]
  have h3 : ζ₀.im < θ + 2 * π := by rw [him]; linarith [(abs_lt.mp hφ).2]
  set g : ℂ → ℂ := fun ζ => stripRem v A n ζ * cexp (n * ζ)
  have hg : DifferentiableOn ℂ g {ζ | b < ζ.re} :=
    (differentiableOn_stripRem hv A n).mul (Complex.differentiable_exp.comp
      (differentiable_id.const_mul _)).differentiableOn
  have hbd : ∃ M R₁ : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R₁ ≤ ζ.re → ‖g ζ‖ ≤ M := by
    obtain ⟨C, R, hC⟩ := hA n
    refine ⟨C, R, fun ζ h1 h2 h3 => ?_⟩
    have := hC ζ h1 h2 h3
    simp only [g, norm_mul, Complex.norm_exp]
    have hr : (n * ζ).re = n * ζ.re := by simp
    rw [hr]
    calc ‖stripRem v A n ζ‖ * Real.exp (n * ζ.re) ≤ C * Real.exp (-(n * ζ.re)) *
          Real.exp (n * ζ.re) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
  have hD : ∀ x : ℝ, (Real.exp x : ℂ) + cexp W ≠ 0 := exp_add_cexp_polarW_ne hρ0 hφ
  -- the jump of `g`, times the kernel
  have hjg : ∀ x : ℝ, b < x → (g (x + (θ + 2 * π : ℝ) * I) - g (x + θ * I)) *
      cauchyK ζ₀ (x + θ * I) = -(L * cexp W * cexp (n * (θ * I))) *
        (gexp (n + κ) x * u x / ((Real.exp x : ℂ) + cexp W)) := by
    intro x hx
    have htop : (x : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I = (x + θ * I) + 2 * π * I := by push_cast; ring
    have hexp : cexp (n * ((x : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I)) = cexp (n * (x + θ * I)) := by
      rw [htop, mul_add, Complex.exp_add, show (n : ℂ) * (2 * π * I) = n * (2 * π * I) from rfl,
        Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hrem := stripRem_add_two_pi_I v A n ((x : ℂ) + θ * I)
    rw [← htop] at hrem
    simp only [g]
    rw [hexp, ← sub_mul, hrem, hjump x hx, cauchyK_bottom hρ0 hφ x]
    have hge : gexp (n + κ) x = cexp (n * x) * gexp κ x := by
      simp only [gexp]; rw [← Complex.exp_add]; congr 1; ring
    rw [hge, show cexp (n * ((x : ℂ) + θ * I)) = cexp (n * x) * cexp (n * (θ * I)) by
      rw [← Complex.exp_add]; congr 1; ring]
    field_simp [hD x]
    ring
  have hint : IntegrableOn (fun x : ℝ => (g (x + (θ + 2 * π : ℝ) * I) - g (x + θ * I)) *
      cauchyK ζ₀ (x + θ * I)) (Ioi R₀) := by
    have hF : IntegrableOn (fun x : ℝ => gexp (n + κ) x * u x / ((Real.exp x : ℂ) + cexp W))
        (Ioi R₀) := by
      refine Integrable.mono' (((integrable_gexp_div hn hρ0 hφ).norm.const_mul (max Cu 0)).integrableOn)
        ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ContinuousOn.div ((continuous_gexp _).continuousOn.mul
          (huc.comp continuous_ofReal.continuousOn fun x hx => ?_))
          (by fun_prop : Continuous fun x : ℝ => (Real.exp x : ℂ) + cexp W).continuousOn
          fun x _ => hD x
        show b < (x : ℂ).re; simp only [ofReal_re]; exact hbR.trans hx
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        rw [mul_div_right_comm, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hCu x (le_of_lt hx)).trans (le_max_left _ _))
          (norm_nonneg _)
    have hF' : IntegrableOn (fun x : ℝ => -(L * cexp W * cexp (n * (θ * I))) *
        (gexp (n + κ) x * u x / ((Real.exp x : ℂ) + cexp W))) (Ioi R₀) :=
      hF.const_mul _
    exact hF'.congr_fun (fun x hx => (hjg x (hbR.trans hx)).symm) measurableSet_Ioi
  have hcauchy := halfstrip_cauchy hg hbR h1 h2 h3 hbd hint
  -- the left side: the polynomial part drops out
  have hleft : ∫ y in θ..θ + 2 * π, g (R₀ + y * I) * cauchyK ζ₀ (R₀ + y * I) =
      ∫ y in θ..θ + 2 * π, v (R₀ + y * I) * cexp (n * (R₀ + y * I)) * cauchyK ζ₀ (R₀ + y * I) := by
    have hKc : Continuous fun y : ℝ => cauchyK ζ₀ (R₀ + y * I) := by
      refine continuous_const.div (by fun_prop) fun y h => ?_
      have h' := congrArg norm (sub_eq_zero.mp h)
      rw [Complex.norm_exp, Complex.norm_exp] at h'
      simp at h'; linarith
    have hvc : ContinuousOn (fun y : ℝ => v (R₀ + y * I)) (uIcc θ (θ + 2 * π)) :=
      hv.continuousOn.comp (by fun_prop : Continuous fun y : ℝ => (R₀ : ℂ) + y * I).continuousOn
        fun y _ => show b < _ by simp; exact hbR
    have hpt : ∀ y : ℝ, g (R₀ + y * I) * cauchyK ζ₀ (R₀ + y * I) =
        v (R₀ + y * I) * cexp (n * (R₀ + y * I)) * cauchyK ζ₀ (R₀ + y * I) -
          ∑ k ∈ range n, A k * (cexp (R₀ + y * I) ^ (n - k) * cauchyK ζ₀ (R₀ + y * I)) := by
      intro y
      simp only [g, stripRem, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := (Finset.mem_range.mp hk).le
      have h0 : cexp ((R₀ : ℂ) + y * I) ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      rw [Complex.exp_natCast_mul, ← pow_sub_mul_pow (cexp ((R₀ : ℂ) + y * I)) hk', inv_pow]
      field_simp
    simp_rw [hpt]
    have hI1 : IntervalIntegrable (fun y : ℝ => v (R₀ + y * I) * cexp (n * (R₀ + y * I)) *
        cauchyK ζ₀ (R₀ + y * I)) volume θ (θ + 2 * π) := by
      apply ContinuousOn.intervalIntegrable
      exact (hvc.mul (by fun_prop : Continuous fun y : ℝ =>
        cexp (n * ((R₀ : ℂ) + y * I))).continuousOn).mul hKc.continuousOn
    have hI2 : IntervalIntegrable (fun y : ℝ => ∑ k ∈ range n, A k *
        (cexp (R₀ + y * I) ^ (n - k) * cauchyK ζ₀ (R₀ + y * I))) volume θ (θ + 2 * π) := by
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun k _ => continuous_const.mul
        ((by fun_prop : Continuous fun y : ℝ => cexp ((R₀ : ℂ) + y * I) ^ (n - k)).mul hKc)
    rw [intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_finsetSum fun k _ => by
        apply Continuous.intervalIntegrable; exact continuous_const.mul
          ((by fun_prop : Continuous fun y : ℝ => cexp ((R₀ : ℂ) + y * I) ^ (n - k)).mul hKc)]
    rw [Finset.sum_eq_zero fun k hk => by
      rw [intervalIntegral.integral_const_mul, integral_pow_cauchyK_left h1 θ
        (by have := Finset.mem_range.mp hk; omega), mul_zero], sub_zero]
  rw [hleft, setIntegral_congr_fun measurableSet_Ioi (fun x hx => hjg x (hbR.trans hx)),
    integral_const_mul] at hcauchy
  -- solve for the remainder
  have hζ₀ : cexp (n * ζ₀) = (-1) ^ n * cexp (n * W) * cexp (n * (θ * I)) := by
    rw [show (n : ℂ) * ζ₀ = n * W + n * (θ * I) + n * (π * I) by simp only [ζ₀]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul _ (π * I), Complex.exp_pi_mul_I]
    ring
  have hg0 : g ζ₀ = stripRem v A n ζ₀ * cexp (n * ζ₀) := rfl
  rw [hg0, hζ₀] at hcauchy
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hEn0 : cexp (n * W) ≠ 0 := Complex.exp_ne_zero _
  have hEθ0 : cexp (n * (θ * I)) ≠ 0 := Complex.exp_ne_zero _
  have hm0 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  set Iu := ∫ x in Ioi R₀, gexp (n + κ) x * u x / ((Real.exp x : ℂ) + cexp W)
  set Lf := ∫ y in θ..θ + 2 * π, v (R₀ + y * I) * cexp (n * (R₀ + y * I)) * cauchyK ζ₀ (R₀ + y * I)
  rw [Complex.exp_neg, Complex.exp_neg]
  rw [div_mul_eq_mul_div, eq_div_iff hπ]
  have e : stripRem v A n ζ₀ * (2 * π * I) * ((-1) ^ n * cexp (n * W) * cexp (n * (θ * I))) =
      L * cexp W * cexp (n * (θ * I)) * Iu - I * Lf := by
    linear_combination hcauchy
  field_simp
  rw [show cexp (n * (θ * I)) = cexp (I * n * θ) by ring_nf] at e
  linear_combination ((-1) ^ n) * e -
    (stripRem v A n ζ₀ * (2 * π * I) * cexp (n * W) * cexp (I * n * θ)) * hsq

/-! ### The re-expansion (Olde Daalhuis–Olver 1994, (2.14)) -/

/-- The algebra of the re-expansion: substituting the terminant integrals into (3.9). -/
theorem reexp_algebra (W κ L Gξ E2 Lf eθ Fq Tq rem : ℂ) (n m : ℕ) (B F T : ℕ → ℂ)
    (hrem : rem = (-1) ^ n * cexp (-(n * W)) / (2 * π * I) *
      (L * cexp W * (∑ j ∈ range m, B j * (2 * π * cexp (((n : ℂ) + κ - j - 1) * W) *
        cexp (cexp W) * F j - T j) + Gξ * (2 * π * cexp (((n : ℂ) + κ - m - 1) * W) *
          cexp (cexp W) * Fq - Tq) + E2) - I * eθ * Lf)) :
    rem / ((-1) ^ (n + 1) * I * cexp (κ * W) * cexp (cexp W)) -
        L * ∑ j ∈ range m, B j * cexp (-(j * W)) * F j =
      L * Gξ * cexp (-(m * W)) * Fq + cexp (-((n + κ) * W)) * cexp (-cexp W) / (2 * π) *
        (L * cexp W * (-(∑ j ∈ range m, B j * T j) - Gξ * Tq + E2) - I * eθ * Lf) := by
  set E := cexp W
  set a := cexp (κ * W)
  set X := cexp (cexp W)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hX : X ≠ 0 := Complex.exp_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : ∀ j : ℕ, cexp (((n : ℂ) + κ - j - 1) * W) = a * E ^ n / E ^ (j + 1) := by
    intro j
    rw [show ((n : ℂ) + κ - j - 1) * W = κ * W + n * W - (j + 1 : ℕ) * W by push_cast; ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul]
  have e2 : ∀ j : ℕ, cexp (-(j * W)) = 1 / E ^ j := by
    intro j; rw [Complex.exp_neg, Complex.exp_natCast_mul, one_div]
  have e3 : cexp (-(n * W)) = 1 / E ^ n := e2 n
  have e4 : cexp (-((n + κ) * W)) = 1 / (E ^ n * a) := by
    rw [show -((n + κ) * W) = -(n * W + κ * W) by ring, Complex.exp_neg, Complex.exp_add,
      Complex.exp_natCast_mul, one_div]
  have e5 : cexp (-cexp W) = 1 / X := by rw [Complex.exp_neg, one_div]
  have hsum : ∑ j ∈ range m, B j * (2 * π * cexp (((n : ℂ) + κ - j - 1) * W) * X * F j - T j) =
      2 * π * a * E ^ n * X / E * (∑ j ∈ range m, B j * cexp (-(j * W)) * F j) -
        ∑ j ∈ range m, B j * T j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e1, e2]
    field_simp
    ring
  rw [hrem, hsum, e1 m, e2 m, e3, e4, e5]
  set S1 := ∑ j ∈ range m, B j * cexp (-(j * W)) * F j
  set S2 := ∑ j ∈ range m, B j * T j
  simp only [pow_succ]
  field_simp
  rw [show (I : ℂ) ^ 2 = -1 from I_sq]
  ring

/-- **The re-expansion bound** (Olde Daalhuis–Olver 1994, Theorem 2.2 in `|ph z| < π`, from the
representation (3.9)): if `v ∼ ∑ Aₖ e^{−kζ}` on the strip `θ ≤ ℑζ ≤ θ + 2π` and jumps across it
by `L e^{κx − e^x} u(x)` with `u ∼ ∑ Bⱼ e^{−jξ}`, then with `W = ln ρ + iφ`, `|n − ρ|` bounded,
`(v − ∑_{k<n} Aₖ e^{−kζ})/((−1)^{n+1} i e^{κW} e^{e^W}) = L ∑_{j<m} Bⱼ e^{−jW} F_{n+κ−j}(W)
+ O(e^{−ρ}|e^{−e^W}| ρ^{−m})` at `ζ = W + i(θ + π)`, uniformly in `|φ| < π`. -/
theorem reexp_bound {v u : ℂ → ℂ} {A B : ℕ → ℂ} {b θ : ℝ} {κ L : ℂ}
    (hv : DifferentiableOn ℂ v {ζ | b < ζ.re})
    (hA : ∀ K : ℕ, ∃ C R : ℝ, ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ θ + 2 * π → R ≤ ζ.re →
      ‖v ζ - ∑ k ∈ range K, A k * (cexp ζ)⁻¹ ^ k‖ ≤ C * Real.exp (-(K * ζ.re)))
    (hu : DifferentiableOn ℂ u {ζ | b < ζ.re})
    (hB : ∀ m : ℕ, ∃ C R : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ 5 * π / 4 → R ≤ ξ.re →
      ‖u ξ - ∑ j ∈ range m, B j * cexp (-(j * ξ))‖ ≤ C * Real.exp (-(m * ξ.re)))
    (hjump : ∀ x : ℝ, b < x → v (x + (θ + 2 * π : ℝ) * I) - v (x + θ * I) = L * gexp κ x * u x)
    (m : ℕ) (Bn : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, |φ| < π →
      ‖stripRem v A n (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) /
          ((-1) ^ (n + 1) * I * cexp (κ * polarW ρ φ) * cexp (cexp (polarW ρ φ))) -
        L * ∑ j ∈ range m, B j * cexp (-(j * polarW ρ φ)) * terminant (n + κ - j) (polarW ρ φ)‖ ≤
      C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m := by
  obtain ⟨Cm, Rm, hCm⟩ := hB m
  set Cm' := max Cm 0
  set G : ℂ → ℂ := fun ξ => cexp (m * ξ) * (u ξ - ∑ j ∈ range m, B j * cexp (-(j * ξ)))
  have hGd : DifferentiableOn ℂ G {ζ | b < ζ.re} := by
    refine (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn.mul
      (hu.sub (DifferentiableOn.fun_sum fun j _ => ?_))
    exact (differentiableOn_const _).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul _).neg).differentiableOn
  set R := max Rm (b + 1)
  have hbR : b < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hGb : ∀ ξ : ℂ, |ξ.im| ≤ 5 * π / 4 → R ≤ ξ.re → ‖G ξ‖ ≤ Cm' := by
    intro ξ h1 h2
    have := hCm ξ h1 (le_trans (le_max_left _ _) h2)
    simp only [G, norm_mul, Complex.norm_exp]
    have hr : ((m : ℂ) * ξ).re = m * ξ.re := by simp
    rw [hr]
    calc Real.exp (m * ξ.re) * ‖u ξ - ∑ j ∈ range m, B j * cexp (-(j * ξ))‖ ≤
          Real.exp (m * ξ.re) * (Cm * Real.exp (-(m * ξ.re))) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Cm := by rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ Cm' := le_max_left _ _
  obtain ⟨Ψ, hΨ0, hΨ⟩ := pole_sub_bound hbR hGd hGb
  set R₀ := R + 1
  have hbR₀ : b < R₀ := by linarith
  have hu_eq : ∀ x : ℝ, u x = ∑ j ∈ range m, B j * cexp (-(j * (x : ℂ))) +
      cexp (-(m * (x : ℂ))) * G x := by
    intro x
    simp only [G]
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    ring
  set Cu := ∑ j ∈ range m, ‖B j‖ * Real.exp (j * |R₀|) + Real.exp (m * |R₀|) * Cm'
  have hCu : ∀ x : ℝ, R₀ ≤ x → ‖u x‖ ≤ Cu := by
    intro x hx
    have hexp : ∀ j : ℕ, ‖cexp (-(j * (x : ℂ)))‖ ≤ Real.exp (j * |R₀|) := by
      intro j
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (-((j : ℂ) * x)).re = -(j * x) := by simp
      rw [this]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [neg_abs_le R₀]
    rw [hu_eq x]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hexp j) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (hexp m) (hGb x (by simp; positivity) (by simp; linarith))
        (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨Mv, hMv⟩ := (isCompact_uIcc (a := θ) (b := θ + 2 * π)).exists_bound_of_continuousOn
    (hv.continuousOn.comp (by fun_prop : Continuous fun y : ℝ => (R₀ : ℂ) + y * I).continuousOn
      fun y _ => show b < _ by simp; linarith)
  set Mv' := max Mv 0
  set A' := |Bn| + ‖κ‖ + m + 1
  obtain ⟨CF, ρF, hCF0, hρF, hF⟩ := terminant_uniform A'
  obtain ⟨KG, ρG, hKG0, hρG, hΓ⟩ := gamma_rpow_le A'
  set c := Real.exp R₀
  obtain ⟨ρS, hρS0, hS⟩ := superexp_le c (m - κ.re) Bn (Real.exp_pos _)
  set C := ‖L‖ * Cm' * CF + Real.exp (π * |κ.im|) / (2 * π) *
    (‖L‖ * (∑ j ∈ range m, ‖B j‖ * (2 * Real.exp ((κ.re - j) * R₀)) +
      Cm' * (2 * Real.exp ((κ.re - m) * R₀)) + Ψ * KG) + 4 * π * Mv')
  refine ⟨C, max (max (max ρF ρG) (max ρS (2 * c))) (max (Real.exp (R₀ + 1)) (A' + 1)),
    by positivity, fun ρ hρ n hn φ hφ => ?_⟩
  -- size of `ρ`
  have hρF' : ρF ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hρ)
  have hρG' : ρG ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hρ)
  have hρS' : ρS ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hρ)
  have h2c : 2 * c ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hρ)
  have hexpR : Real.exp (R₀ + 1) ≤ ρ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hρ)
  have hA1 : A' + 1 ≤ ρ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hρ)
  have hc0 : 0 < c := Real.exp_pos _
  have hρ0 : 0 < ρ := by linarith
  have hcρ : c < ρ := by linarith
  have hlog : R₀ + 1 ≤ Real.log ρ := (Real.le_log_iff_exp_le hρ0).mpr hexpR
  have hκ : |κ.re| ≤ ‖κ‖ := Complex.abs_re_le_norm κ
  have hn' : ρ - |Bn| ≤ n := by have := (abs_le.mp hn).1; linarith [le_abs_self Bn]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hre_p : ∀ j : ℕ, j ≤ m → 1 ≤ ((n : ℂ) + κ - j).re := by
    intro j hj
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    simp only [sub_re, add_re, natCast_re]
    simp only [A'] at hA1
    linarith [neg_abs_le κ.re]
  set W := polarW ρ φ
  have hW : cexp W = ρ * cexp (φ * I) := cexp_polarW hρ0 φ
  have hWn : ‖cexp W‖ = ρ := by
    rw [hW, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hρ0.le]
  -- the point `ξ₁` with `e^{ξ₁} = −e^W`, `|ℑξ₁| ≤ π`
  set ξ₁ : ℂ := if 0 ≤ φ then W - π * I else W + π * I
  have hξim : |ξ₁.im| ≤ π := by
    simp only [ξ₁]; split_ifs with h
    · simp [W, polarW_im]; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hφ).2]
    · simp [W, polarW_im]; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hφ).1]
  have hξre : ξ₁.re = Real.log ρ := by
    simp only [ξ₁]; split_ifs <;> simp [W, polarW]
  have hξexp : cexp ξ₁ = -cexp W := by
    simp only [ξ₁]; split_ifs
    · rw [Complex.exp_sub, Complex.exp_pi_mul_I]; field_simp
    · rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hDne : ∀ x : ℝ, (Real.exp x : ℂ) + cexp W ≠ 0 := exp_add_cexp_polarW_ne hρ0 hφ
  have hDn : ∀ x : ℝ, ‖(Real.exp x : ℂ) + cexp W‖ = ρ * ‖cexp ((x : ℂ) - ξ₁) - 1‖ := by
    intro x
    have : (Real.exp x : ℂ) + cexp W = cexp ξ₁ * (cexp ((x : ℂ) - ξ₁) - 1) := by
      rw [mul_sub, ← Complex.exp_add, add_sub_cancel, hξexp, ofReal_exp]; ring
    rw [this, norm_mul, hξexp, norm_neg, hWn]
  -- the representation (3.9)
  have hn0 : 0 < ((n : ℂ) + κ).re := by
    have := hre_p 0 (Nat.zero_le _); simp at this ⊢; linarith
  have hrep := stripRem_repr (A := A) hv hbR₀ hA hjump hu.continuousOn hCu n hn0
    (show Real.exp R₀ < ρ from hcρ) hφ
  set D : ℝ → ℂ := fun x => (Real.exp x : ℂ) + cexp W
  set Ip : ℂ → ℂ := fun p => ∫ x in Ioi R₀, gexp p x / D x
  set Tp : ℂ → ℂ := fun p => ∫ x in Iic R₀, gexp p x / D x
  have hIp : ∀ p : ℂ, 0 < p.re →
      Ip p = 2 * π * cexp ((p - 1) * W) * cexp (cexp W) * terminant p W - Tp p := by
    intro p hp
    rw [eq_sub_iff_add_eq, add_comm]
    simp only [Ip, Tp, D]
    rw [intervalIntegral.integral_Iic_add_Ioi (integrable_gexp_div hp hρ0 hφ).integrableOn
      (integrable_gexp_div hp hρ0 hφ).integrableOn]
    exact integral_gexp_div hp hρ0 hφ
  set q : ℂ := (n : ℂ) + κ - m
  have hq1 : 1 ≤ q.re := hre_p m le_rfl
  set E2 := ∫ x in Ioi R₀, gexp q x * (G x - G ξ₁) / D x
  have hgj : ∀ (x : ℝ) (j : ℕ), gexp ((n : ℂ) + κ) x * cexp (-(j * (x : ℂ))) =
      gexp ((n : ℂ) + κ - j) x := by
    intro x j; simp only [gexp]; rw [← Complex.exp_add]; congr 1; ring
  have hE2b : ∀ x ∈ Ioi R₀, ‖gexp q x * (G x - G ξ₁) / D x‖ ≤ Ψ / ρ * ‖gexp q x‖ := by
    intro x hx
    have hx' : R₀ < x := hx
    have h1 := hΨ x (le_of_lt hx') ξ₁ hξim (by rw [hξre]; exact hlog.trans' (by simp [R₀]))
    have hpos : 0 < ‖cexp ((x : ℂ) - ξ₁) - 1‖ := by
      rw [← mul_pos_iff_of_pos_left hρ0, ← hDn]; exact norm_pos_iff.mpr (hDne x)
    rw [mul_div_assoc, norm_mul, norm_div, hDn, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hρ0]
    nlinarith
  have hE2i : IntegrableOn (fun x : ℝ => gexp q x * (G x - G ξ₁) / D x) (Ioi R₀) := by
    refine Integrable.mono' (((integrable_gexp (by linarith : 0 < q.re)).norm.const_mul
      (Ψ / ρ)).integrableOn) ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall hE2b))
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div ((continuous_gexp q).continuousOn.mul
      ((hGd.continuousOn.comp continuous_ofReal.continuousOn fun x hx => ?_).sub
        continuousOn_const)) (by fun_prop : Continuous D).continuousOn fun x _ => hDne x
    show b < (x : ℂ).re; simp only [ofReal_re]; exact hbR₀.trans hx
  have hIpi : ∀ p : ℂ, 0 < p.re → IntegrableOn (fun x : ℝ => gexp p x / D x) (Ioi R₀) :=
    fun p hp => (integrable_gexp_div hp hρ0 hφ).integrableOn
  have hIu : ∫ x in Ioi R₀, gexp ((n : ℂ) + κ) x * u x / D x =
      ∑ j ∈ range m, B j * Ip ((n : ℂ) + κ - j) + G ξ₁ * Ip q + E2 := by
    have hpt : ∀ x : ℝ, gexp ((n : ℂ) + κ) x * u x / D x =
        ∑ j ∈ range m, B j * (gexp ((n : ℂ) + κ - j) x / D x) + G ξ₁ * (gexp q x / D x) +
          gexp q x * (G x - G ξ₁) / D x := by
      intro x
      rw [hu_eq x, mul_add, add_div]
      have h1 : gexp ((n : ℂ) + κ) x * (∑ j ∈ range m, B j * cexp (-(j * (x : ℂ)))) / D x =
          ∑ j ∈ range m, B j * (gexp ((n : ℂ) + κ - j) x / D x) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hgj x j]; ring
      have h2 : gexp ((n : ℂ) + κ) x * (cexp (-(m * (x : ℂ))) * G x) / D x =
          gexp q x * G x / D x := by rw [← mul_assoc, hgj x m]
      rw [h1, h2]; ring
    have hpj : ∀ j ∈ range m, 0 < ((n : ℂ) + κ - j).re := fun j hj =>
      lt_of_lt_of_le one_pos (hre_p j (Finset.mem_range.mp hj).le)
    have hi1 : IntegrableOn (fun x : ℝ => ∑ j ∈ range m, B j * (gexp ((n : ℂ) + κ - j) x / D x))
        (Ioi R₀) := integrable_finsetSum _ fun j hj => (hIpi _ (hpj j hj)).const_mul _
    have hi2 : IntegrableOn (fun x : ℝ => G ξ₁ * (gexp q x / D x)) (Ioi R₀) :=
      (hIpi q (by linarith)).const_mul _
    have hi12 : IntegrableOn (fun x : ℝ => ∑ j ∈ range m, B j * (gexp ((n : ℂ) + κ - j) x / D x) +
        G ξ₁ * (gexp q x / D x)) (Ioi R₀) := hi1.add hi2
    simp_rw [hpt]
    rw [integral_add hi12 hE2i, integral_add hi1 hi2,
      integral_finsetSum _ fun j hj => (hIpi _ (hpj j hj)).const_mul _, integral_const_mul]
    congr 2
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  set Lf := ∫ y in θ..θ + 2 * π, v (R₀ + y * I) * cexp (n * (R₀ + y * I)) *
    cauchyK (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) (R₀ + y * I)
  set eθ := cexp (-(n * (θ * I)))
  have hrem : stripRem v A n (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) =
      (-1) ^ n * cexp (-(n * W)) / (2 * π * I) *
        (L * cexp W * (∑ j ∈ range m, B j * (2 * π * cexp (((n : ℂ) + κ - j - 1) * W) *
          cexp (cexp W) * terminant ((n : ℂ) + κ - j) W - Tp ((n : ℂ) + κ - j)) +
          G ξ₁ * (2 * π * cexp (((n : ℂ) + κ - m - 1) * W) * cexp (cexp W) * terminant q W -
            Tp q) + E2) - I * eθ * Lf) := by
    rw [hrep]
    have h1 : ∫ x in Ioi R₀, gexp ((n : ℂ) + κ) x * u x / ((Real.exp x : ℂ) + cexp W) =
        ∑ j ∈ range m, B j * Ip ((n : ℂ) + κ - j) + G ξ₁ * Ip q + E2 := hIu
    have hs : ∑ j ∈ range m, B j * Ip ((n : ℂ) + κ - j) = ∑ j ∈ range m, B j *
        (2 * π * cexp (((n : ℂ) + κ - j - 1) * W) * cexp (cexp W) * terminant ((n : ℂ) + κ - j) W -
          Tp ((n : ℂ) + κ - j)) := Finset.sum_congr rfl fun j hj => by
      rw [hIp _ (lt_of_lt_of_le one_pos (hre_p j (Finset.mem_range.mp hj).le))]
    rw [h1, hs, hIp q (by linarith)]
  have halg := reexp_algebra W κ L (G ξ₁) E2 Lf eθ (terminant q W) (Tp q)
    (stripRem v A n (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I)) n m B
    (fun j => terminant ((n : ℂ) + κ - j) W) (fun j => Tp ((n : ℂ) + κ - j)) hrem
  rw [halg]
  -- the pieces
  set N := ‖cexp (-cexp W)‖
  set E := Real.exp (-ρ) * N / ρ ^ m
  have hN0 : 0 ≤ N := norm_nonneg _
  have hρm : 0 < ρ ^ m := pow_pos hρ0 m
  have hE0 : 0 ≤ E := by positivity
  set Q := ρ ^ (-((n : ℝ) + κ.re))
  have hQ0 : 0 ≤ Q := by positivity
  have hQc : Q * c ^ n ≤ Real.exp (-ρ) / ρ ^ m := by
    have h := hS ρ hρS' n hn
    rw [div_pow] at h
    rw [le_div_iff₀ hρm]
    have e : (c ^ n / ρ ^ n) * ρ ^ ((m : ℝ) - κ.re) = Q * c ^ n * ρ ^ m := by
      simp only [Q]
      rw [Real.rpow_sub hρ0, Real.rpow_neg hρ0.le, Real.rpow_add hρ0, Real.rpow_natCast,
        Real.rpow_natCast]
      field_simp
    linarith
  set Γq := Real.Gamma ((n : ℝ) + κ.re - m)
  have hQΓ : Q * Γq ≤ KG * (Real.exp (-ρ) / ρ ^ m) := by
    set α' := (n : ℝ) - ρ + κ.re - m
    have hα' : |α'| ≤ A' := by
      simp only [α', A']
      calc |(n : ℝ) - ρ + κ.re - m| ≤ |(n : ℝ) - ρ| + |κ.re| + m := by
            have h1 := abs_sub (((n : ℝ) - ρ) + κ.re) (m : ℝ)
            have h2 := abs_add_le ((n : ℝ) - ρ) κ.re
            rw [abs_of_nonneg hm0] at h1; linarith
        _ ≤ _ := by linarith [hn.trans (le_abs_self Bn)]
    have h := hΓ ρ hρG' α' hα'
    have hsq : 1 ≤ Real.sqrt ρ := by
      rw [Real.one_le_sqrt]; linarith [show (0 : ℝ) ≤ A' by positivity]
    have e1 : ρ + α' = (n : ℝ) + κ.re - m := by simp only [α']; ring
    rw [e1] at h
    have e2 : Q = ρ ^ (-((n : ℝ) + κ.re - m)) / ρ ^ m := by
      simp only [Q]
      rw [show -((n : ℝ) + κ.re) = -((n : ℝ) + κ.re - m) - m by ring, Real.rpow_sub hρ0,
        Real.rpow_natCast]
    rw [e2, div_mul_eq_mul_div, mul_comm (ρ ^ _) Γq]
    rw [div_le_iff₀ hρm]
    calc Γq * ρ ^ (-((n : ℝ) + κ.re - m)) ≤ KG * Real.exp (-ρ) / Real.sqrt ρ := h
      _ ≤ KG * Real.exp (-ρ) := div_le_self (by positivity) hsq
      _ = _ := by field_simp
  have hGξ : ‖G ξ₁‖ ≤ Cm' := hGb ξ₁ (by linarith [Real.pi_pos]) (by
    rw [hξre]; simp only [R₀] at hlog; linarith)
  have hemW : ‖cexp (-(m * W))‖ = (ρ ^ m)⁻¹ := by
    rw [Complex.norm_exp]
    have : (-((m : ℂ) * W)).re = -(m * Real.log ρ) := by simp [W, polarW]
    rw [this, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hρ0]
  have hFq : ‖terminant q W‖ ≤ CF * Real.exp (-ρ) * N := by
    set α : ℂ := (((n : ℝ) - ρ : ℝ) : ℂ) + κ - m
    have hα : ‖α‖ ≤ A' := by
      simp only [α, A']
      calc ‖(((n : ℝ) - ρ : ℝ) : ℂ) + κ - m‖ ≤ ‖(((n : ℝ) - ρ : ℝ) : ℂ)‖ + ‖κ‖ + ‖(m : ℂ)‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by
            rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
            linarith [hn.trans (le_abs_self Bn)]
    have hq : q = (ρ : ℂ) + α := by simp only [q, α]; push_cast; ring
    rw [hq]; exact hF ρ hρF' φ hφ.le α hα
  have hcoef : ‖cexp (-((n + κ) * W))‖ ≤ Real.exp (π * |κ.im|) * Q := by
    rw [Complex.norm_exp]
    have hre : (-(((n : ℂ) + κ) * W)).re = -((n + κ.re) * Real.log ρ) + κ.im * φ := by
      simp [W, polarW]; ring
    have hQ : Real.exp (-((n + κ.re) * Real.log ρ)) = Q := by
      simp only [Q]; rw [Real.rpow_def_of_pos hρ0]; ring_nf
    rw [hre, Real.exp_add, hQ, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ0
    calc κ.im * φ ≤ |κ.im * φ| := le_abs_self _
      _ = |κ.im| * |φ| := abs_mul _ _
      _ ≤ |κ.im| * π := mul_le_mul_of_nonneg_left hφ.le (abs_nonneg _)
      _ = π * |κ.im| := mul_comm _ _
  have hT : ∀ j : ℕ, j ≤ m → ‖Tp ((n : ℂ) + κ - j)‖ ≤ 2 * Real.exp ((κ.re - j) * R₀) * c ^ n / ρ := by
    intro j hj
    have h1 := hre_p j hj
    have h := norm_integral_Iic_gexp_div_le (φ := φ) (lt_of_lt_of_le one_pos h1) hcρ
    have hpre : ((n : ℂ) + κ - j).re = n + κ.re - j := by simp
    refine h.trans ?_
    rw [hpre] at h1 ⊢
    have hexp : Real.exp ((n + κ.re - j) * R₀) = Real.exp ((κ.re - j) * R₀) * c ^ n := by
      simp only [c]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
    rw [hexp]
    have hX : 0 ≤ Real.exp ((κ.re - j) * R₀) * c ^ n := by positivity
    have hρc2 : ρ / 2 ≤ ρ - c := by linarith only [h2c]
    have hd : ρ / 2 ≤ (n + κ.re - j) * (ρ - c) :=
      hρc2.trans (le_mul_of_one_le_left (by linarith only [hρc2, hρ0]) h1)
    calc Real.exp ((κ.re - j) * R₀) * c ^ n / ((n + κ.re - j) * (ρ - c)) ≤
          Real.exp ((κ.re - j) * R₀) * c ^ n / (ρ / 2) :=
          div_le_div_of_nonneg_left hX (by positivity) hd
      _ = _ := by field_simp
  have hE2 : ‖E2‖ ≤ Ψ / ρ * Γq := by
    calc ‖E2‖ ≤ ∫ x in Ioi R₀, Ψ / ρ * ‖gexp q x‖ :=
          norm_integral_le_of_norm_le (((integrable_gexp (by linarith : 0 < q.re)).norm.const_mul
            (Ψ / ρ)).integrableOn) ((ae_restrict_iff' measurableSet_Ioi).mpr
              (Eventually.of_forall hE2b))
      _ ≤ ∫ x, Ψ / ρ * ‖gexp q x‖ := setIntegral_le_integral
          ((integrable_gexp (by linarith : 0 < q.re)).norm.const_mul _)
          (Eventually.of_forall fun x => by positivity)
      _ = Ψ / ρ * Γq := by
          rw [integral_const_mul]
          congr 1
          simp_rw [norm_gexp]
          have hqre : q.re = (n : ℝ) + κ.re - m := by simp [q]
          rw [hqre, integral_gexp_real (by linarith [hq1, hqre.symm.le])]
  have hLf : ‖Lf‖ ≤ 4 * π * Mv' * c ^ n := by
    have hb : ∀ y ∈ Set.uIoc θ (θ + 2 * π), ‖v (R₀ + y * I) * cexp (n * (R₀ + y * I)) *
        cauchyK (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) (R₀ + y * I)‖ ≤ Mv' * c ^ n * 2 := by
      intro y hy
      have hy' : y ∈ uIcc θ (θ + 2 * π) := uIoc_subset_uIcc hy
      rw [norm_mul, norm_mul]
      have h1 : ‖v (R₀ + y * I)‖ ≤ Mv' := (hMv y hy').trans (le_max_left _ _)
      have h2 : ‖cexp (n * ((R₀ : ℂ) + y * I))‖ = c ^ n := by
        rw [Complex.norm_exp]; simp only [c]; rw [← Real.exp_natCast_mul]; simp
      have h3 : ‖cauchyK (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I) (R₀ + y * I)‖ ≤ 2 := by
        rw [cauchyK, norm_div]
        have hz : ‖cexp (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I)‖ = ρ := by
          rw [Complex.norm_exp]; simp [polarW, Real.exp_log hρ0]
        have hw : ‖cexp ((R₀ : ℂ) + y * I)‖ = c := by rw [Complex.norm_exp]; simp [c]
        have hd : ρ - c ≤ ‖cexp ((R₀ : ℂ) + y * I) - cexp (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I)‖ := by
          have := norm_sub_norm_le (cexp (polarW ρ φ + ((θ + π : ℝ) : ℂ) * I)) (cexp ((R₀ : ℂ) + y * I))
          rw [hz, hw, norm_sub_rev] at this; exact this
        rw [hz, div_le_iff₀ (by linarith)]
        linarith
      calc _ ≤ Mv' * c ^ n * 2 := by
            rw [h2]; gcongr
      _ = _ := rfl
    calc ‖Lf‖ ≤ Mv' * c ^ n * 2 * |θ + 2 * π - θ| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ = _ := by rw [show θ + 2 * π - θ = 2 * π by ring, abs_of_pos (by positivity)]; ring
  -- combine
  set Y := Real.exp (-ρ) / ρ ^ m
  have hY0 : 0 ≤ Y := by positivity
  set S := ∑ j ∈ range m, ‖B j‖ * (2 * Real.exp ((κ.re - j) * R₀))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hCm0 : 0 ≤ Cm' := le_max_right _ _
  have hMv0 : 0 ≤ Mv' := le_max_right _ _
  set em := 2 * Real.exp ((κ.re - m) * R₀)
  have hem0 : 0 ≤ em := by positivity
  have hsumT : ‖∑ j ∈ range m, B j * Tp ((n : ℂ) + κ - j)‖ ≤ S * c ^ n / ρ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    calc ‖B j‖ * ‖Tp ((n : ℂ) + κ - j)‖ ≤ ‖B j‖ * (2 * Real.exp ((κ.re - j) * R₀) * c ^ n / ρ) :=
          mul_le_mul_of_nonneg_left (hT j (Finset.mem_range.mp hj).le) (norm_nonneg _)
      _ = _ := by ring
  have hTq : ‖Tp q‖ ≤ em * c ^ n / ρ := by
    have := hT m le_rfl; simp only [em]; exact this
  have heθ : ‖I * eθ‖ = 1 := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp]; simp
  have hbr : ‖L * cexp W * (-(∑ j ∈ range m, B j * Tp ((n : ℂ) + κ - j)) - G ξ₁ * Tp q + E2) -
      I * eθ * Lf‖ ≤ ‖L‖ * (S * c ^ n + Cm' * (em * c ^ n) + Ψ * Γq) + 4 * π * Mv' * c ^ n := by
    have h1 : ‖-(∑ j ∈ range m, B j * Tp ((n : ℂ) + κ - j)) - G ξ₁ * Tp q + E2‖ ≤
        S * c ^ n / ρ + Cm' * (em * c ^ n / ρ) + Ψ / ρ * Γq := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (by rw [norm_neg]; exact hsumT) ?_)) hE2)
      rw [norm_mul]; exact mul_le_mul hGξ hTq (norm_nonneg _) hCm0
    calc _ ≤ ‖L * cexp W * (-(∑ j ∈ range m, B j * Tp ((n : ℂ) + κ - j)) - G ξ₁ * Tp q + E2)‖ +
          ‖I * eθ * Lf‖ := norm_sub_le _ _
      _ ≤ ‖L‖ * ρ * (S * c ^ n / ρ + Cm' * (em * c ^ n / ρ) + Ψ / ρ * Γq) +
          1 * (4 * π * Mv' * c ^ n) := by
          rw [norm_mul, norm_mul, hWn, norm_mul _ Lf, heθ]
          gcongr
      _ = _ := by field_simp
  have hQb : Q * (‖L‖ * (S * c ^ n + Cm' * (em * c ^ n) + Ψ * Γq) + 4 * π * Mv' * c ^ n) ≤
      (‖L‖ * (S + Cm' * em + Ψ * KG) + 4 * π * Mv') * Y := by
    have e : Q * (‖L‖ * (S * c ^ n + Cm' * (em * c ^ n) + Ψ * Γq) + 4 * π * Mv' * c ^ n) =
        ‖L‖ * (S * (Q * c ^ n) + Cm' * em * (Q * c ^ n) + Ψ * (Q * Γq)) +
          4 * π * Mv' * (Q * c ^ n) := by ring
    rw [e]
    have hπ0 : 0 ≤ 4 * π * Mv' := by positivity
    calc _ ≤ ‖L‖ * (S * Y + Cm' * em * Y + Ψ * (KG * Y)) + 4 * π * Mv' * Y := by
          gcongr
      _ = _ := by ring
  have hpiece1 : ‖L * G ξ₁ * cexp (-(m * W)) * terminant q W‖ ≤ ‖L‖ * Cm' * CF * (Y * N) := by
    rw [norm_mul, norm_mul, norm_mul, hemW]
    calc ‖L‖ * ‖G ξ₁‖ * (ρ ^ m)⁻¹ * ‖terminant q W‖ ≤ ‖L‖ * Cm' * (ρ ^ m)⁻¹ *
          (CF * Real.exp (-ρ) * N) := by gcongr
      _ = _ := by simp only [Y]; field_simp
  have hpiece2 : ‖cexp (-((n + κ) * W)) * cexp (-cexp W) / (2 * π) *
      (L * cexp W * (-(∑ j ∈ range m, B j * Tp ((n : ℂ) + κ - j)) - G ξ₁ * Tp q + E2) -
        I * eθ * Lf)‖ ≤ Real.exp (π * |κ.im|) / (2 * π) *
          ((‖L‖ * (S + Cm' * em + Ψ * KG) + 4 * π * Mv') * (Y * N)) := by
    have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, norm_div, norm_mul, h2π]
    calc ‖cexp (-((n + κ) * W))‖ * N / (2 * π) * ‖L * cexp W * (-(∑ j ∈ range m,
          B j * Tp ((n : ℂ) + κ - j)) - G ξ₁ * Tp q + E2) - I * eθ * Lf‖ ≤
          Real.exp (π * |κ.im|) * Q * N / (2 * π) *
            (‖L‖ * (S * c ^ n + Cm' * (em * c ^ n) + Ψ * Γq) + 4 * π * Mv' * c ^ n) := by
          gcongr
      _ = Real.exp (π * |κ.im|) * N / (2 * π) *
            (Q * (‖L‖ * (S * c ^ n + Cm' * (em * c ^ n) + Ψ * Γq) + 4 * π * Mv' * c ^ n)) := by
          ring
      _ ≤ Real.exp (π * |κ.im|) * N / (2 * π) *
            ((‖L‖ * (S + Cm' * em + Ψ * KG) + 4 * π * Mv') * Y) := by gcongr
      _ = _ := by ring
  calc _ ≤ ‖L * G ξ₁ * cexp (-(m * W)) * terminant q W‖ +
        ‖cexp (-((n + κ) * W)) * cexp (-cexp W) / (2 * π) *
          (L * cexp W * (-(∑ j ∈ range m, B j * Tp ((n : ℂ) + κ - j)) - G ξ₁ * Tp q + E2) -
            I * eθ * Lf)‖ := norm_add_le _ _
    _ ≤ ‖L‖ * Cm' * CF * (Y * N) + Real.exp (π * |κ.im|) / (2 * π) *
          ((‖L‖ * (S + Cm' * em + Ψ * KG) + 4 * π * Mv') * (Y * N)) := add_le_add hpiece1 hpiece2
    _ = C * (Y * N) := by simp only [C, S, em]; ring
    _ = C * (Real.exp (-ρ) * N) / ρ ^ m := by simp only [Y]; ring

/-! ### Application to the solutions of 2.7.14 (normalized `λ₂ − λ₁ = 1`) -/

section Apply

variable {a : ℝ} {l₁ l₂ μ₁ μ₂ C₁ C₂ : ℂ} {A₁ A₂ : ℕ → ℂ} {w₁ w₂ : ℂ → ℂ}

theorem odeRem_eq_stripRem (l μ : ℂ) (A : ℕ → ℂ) (w : ℂ → ℂ) (n : ℕ) (ζ : ℂ) :
    odeRem l μ A w n ζ =
      rkE l μ 0 ζ * stripRem (fun ζ => w ζ / rkE l μ 0 ζ) A n ζ := by
  have hE : rkE l μ 0 ζ ≠ 0 := Complex.exp_ne_zero _
  have hE' : cexp (l * cexp ζ) * cexp (μ * ζ) ≠ 0 := by
    simp [Complex.exp_ne_zero]
  simp only [odeRem, stripRem, rkE, zero_add, Complex.exp_add, inv_pow, div_eq_mul_inv]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  field_simp

/-- **DLMF 2.11.22, `|ph z| < π`**, for the solution `w₁` of 2.7.14 (from `reexp_bound` with the
strip `|ℑζ| ≤ π` and the jump `C₁ w₂` of 2.7.17 across `ph z = π`). -/
theorem reexp_one_open (hd : l₂ - l₁ = 1)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-π) π))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 (-(π / 4)) (9 * π / 4)))
    (hc₁ : ∀ ζ ∈ logHalf a, w₁ ζ = cexp (2 * π * I * μ₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ)
    (m : ℕ) (Bn : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, |φ| < π →
      ‖reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n (polarW ρ φ)‖ ≤
        C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m := by
  set κ := μ₂ - μ₁
  set u : ℂ → ℂ := fun ξ => w₂ (ξ + π * I) / rkE l₂ μ₂ 0 (ξ + π * I)
  have key := reexp_bound (v := fun ζ => w₁ ζ / rkE l₁ μ₁ 0 ζ) (u := u) (A := A₁)
    (B := fun j => A₂ j * (-1) ^ j) (b := Real.log a) (θ := -π) (κ := κ)
    (L := C₁ * cexp (κ * π * I)) ?hv ?hA ?hu ?hB ?hjump m Bn
  case hv =>
    exact hw₁.div (differentiable_rkE _ _ _).differentiableOn fun ζ _ => Complex.exp_ne_zero _
  case hA =>
    intro K
    obtain ⟨C, R, hC⟩ := he₁.div_rkE K
    exact ⟨C, R, fun ζ h1 h2 hr => hC ζ ⟨by simp; linarith, by simp; linarith⟩ hr⟩
  case hu =>
    refine DifferentiableOn.div ?_ ?_ fun ξ _ => Complex.exp_ne_zero _
    · exact hw₂.comp (differentiableOn_id.add_const _) fun ξ hξ => by
        show Real.log a < _; simpa using hξ
    · exact ((differentiable_rkE _ _ _).comp (differentiable_id.add_const _)).differentiableOn
  case hB =>
    intro m'
    obtain ⟨C, R, hC⟩ := he₂.div_rkE m'
    refine ⟨C, R, fun ξ hξ hr => ?_⟩
    have hS : ξ + π * I ∈ phSector 0 (-(π / 4)) (9 * π / 4) := by
      simp only [phSector, Set.mem_ofPred_eq, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero]
      rw [abs_le] at hξ; constructor <;> linarith
    have h := hC _ hS (by simpa using hr)
    have hsum : ∑ k ∈ range m', A₂ k * (cexp (ξ + π * I))⁻¹ ^ k =
        ∑ j ∈ range m', A₂ j * (-1) ^ j * cexp (-(j * ξ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.exp_add, Complex.exp_pi_mul_I, show cexp ξ * -1 = -cexp ξ by ring, inv_neg,
        neg_pow, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
      ring_nf
    rw [hsum] at h
    simpa [u] using h
  case hjump =>
    intro x hx
    set ζt : ℂ := (x : ℂ) + π * I
    have htop : (x : ℂ) + ((-π + 2 * π : ℝ) : ℂ) * I = ζt := by simp only [ζt]; push_cast; ring
    have hbot : (x : ℂ) + ((-π : ℝ) : ℂ) * I = ζt - 2 * π * I := by
      simp only [ζt]; push_cast; ring
    have hmem : ζt ∈ logHalf a := by show Real.log a < ζt.re; simpa [ζt] using hx
    have hE : rkE l₁ μ₁ 0 (ζt - 2 * π * I) = rkE l₁ μ₁ 0 ζt * (cexp (2 * π * I * μ₁))⁻¹ := by
      simp only [rkE]
      rw [Complex.exp_sub (ζt) (2 * π * I), Complex.exp_two_pi_mul_I, div_one,
        ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; ring
    have hE21 : rkE l₂ μ₂ 0 ζt = rkE l₁ μ₁ 0 ζt * (gexp κ x * cexp (κ * π * I)) := by
      simp only [rkE, gexp, ζt]
      rw [Complex.exp_add (x : ℂ), Complex.exp_pi_mul_I, ← Complex.exp_add, ← Complex.exp_add,
        ofReal_exp]
      congr 1
      have hl : l₂ = l₁ + 1 := by linear_combination hd
      rw [hl]; simp only [κ]; ring
    have h1 : rkE l₁ μ₁ 0 ζt ≠ 0 := Complex.exp_ne_zero _
    have h2 : cexp (2 * π * I * μ₁) ≠ 0 := Complex.exp_ne_zero _
    have h3 : gexp κ x ≠ 0 := Complex.exp_ne_zero _
    have h4 : cexp (κ * π * I) ≠ 0 := Complex.exp_ne_zero _
    simp only [u]
    rw [htop, hbot, hE, show (x : ℂ) + π * I = ζt from rfl, hE21, hc₁ ζt hmem]
    field_simp
    ring
  obtain ⟨C₀, ρ₀, hρ₀, hC⟩ := key
  set C := max C₀ 0
  refine ⟨C * Real.exp (π * |κ.im|), ρ₀, hρ₀, fun ρ hρ n hn φ hφ => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ₀ hρ
  have h := (hC ρ hρ n hn φ hφ).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left C₀ 0) (by positivity)) (by positivity))
  set W := polarW ρ φ
  have hζ : W + ((-π + π : ℝ) : ℂ) * I = W := by simp
  rw [hζ] at h
  have hκ0 : cexp (κ * π * I) ≠ 0 := Complex.exp_ne_zero _
  have hid : reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n W =
      (stripRem (fun ζ => w₁ ζ / rkE l₁ μ₁ 0 ζ) A₁ n W /
          ((-1) ^ (n + 1) * I * cexp (κ * W) * cexp (cexp W)) -
        C₁ * cexp (κ * π * I) * ∑ j ∈ range m, A₂ j * (-1) ^ j * cexp (-(j * W)) *
          terminant (n + κ - j) W) / cexp (κ * π * I) := by
    rw [reexpRem₁, odeRem_eq_stripRem]
    have hP : reexpPref₁ l₂ μ₁ μ₂ n W = rkE l₁ μ₁ 0 W * ((-1) ^ (n + 1) * I * cexp (κ * W) *
        cexp (cexp W)) * cexp (κ * π * I) := by
      simp only [reexpPref₁, rkE, zero_add, κ]
      have hl : l₂ = l₁ + 1 := by linear_combination hd
      rw [hl, add_mul, one_mul, Complex.exp_add (l₁ * cexp W), show μ₂ * W = μ₁ * W + (μ₂ - μ₁) * W
        by ring, Complex.exp_add (μ₁ * W), Complex.exp_add (l₁ * cexp W)]
      ring
    have hE : rkE l₁ μ₁ 0 W ≠ 0 := Complex.exp_ne_zero _
    have hsum : ∑ s ∈ range m, (-1) ^ s * A₂ s * terminant (n + μ₂ - μ₁ - s) W /
        cexp W ^ s = ∑ j ∈ range m, A₂ j * (-1) ^ j *
          cexp (-(j * W)) * terminant (n + κ - j) W := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (n : ℂ) + μ₂ - μ₁ - j = n + κ - j by simp only [κ]; ring, Complex.exp_neg,
        Complex.exp_natCast_mul]
      field_simp
    have hP0 : ((-1) ^ (n + 1) * I * cexp (κ * W) * cexp (cexp W)) ≠ 0 := by
      simp [Complex.exp_ne_zero, I_ne_zero]
    rw [hP, hsum]
    field_simp
  rw [hid, norm_div]
  have hn : Real.exp (-(π * |κ.im|)) ≤ ‖cexp (κ * π * I)‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (κ * π * I).re = -(κ.im * π) := by simp
    rw [this]
    have := mul_le_mul_of_nonneg_right (le_abs_self κ.im) Real.pi_pos.le
    linarith
  have hpos : 0 < ‖cexp (κ * π * I)‖ := norm_pos_iff.mpr hκ0
  rw [div_le_iff₀ hpos]
  calc _ ≤ C * (Real.exp (-ρ) * ‖cexp (-cexp W)‖) / ρ ^ m := h
    _ = C * Real.exp (π * |κ.im|) * (Real.exp (-ρ) * ‖cexp (-cexp W)‖) / ρ ^ m *
        Real.exp (-(π * |κ.im|)) := by
        have he : Real.exp (π * |κ.im|) * Real.exp (-(π * |κ.im|)) = 1 := by
          rw [← Real.exp_add]; simp
        linear_combination (-(C * (Real.exp (-ρ) * ‖cexp (-cexp W)‖) / ρ ^ m)) * he
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by
        have : 0 ≤ C := le_max_right _ _
        positivity)

theorem continuous_terminant (q : ℂ) : Continuous (terminant q) := by
  unfold terminant; exact continuous_const.mul (differentiable_eiP q).continuous

theorem continuousOn_odeRem {l μ : ℂ} {A : ℕ → ℂ} {w : ℂ → ℂ} {S : Set ℂ}
    (hw : ContinuousOn w S) (n : ℕ) : ContinuousOn (odeRem l μ A w n) S := by
  unfold odeRem
  refine hw.sub (Continuous.continuousOn ?_)
  refine (by fun_prop : Continuous fun w : ℂ => cexp (l * cexp w) * cexp (μ * w)).mul
    (continuous_finsetSum _ fun s _ => continuous_const.div (by fun_prop) fun w =>
      pow_ne_zero _ (Complex.exp_ne_zero w))

theorem continuousOn_reexpRem₁ {S : Set ℂ} (hw₁ : ContinuousOn w₁ S) (m n : ℕ) :
    ContinuousOn (reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n) S := by
  unfold reexpRem₁
  refine ((continuousOn_odeRem hw₁ n).div (by unfold reexpPref₁; fun_prop)
    fun w _ => reexpPref₁_ne_zero _ _ _ _ _).sub (Continuous.continuousOn ?_)
  exact continuous_const.mul (continuous_finsetSum _ fun s _ =>
    ((continuous_const.mul (continuous_terminant _))).div (by fun_prop) fun w =>
      pow_ne_zero _ (Complex.exp_ne_zero w))

theorem continuousOn_reexpRem₂ {S : Set ℂ} (hw₂ : ContinuousOn w₂ S) (m n : ℕ) :
    ContinuousOn (reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n) S := by
  unfold reexpRem₂
  refine ((continuousOn_odeRem hw₂ n).div (by unfold reexpPref₂; fun_prop)
    fun w _ => reexpPref₂_ne_zero _ _ _ _ _).sub (Continuous.continuousOn ?_)
  exact continuous_const.mul (continuous_finsetSum _ fun s _ =>
    ((continuous_const.mul ((continuous_terminant _).comp (continuous_id.sub continuous_const)))).div
      (by fun_prop) fun w => pow_ne_zero _ (Complex.exp_ne_zero w))

/-- A bound on `(α, β)` extends to `[α, β]` by continuity. -/
theorem le_of_Ioo_of_continuousOn {f g : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ContinuousOn f (Icc α β)) (hg : ContinuousOn g (Icc α β))
    (h : ∀ x ∈ Ioo α β, f x ≤ g x) : ∀ x ∈ Icc α β, f x ≤ g x := by
  intro x hx
  have hcl : x ∈ closure (Ioo α β) := by rw [closure_Ioo hαβ.ne]; exact hx
  exact ContinuousWithinAt.closure_le hcl ((hf x hx).mono Ioo_subset_Icc_self)
    ((hg x hx).mono Ioo_subset_Icc_self) h

theorem polarW_mem_logHalf {ρ : ℝ} (ha : 0 < a) (hρ : a < ρ) (φ : ℝ) : polarW ρ φ ∈ logHalf a := by
  show Real.log a < (polarW ρ φ).re
  simp only [polarW, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one,
    add_zero]
  exact Real.log_lt_log ha hρ

/-- **DLMF 2.11.22, `|ph z| ≤ π`** (the Stokes lines included, by continuity). -/
theorem reexp_one_closed (ha : 0 < a) (hd : l₂ - l₁ = 1)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-π) π))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 (-(π / 4)) (9 * π / 4)))
    (hc₁ : ∀ ζ ∈ logHalf a, w₁ ζ = cexp (2 * π * I * μ₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ)
    (m : ℕ) (Bn : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, |φ| ≤ π →
      ‖reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n (polarW ρ φ)‖ ≤
        C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m := by
  obtain ⟨C, ρ₀, hρ₀, hC⟩ := reexp_one_open hd hw₁ hw₂ he₁ he₂ hc₁ m Bn
  refine ⟨C, max ρ₀ (a + 1), by positivity, fun ρ hρ n hn φ hφ => ?_⟩
  have hρa : a < ρ := by linarith [le_max_right ρ₀ (a + 1)]
  have hpc : Continuous fun φ : ℝ => polarW ρ φ := by unfold polarW; fun_prop
  have hmaps : MapsTo (fun φ : ℝ => polarW ρ φ) (Icc (-π) π) (logHalf a) :=
    fun φ _ => polarW_mem_logHalf ha hρa φ
  refine le_of_Ioo_of_continuousOn (f := fun φ => ‖reexpRem₁ l₂ μ₁ μ₂ C₁ A₂
      (odeRem l₁ μ₁ A₁ w₁ n) m n (polarW ρ φ)‖)
    (g := fun φ => C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m)
    (by linarith [Real.pi_pos]) ?_ ?_ (fun φ hφ' => hC ρ (le_trans (le_max_left _ _) hρ) n hn φ
      (abs_lt.mpr hφ')) φ (abs_le.mp hφ)
  · exact ((continuousOn_reexpRem₁ hw₁.continuousOn m n).comp hpc.continuousOn hmaps).norm
  · exact (Continuous.continuousOn (by fun_prop))

theorem cexp_pi_I_mul_sub (κ : ℂ) (n s : ℕ) :
    cexp (π * I * ((n : ℂ) + κ - s)) = cexp (κ * π * I) * (-1) ^ n * (-1) ^ s := by
  rw [show (π : ℂ) * I * ((n : ℂ) + κ - s) = κ * π * I + n * (π * I) + s * (-(π * I)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_natCast_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

theorem cexp_two_pi_I_mul_sub (κ : ℂ) (n s : ℕ) :
    cexp (2 * π * I * ((n : ℂ) + κ - s)) = cexp (κ * π * I) ^ 2 := by
  rw [show 2 * (π : ℂ) * I * ((n : ℂ) + κ - s) = 2 * (κ * π * I) + ((n : ℤ) - s : ℤ) * (2 * π * I)
    by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    ← Complex.exp_natCast_mul]
  norm_num

/-- The connection formula 2.7.17 for `R^{(1)}_{m,n}` (Olde Daalhuis–Olver 1994, (7.3) with
`m` terms of `w₂`): `R^{(1)}_{m,n}(z) = e^{−2πiκ} R^{(1)}_{m,n}(ze^{−2πi})
+ C₁(−1)ⁿ i e^{−πiκ} (w₂/(e^{λ₂z}z^{μ₂}) − ∑_{s<m} a_{s,2} z^{−s})`. -/
theorem reexpRem₁_conn {ζ : ℂ}
    (hc : w₁ ζ = cexp (2 * π * I * μ₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ) (m n : ℕ)
    (hΓ : ∀ s : ℕ, s < m → Complex.Gamma ((n : ℂ) + μ₂ - μ₁ - s) ≠ 0) :
    reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n ζ =
      cexp (-(2 * π * I * (μ₂ - μ₁))) *
        reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n (ζ - 2 * π * I) +
      C₁ * (-1) ^ n * I * cexp (-(π * I * (μ₂ - μ₁))) *
        (w₂ ζ / rkE l₂ μ₂ 0 ζ - ∑ s ∈ range m, A₂ s / cexp ζ ^ s) := by
  set κ := μ₂ - μ₁
  set h := cexp (κ * π * I)
  set Z := cexp ζ
  set e1 := cexp (2 * π * I * μ₁)
  have hZ : cexp (ζ - 2 * π * I) = Z := by
    rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hμ : ∀ μ : ℂ, cexp (μ * (ζ - 2 * π * I)) = cexp (μ * ζ) * (cexp (2 * π * I * μ))⁻¹ := by
    intro μ; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have he2 : cexp (2 * π * I * μ₂) = e1 * h ^ 2 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; simp only [κ]; push_cast; ring
  have hF : ∀ s ∈ range m, terminant ((n : ℂ) + μ₂ - μ₁ - s) (ζ - 2 * π * I) =
      h ^ 2 * terminant ((n : ℂ) + μ₂ - μ₁ - s) ζ - I * (h * (-1) ^ n * (-1) ^ s) := by
    intro s hs
    rw [terminant_sub_two_pi_I (hΓ s (Finset.mem_range.mp hs))]
    have e : (n : ℂ) + μ₂ - μ₁ - s = n + κ - s := by simp only [κ]; ring
    rw [e, cexp_two_pi_I_mul_sub, cexp_pi_I_mul_sub]
  set SF := ∑ s ∈ range m, (-1) ^ s * A₂ s * terminant ((n : ℂ) + μ₂ - μ₁ - s) ζ / Z ^ s
  set SA := ∑ s ∈ range m, A₂ s / Z ^ s
  have hsum : ∑ s ∈ range m, (-1) ^ s * A₂ s * terminant ((n : ℂ) + μ₂ - μ₁ - s) (ζ - 2 * π * I) /
      cexp (ζ - 2 * π * I) ^ s = h ^ 2 * SF - I * h * (-1) ^ n * SA := by
    rw [hZ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF s hs]
    have hZs : Z ^ s ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hs2 : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination (-(A₂ s * h * I * (-1) ^ n)) * hs2
  unfold reexpRem₁ odeRem reexpPref₁
  rw [hsum, hZ, hμ μ₁, hμ μ₂, he2]
  simp only [rkE, zero_add]
  rw [hc, Complex.exp_add (l₂ * cexp ζ)]
  have hmh : cexp (-(2 * π * I * κ)) = (h ^ 2)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  have hmh1 : cexp (-(π * I * κ)) = h⁻¹ := by
    rw [Complex.exp_neg]; congr 2; ring
  rw [hmh, hmh1]
  rw [show (∑ s ∈ range m, (-1) ^ s * A₂ s * terminant ((n : ℂ) + μ₂ - μ₁ - s) ζ / cexp ζ ^ s) = SF
    from rfl]
  rw [show cexp (2 * π * I * μ₁) = e1 from rfl, show cexp ((μ₂ - μ₁) * π * I) = h from rfl,
    show cexp ζ = Z from rfl]
  set S1 := ∑ s ∈ range n, A₁ s / Z ^ s
  set X1 := cexp (l₁ * Z)
  set X2 := cexp (l₂ * Z)
  set Y1 := cexp (μ₁ * ζ)
  set Y2 := cexp (μ₂ * ζ)
  set w1 := w₁ (ζ - 2 * π * I)
  have hh : h ≠ 0 := Complex.exp_ne_zero _
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have hX2 : X2 ≠ 0 := Complex.exp_ne_zero _
  have hY2 : Y2 ≠ 0 := Complex.exp_ne_zero _
  have hm1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  clear_value h Z e1 S1 X1 X2 Y1 Y2 w1 SF SA κ
  field_simp
  linear_combination (-(C₁ * w₂ ζ)) * hm1 + (C₁ * w₂ ζ * (-1) ^ n * (-1) ^ n) * I_sq

theorem norm_cexp_mul_pi_I_le (t : ℝ) (κ : ℂ) :
    ‖cexp (t * π * I * κ)‖ ≤ Real.exp (|t| * π * |κ.im|) := by
  have h := norm_cexp_mul_I_mul_le (t * π) (q := κ) (A := |κ.im|) le_rfl
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  convert h using 3; push_cast; ring

/-- **DLMF 2.11.22, `π ≤ |ph z| ≤ 5π/2 − δ`**: `R^{(1)}_{m,n}(z) = O(z^{−m})`, from the closed
sector by the connection formula (`reexpRem₁_conn`). -/
theorem reexp_one_beyond (ha : 0 < a) (hd : l₂ - l₁ = 1)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-π) π))
    (he₂ : ∀ δ : ℝ, 0 < δ → HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 (-(π / 2) + δ) (5 * π / 2 - δ)))
    (hc₁ : ∀ ζ ∈ logHalf a, w₁ ζ = cexp (2 * π * I * μ₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ)
    (m : ℕ) (Bn : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, π ≤ |φ| →
      |φ| ≤ 5 * π / 2 - δ →
      ‖reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n (polarW ρ φ)‖ ≤ C / ρ ^ m := by
  have he₂' : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 (-(π / 4)) (9 * π / 4)) :=
    (he₂ (π / 4) (by positivity)).mono (phSector_mono (by linarith) (by linarith))
  obtain ⟨Cb, ρ₁, hρ₁, hCb⟩ := reexp_one_closed ha hd hw₁ hw₂ he₁ he₂' hc₁ m Bn
  obtain ⟨Cw, Rw, hCw⟩ := (he₂ δ hδ).div_rkE m
  set κ := μ₂ - μ₁
  set Cb' := max Cb 0
  set Cw' := max Cw 0
  set K := Real.exp (2 * π * |κ.im|) * (Real.exp (2 * π * |κ.im|) * Cb' +
    ‖C₁‖ * Real.exp (π * |κ.im|) * Cw')
  refine ⟨K, max (max ρ₁ (Real.exp Rw)) (max (a + 1) (|Bn| + ‖κ‖ + m + 1)), by positivity,
    fun ρ hρ n hn φ hφ1 hφ2 => ?_⟩
  have hρ1 : ρ₁ ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hρ
  have hρw : Real.exp Rw ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hρ
  have hρa : a + 1 ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρ
  have hρn : |Bn| + ‖κ‖ + m + 1 ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρ
  have hρ0 : 0 < ρ := by linarith
  have hlog : Rw ≤ Real.log ρ := (Real.le_log_iff_exp_le hρ0).mpr hρw
  have hρm : 0 < ρ ^ m := pow_pos hρ0 m
  have hΓ : ∀ s : ℕ, s < m → Complex.Gamma ((n : ℂ) + μ₂ - μ₁ - s) ≠ 0 := by
    intro s hs
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have hs' : (s : ℝ) ≤ m := by exact_mod_cast hs.le
    have := (abs_le.mp hn).1
    have := Complex.abs_re_le_norm κ
    have hk : κ.re = μ₂.re - μ₁.re := by simp [κ]
    simp only [sub_re, add_re, natCast_re]
    linarith [neg_abs_le κ.re, le_abs_self Bn, neg_abs_le Bn]
  -- the remainder of `w₂` at a point of its sector
  have hrem₂ : ∀ φ' : ℝ, -(π / 2) + δ ≤ φ' → φ' ≤ 5 * π / 2 - δ →
      ‖w₂ (polarW ρ φ') / rkE l₂ μ₂ 0 (polarW ρ φ') -
        ∑ s ∈ range m, A₂ s / cexp (polarW ρ φ') ^ s‖ ≤ Cw' / ρ ^ m := by
    intro φ' h1 h2
    have h := hCw (polarW ρ φ') ⟨by simp [polarW_im]; linarith, by simp [polarW_im]; linarith⟩
      (by simp [polarW]; exact hlog)
    have hsum : ∑ s ∈ range m, A₂ s / cexp (polarW ρ φ') ^ s =
        ∑ s ∈ range m, A₂ s * (cexp (polarW ρ φ'))⁻¹ ^ s := by
      simp only [inv_pow, div_eq_mul_inv]
    rw [hsum]
    refine h.trans ?_
    have hre : (polarW ρ φ').re = Real.log ρ := by simp [polarW]
    rw [hre, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hρ0, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hρm.le
  have hbd : ∀ φ' : ℝ, |φ'| ≤ π →
      ‖reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n (polarW ρ φ')‖ ≤ Cb' / ρ ^ m := by
    intro φ' h
    refine (hCb ρ hρ1 n hn φ' h).trans ?_
    have := exp_neg_mul_norm_cexp_polarW_le hρ0 φ'
    rw [div_le_div_iff_of_pos_right hρm]
    calc Cb * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ'))‖) ≤
          Cb' * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ'))‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cb' * 1 := mul_le_mul_of_nonneg_left this (le_max_right _ _)
      _ = Cb' := mul_one _
  have hmem : ∀ φ' : ℝ, polarW ρ φ' ∈ logHalf a := polarW_mem_logHalf ha (by linarith)
  have hk1 : ‖cexp (-(2 * π * I * κ))‖ ≤ Real.exp (2 * π * |κ.im|) := by
    have := norm_cexp_mul_pi_I_le (-2) κ
    rw [show (-(2 * π * I * κ)) = ((-2 : ℝ) : ℂ) * π * I * κ by push_cast; ring]
    simpa [abs_of_pos] using this
  have hk2 : ‖C₁ * (-1) ^ n * I * cexp (-(π * I * κ))‖ ≤ ‖C₁‖ * Real.exp (π * |κ.im|) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_I, mul_one,
      mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := norm_cexp_mul_pi_I_le (-1) κ
    rw [show (-(π * I * κ)) = ((-1 : ℝ) : ℂ) * π * I * κ by push_cast; ring]
    simpa using this
  have hexp1 : 1 ≤ Real.exp (2 * π * |κ.im|) := Real.one_le_exp (by positivity)
  have hCb0 : 0 ≤ Cb' := le_max_right _ _
  have hCw0 : 0 ≤ Cw' := le_max_right _ _
  rcases le_abs'.mp hφ1 with hneg | hpos
  · -- `ph z ≤ −π`: apply the formula at `ζ + 2πi`
    have hζ' : polarW ρ (φ + 2 * π) - 2 * π * I = polarW ρ φ := by
      simp only [polarW]; push_cast; ring
    have hid := reexpRem₁_conn (l₁ := l₁) (l₂ := l₂) (A₁ := A₁) (A₂ := A₂) (hc₁ _ (hmem (φ + 2 * π))) m n hΓ
    rw [hζ'] at hid
    have hk3 : ‖cexp (2 * π * I * κ)‖ ≤ Real.exp (2 * π * |κ.im|) := by
      have := norm_cexp_mul_pi_I_le 2 κ
      simpa using this
    have hsolve : reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n (polarW ρ φ) =
        cexp (2 * π * I * κ) * (reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n
          (polarW ρ (φ + 2 * π)) - C₁ * (-1) ^ n * I * cexp (-(π * I * κ)) *
            (w₂ (polarW ρ (φ + 2 * π)) / rkE l₂ μ₂ 0 (polarW ρ (φ + 2 * π)) -
              ∑ s ∈ range m, A₂ s / cexp (polarW ρ (φ + 2 * π)) ^ s)) := by
      rw [hid]
      have : cexp (2 * π * I * κ) * cexp (-(2 * π * I * κ)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-(reexpRem₁ l₂ μ₁ μ₂ C₁ A₂ (odeRem l₁ μ₁ A₁ w₁ n) m n
        (polarW ρ φ))) * this
    rw [hsolve, norm_mul]
    have h1 := hbd (φ + 2 * π) (abs_le.mpr ⟨by linarith [(abs_le.mp hφ2).1], by linarith⟩)
    have h2 := hrem₂ (φ + 2 * π) (by linarith [(abs_le.mp hφ2).1]) (by linarith)
    calc _ ≤ Real.exp (2 * π * |κ.im|) * (Cb' / ρ ^ m + ‖C₁‖ * Real.exp (π * |κ.im|) *
          (Cw' / ρ ^ m)) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
          rw [norm_mul]; exact mul_le_mul hk2 h2 (norm_nonneg _) (by positivity)
      _ ≤ K / ρ ^ m := by
          simp only [K]
          rw [mul_div_assoc]
          gcongr
          field_simp
          have h := le_mul_of_one_le_right hCb0
            (Real.one_le_exp (by positivity : (0 : ℝ) ≤ π * |κ.im| * 2))
          linarith
  · -- `ph z ≥ π`
    have hid := reexpRem₁_conn (l₁ := l₁) (l₂ := l₂) (A₁ := A₁) (A₂ := A₂) (hc₁ _ (hmem φ)) m n hΓ
    have hζ' : polarW ρ φ - 2 * π * I = polarW ρ (φ - 2 * π) := by
      simp only [polarW]; push_cast; ring
    rw [hζ'] at hid
    rw [hid]
    have h1 := hbd (φ - 2 * π) (abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hφ2).2]⟩)
    have h2 := hrem₂ φ (by linarith) (by linarith [(abs_le.mp hφ2).2])
    calc _ ≤ Real.exp (2 * π * |κ.im|) * (Cb' / ρ ^ m) + ‖C₁‖ * Real.exp (π * |κ.im|) *
          (Cw' / ρ ^ m) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_mul hk1 h1 (norm_nonneg _) (by positivity)
          · rw [norm_mul]; exact mul_le_mul hk2 h2 (norm_nonneg _) (by positivity)
      _ ≤ K / ρ ^ m := by
          simp only [K]
          field_simp
          have hX : 0 ≤ ‖C₁‖ * Real.exp (π * |κ.im|) * Cw' := by positivity
          have hA : 0 ≤ Real.exp (2 * π * |κ.im|) * Cb' := by positivity
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left hA hexp1) (le_mul_of_one_le_left hX hexp1)

/-- **DLMF 2.11.23, `0 < ph z < 2π`**, for the solution `w₂` (the strip `0 ≤ ℑζ ≤ 2π`, jump
`−C₂ w₁` across `ph z = 0`). -/
theorem reexp_two_open (hd : l₂ - l₁ = 1)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-(5 * π / 4)) (5 * π / 4)))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 0 (2 * π)))
    (hc₂ : ∀ ζ ∈ logHalf a, w₂ ζ = cexp (-2 * π * I * μ₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ)
    (m : ℕ) (Bn : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, |φ| < π →
      ‖reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (polarW ρ φ + π * I)‖ ≤
        C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m := by
  set κ := μ₁ - μ₂
  set u : ℂ → ℂ := fun ξ => w₁ ξ / rkE l₁ μ₁ 0 ξ
  have key := reexp_bound (v := fun ζ => w₂ ζ / rkE l₂ μ₂ 0 ζ) (u := u) (A := A₂)
    (B := A₁) (b := Real.log a) (θ := 0) (κ := κ) (L := -C₂) ?hv ?hA ?hu ?hB ?hjump m Bn
  case hv =>
    exact hw₂.div (differentiable_rkE _ _ _).differentiableOn fun ζ _ => Complex.exp_ne_zero _
  case hA =>
    intro K
    obtain ⟨C, R, hC⟩ := he₂.div_rkE K
    exact ⟨C, R, fun ζ h1 h2 hr => hC ζ ⟨by simp; linarith, by simp; linarith⟩ hr⟩
  case hu =>
    exact hw₁.div (differentiable_rkE _ _ _).differentiableOn fun ζ _ => Complex.exp_ne_zero _
  case hB =>
    intro m'
    obtain ⟨C, R, hC⟩ := he₁.div_rkE m'
    refine ⟨C, R, fun ξ hξ hr => ?_⟩
    have hS : ξ ∈ phSector 0 (-(5 * π / 4)) (5 * π / 4) := by
      simp only [phSector, Set.mem_ofPred_eq, add_zero]
      exact abs_le.mp hξ
    have h := hC _ hS hr
    have hsum : ∑ k ∈ range m', A₁ k * (cexp ξ)⁻¹ ^ k = ∑ j ∈ range m', A₁ j * cexp (-(j * ξ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]; ring_nf
    rw [hsum] at h
    simpa [u] using h
  case hjump =>
    intro x hx
    set ζb : ℂ := (x : ℂ)
    have htop : (x : ℂ) + ((0 + 2 * π : ℝ) : ℂ) * I = ζb + 2 * π * I := by
      simp only [ζb]; push_cast; ring
    have hbot : (x : ℂ) + ((0 : ℝ) : ℂ) * I = ζb := by simp [ζb]
    have hmem : ζb ∈ logHalf a := by show Real.log a < ζb.re; simpa [ζb] using hx
    have hE : rkE l₂ μ₂ 0 (ζb + 2 * π * I) = rkE l₂ μ₂ 0 ζb * cexp (2 * π * I * μ₂) := by
      simp only [rkE]
      rw [Complex.exp_add ζb, Complex.exp_two_pi_mul_I, mul_one, ← Complex.exp_add]
      congr 1; ring
    have hE12 : rkE l₁ μ₁ 0 ζb = rkE l₂ μ₂ 0 ζb * gexp κ x := by
      simp only [rkE, gexp, ζb]
      rw [← Complex.exp_add, ofReal_exp]
      congr 1
      have hl : l₂ = l₁ + 1 := by linear_combination hd
      rw [hl]; simp only [κ]; ring
    have h1 : rkE l₂ μ₂ 0 ζb ≠ 0 := Complex.exp_ne_zero _
    have h2 : cexp (2 * π * I * μ₂) ≠ 0 := Complex.exp_ne_zero _
    have h3 : gexp κ x ≠ 0 := Complex.exp_ne_zero _
    have hm : cexp (-2 * π * I * μ₂) = (cexp (2 * π * I * μ₂))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hconn := hc₂ ζb hmem
    rw [hm] at hconn
    simp only [u]
    rw [htop, hbot, hE, hE12]
    field_simp
    rw [hconn]
    field_simp
    ring
  obtain ⟨C₀, ρ₀, hρ₀, hC⟩ := key
  set C := max C₀ 0
  refine ⟨C, ρ₀, hρ₀, fun ρ hρ n hn φ hφ => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ₀ hρ
  have h := (hC ρ hρ n hn φ hφ).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left C₀ 0) (by positivity)) (by positivity))
  set W := polarW ρ φ
  have hζ : W + ((0 + π : ℝ) : ℂ) * I = W + π * I := by push_cast; ring
  rw [hζ] at h
  have hid : reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (W + π * I) =
      -(stripRem (fun ζ => w₂ ζ / rkE l₂ μ₂ 0 ζ) A₂ n (W + π * I) /
          ((-1) ^ (n + 1) * I * cexp (κ * W) * cexp (cexp W)) -
        -C₂ * ∑ j ∈ range m, A₁ j * cexp (-(j * W)) * terminant (n + κ - j) W) := by
    rw [reexpRem₂, odeRem_eq_stripRem]
    have hZ : cexp (W + π * I) = -cexp W := by rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hP : reexpPref₂ l₁ μ₁ μ₂ n (W + π * I) = -(rkE l₂ μ₂ 0 (W + π * I) *
        ((-1) ^ (n + 1) * I * cexp (κ * W) * cexp (cexp W))) := by
      have hl : l₂ = l₁ + 1 := by linear_combination hd
      have hexp : (μ₂ - μ₁) * π * I + l₁ * cexp (W + π * I) + μ₁ * (W + π * I) =
          l₂ * cexp (W + π * I) + μ₂ * (W + π * I) + ((μ₁ - μ₂) * W + cexp W) := by
        rw [hZ, hl]; ring
      calc reexpPref₂ l₁ μ₁ μ₂ n (W + π * I) = (-1) ^ n * I *
            cexp ((μ₂ - μ₁) * π * I + l₁ * cexp (W + π * I) + μ₁ * (W + π * I)) := by
            simp only [reexpPref₂, Complex.exp_add]; ring
        _ = (-1) ^ n * I * cexp (l₂ * cexp (W + π * I) + μ₂ * (W + π * I) +
            ((μ₁ - μ₂) * W + cexp W)) := by rw [hexp]
        _ = _ := by simp only [rkE, zero_add, κ, Complex.exp_add]; ring
    have hsum : ∑ s ∈ range m, (-1) ^ s * A₁ s * terminant (n + μ₁ - μ₂ - s) (W + π * I - π * I) /
        cexp (W + π * I) ^ s = ∑ j ∈ range m, A₁ j * cexp (-(j * W)) * terminant (n + κ - j) W := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_sub_cancel_right, hZ, show (n : ℂ) + μ₁ - μ₂ - j = n + κ - j by simp only [κ]; ring,
        Complex.exp_neg, Complex.exp_natCast_mul, neg_pow]
      have hW : cexp W ^ j ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have hs2 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
      field_simp
      ring
    have hE : rkE l₂ μ₂ 0 (W + π * I) ≠ 0 := Complex.exp_ne_zero _
    have hP0 : ((-1) ^ (n + 1) * I * cexp (κ * W) * cexp (cexp W)) ≠ 0 := by
      simp [Complex.exp_ne_zero, I_ne_zero]
    rw [hP, hsum]
    field_simp
    ring
  rw [hid, norm_neg]
  exact h

/-- The connection formula 2.7.17 for `R^{(2)}_{m,n}`: `R^{(2)}_{m,n}(z) =
e^{−2πiκ} R^{(2)}_{m,n}(ze^{2πi}) − C₂(−1)ⁿ i e^{−πiκ} (w₁/(e^{λ₁z}z^{μ₁}) − ∑_{s<m} a_{s,1} z^{−s})`,
`κ = μ₂ − μ₁`. -/
theorem reexpRem₂_conn {ζ : ℂ}
    (hc : w₂ ζ = cexp (-2 * π * I * μ₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ) (m n : ℕ)
    (hΓ : ∀ s : ℕ, s < m → Complex.Gamma ((n : ℂ) + μ₁ - μ₂ - s) ≠ 0) :
    reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n ζ =
      cexp (-(2 * π * I * (μ₂ - μ₁))) *
        reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (ζ + 2 * π * I) -
      C₂ * (-1) ^ n * I * cexp (-(π * I * (μ₂ - μ₁))) *
        (w₁ ζ / rkE l₁ μ₁ 0 ζ - ∑ s ∈ range m, A₁ s / cexp ζ ^ s) := by
  set κ := μ₂ - μ₁
  set h := cexp (κ * π * I)
  set Z := cexp ζ
  set e1 := cexp (2 * π * I * μ₁)
  have hZ : cexp (ζ + 2 * π * I) = Z := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hμ : ∀ μ : ℂ, cexp (μ * (ζ + 2 * π * I)) = cexp (μ * ζ) * cexp (2 * π * I * μ) := by
    intro μ; rw [← Complex.exp_add]; congr 1; ring
  have he2 : cexp (2 * π * I * μ₂) = e1 * h ^ 2 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; simp only [κ]; push_cast; ring
  have hhinv : cexp (-κ * π * I) = h⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hF : ∀ s ∈ range m, terminant ((n : ℂ) + μ₁ - μ₂ - s) (ζ + 2 * π * I - π * I) =
      h ^ 2 * terminant ((n : ℂ) + μ₁ - μ₂ - s) (ζ - π * I) + I * (h * (-1) ^ n * (-1) ^ s) := by
    intro s hs
    rw [show ζ + 2 * π * I - π * I = (ζ - π * I) + 2 * π * I by ring,
      terminant_add_two_pi_I (hΓ s (Finset.mem_range.mp hs))]
    have e : (n : ℂ) + μ₁ - μ₂ - s = n + (-κ) - s := by simp only [κ]; ring
    rw [e, cexp_pi_I_mul_sub, hhinv, Complex.exp_neg, cexp_two_pi_I_mul_sub, hhinv]
    have hh : h ≠ 0 := Complex.exp_ne_zero _
    field_simp
  set SF := ∑ s ∈ range m, (-1) ^ s * A₁ s * terminant ((n : ℂ) + μ₁ - μ₂ - s) (ζ - π * I) / Z ^ s
  set SA := ∑ s ∈ range m, A₁ s / Z ^ s
  have hsum : ∑ s ∈ range m, (-1) ^ s * A₁ s * terminant ((n : ℂ) + μ₁ - μ₂ - s)
      (ζ + 2 * π * I - π * I) / cexp (ζ + 2 * π * I) ^ s = h ^ 2 * SF + I * h * (-1) ^ n * SA := by
    rw [hZ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF s hs]
    have hZs : Z ^ s ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hs2 : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination (A₁ s * h * I * (-1) ^ n) * hs2
  unfold reexpRem₂ odeRem reexpPref₂
  rw [hsum, hZ, hμ μ₁, hμ μ₂, he2]
  simp only [rkE, zero_add]
  rw [Complex.exp_add (l₁ * cexp ζ)]
  have hmh : cexp (-(2 * π * I * κ)) = (h ^ 2)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  have hmh1 : cexp (-(π * I * κ)) = h⁻¹ := by
    rw [Complex.exp_neg]; congr 2; ring
  rw [hmh, hmh1]
  rw [show (∑ s ∈ range m, (-1) ^ s * A₁ s * terminant ((n : ℂ) + μ₁ - μ₂ - s) (ζ - π * I) /
    cexp ζ ^ s) = SF from rfl]
  rw [show cexp (2 * π * I * μ₁) = e1 from rfl, show cexp ((μ₂ - μ₁) * π * I) = h from rfl,
    show cexp ζ = Z from rfl]
  have hc' : cexp (-2 * π * I * μ₂) = (e1 * h ^ 2)⁻¹ := by
    rw [← he2, ← Complex.exp_neg]; congr 1; ring
  rw [hc'] at hc
  set S2 := ∑ s ∈ range n, A₂ s / Z ^ s
  set X1 := cexp (l₁ * Z)
  set X2 := cexp (l₂ * Z)
  set Y1 := cexp (μ₁ * ζ)
  set Y2 := cexp (μ₂ * ζ)
  set w2 := w₂ (ζ + 2 * π * I)
  have hh : h ≠ 0 := Complex.exp_ne_zero _
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have hX1 : X1 ≠ 0 := Complex.exp_ne_zero _
  have hY1 : Y1 ≠ 0 := Complex.exp_ne_zero _
  have hm1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  clear_value h Z e1 S2 X1 X2 Y1 Y2 w2 SF SA κ
  rw [hc]
  field_simp
  linear_combination (e1 * h ^ 2 * C₂ * w₁ ζ * ((-1) ^ n * (-1) ^ n)) * I_sq +
    (-(e1 * h ^ 2 * C₂ * w₁ ζ)) * hm1

/-- **DLMF 2.11.23, `0 ≤ ph z ≤ 2π`** (the Stokes lines included, by continuity). -/
theorem reexp_two_closed (ha : 0 < a) (hd : l₂ - l₁ = 1)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-(5 * π / 4)) (5 * π / 4)))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 0 (2 * π)))
    (hc₂ : ∀ ζ ∈ logHalf a, w₂ ζ = cexp (-2 * π * I * μ₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ)
    (m : ℕ) (Bn : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, |φ| ≤ π →
      ‖reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (polarW ρ φ + π * I)‖ ≤
        C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m := by
  obtain ⟨C, ρ₀, hρ₀, hC⟩ := reexp_two_open hd hw₁ hw₂ he₁ he₂ hc₂ m Bn
  refine ⟨C, max ρ₀ (a + 1), by positivity, fun ρ hρ n hn φ hφ => ?_⟩
  have hρa : a < ρ := by linarith [le_max_right ρ₀ (a + 1)]
  have hpc : Continuous fun φ : ℝ => polarW ρ φ + π * I := by unfold polarW; fun_prop
  have hmaps : MapsTo (fun φ : ℝ => polarW ρ φ + π * I) (Icc (-π) π) (logHalf a) := fun φ _ => by
    have : Real.log a < (polarW ρ φ).re := polarW_mem_logHalf ha hρa φ
    show Real.log a < _; simpa using this
  refine le_of_Ioo_of_continuousOn (f := fun φ => ‖reexpRem₂ l₁ μ₁ μ₂ C₂ A₁
      (odeRem l₂ μ₂ A₂ w₂ n) m n (polarW ρ φ + π * I)‖)
    (g := fun φ => C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ))‖) / ρ ^ m)
    (by linarith [Real.pi_pos]) ?_ ?_ (fun φ hφ' => hC ρ (le_trans (le_max_left _ _) hρ) n hn φ
      (abs_lt.mpr hφ')) φ (abs_le.mp hφ)
  · exact ((continuousOn_reexpRem₂ hw₂.continuousOn m n).comp hpc.continuousOn hmaps).norm
  · exact (Continuous.continuousOn (by unfold polarW; fun_prop))

/-- **DLMF 2.11.23, `−3π/2 + δ ≤ ph z ≤ 0` and `2π ≤ ph z ≤ 7π/2 − δ`**:
`R^{(2)}_{m,n}(z) = O(z^{−m})`, by the connection formula (`reexpRem₂_conn`). Here
`ph z = φ + π` with `π ≤ |φ| ≤ 5π/2 − δ`. -/
theorem reexp_two_beyond (ha : 0 < a) (hd : l₂ - l₁ = 1)
    (hw₁ : DifferentiableOn ℂ w₁ (logHalf a)) (hw₂ : DifferentiableOn ℂ w₂ (logHalf a))
    (he₁ : ∀ δ : ℝ, 0 < δ →
      HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-(3 * π / 2) + δ) (3 * π / 2 - δ)))
    (he₂ : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 0 (2 * π)))
    (hc₂ : ∀ ζ ∈ logHalf a, w₂ ζ = cexp (-2 * π * I * μ₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ)
    (m : ℕ) (Bn : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ, |(n : ℝ) - ρ| ≤ Bn → ∀ φ : ℝ, π ≤ |φ| →
      |φ| ≤ 5 * π / 2 - δ →
      ‖reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (polarW ρ φ + π * I)‖ ≤ C / ρ ^ m := by
  have he₁' : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-(5 * π / 4)) (5 * π / 4)) :=
    (he₁ (π / 4) (by positivity)).mono (phSector_mono (by linarith) (by linarith))
  obtain ⟨Cb, ρ₁, hρ₁, hCb⟩ := reexp_two_closed ha hd hw₁ hw₂ he₁' he₂ hc₂ m Bn
  obtain ⟨Cw, Rw, hCw⟩ := (he₁ δ hδ).div_rkE m
  set κ := μ₂ - μ₁
  set Cb' := max Cb 0
  set Cw' := max Cw 0
  set K := Real.exp (2 * π * |κ.im|) * (Real.exp (2 * π * |κ.im|) * Cb' +
    ‖C₂‖ * Real.exp (π * |κ.im|) * Cw')
  refine ⟨K, max (max ρ₁ (Real.exp Rw)) (max (a + 1) (|Bn| + ‖κ‖ + m + 1)), by positivity,
    fun ρ hρ n hn φ hφ1 hφ2 => ?_⟩
  have hρ1 : ρ₁ ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hρ
  have hρw : Real.exp Rw ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hρ
  have hρa : a + 1 ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρ
  have hρn : |Bn| + ‖κ‖ + m + 1 ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρ
  have hρ0 : 0 < ρ := by linarith
  have hlog : Rw ≤ Real.log ρ := (Real.le_log_iff_exp_le hρ0).mpr hρw
  have hρm : 0 < ρ ^ m := pow_pos hρ0 m
  have hΓ : ∀ s : ℕ, s < m → Complex.Gamma ((n : ℂ) + μ₁ - μ₂ - s) ≠ 0 := by
    intro s hs
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have hs' : (s : ℝ) ≤ m := by exact_mod_cast hs.le
    have := (abs_le.mp hn).1
    have := Complex.abs_re_le_norm κ
    have hk : κ.re = μ₂.re - μ₁.re := by simp [κ]
    simp only [sub_re, add_re, natCast_re]
    linarith [le_abs_self κ.re, le_abs_self Bn, neg_abs_le Bn]
  have hrem₁ : ∀ φ' : ℝ, -(3 * π / 2) + δ ≤ φ' + π → φ' + π ≤ 3 * π / 2 - δ →
      ‖w₁ (polarW ρ φ' + π * I) / rkE l₁ μ₁ 0 (polarW ρ φ' + π * I) -
        ∑ s ∈ range m, A₁ s / cexp (polarW ρ φ' + π * I) ^ s‖ ≤ Cw' / ρ ^ m := by
    intro φ' h1 h2
    have h := hCw (polarW ρ φ' + π * I) ⟨by simp [polarW_im]; linarith,
      by simp [polarW_im]; linarith⟩ (by simp [polarW]; exact hlog)
    have hsum : ∑ s ∈ range m, A₁ s / cexp (polarW ρ φ' + π * I) ^ s =
        ∑ s ∈ range m, A₁ s * (cexp (polarW ρ φ' + π * I))⁻¹ ^ s := by
      simp only [inv_pow, div_eq_mul_inv]
    rw [hsum]
    refine h.trans ?_
    have hre : (polarW ρ φ' + π * I).re = Real.log ρ := by simp [polarW]
    rw [hre, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hρ0, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hρm.le
  have hbd : ∀ φ' : ℝ, |φ'| ≤ π →
      ‖reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (polarW ρ φ' + π * I)‖ ≤
        Cb' / ρ ^ m := by
    intro φ' h
    refine (hCb ρ hρ1 n hn φ' h).trans ?_
    have := exp_neg_mul_norm_cexp_polarW_le hρ0 φ'
    rw [div_le_div_iff_of_pos_right hρm]
    calc Cb * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ'))‖) ≤
          Cb' * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ φ'))‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cb' * 1 := mul_le_mul_of_nonneg_left this (le_max_right _ _)
      _ = Cb' := mul_one _
  have hmem : ∀ φ' : ℝ, polarW ρ φ' + π * I ∈ logHalf a := fun φ' => by
    have : Real.log a < (polarW ρ φ').re := polarW_mem_logHalf ha (by linarith : a < ρ) φ'
    show Real.log a < _; simpa using this
  have hk1 : ‖cexp (-(2 * π * I * κ))‖ ≤ Real.exp (2 * π * |κ.im|) := by
    have := norm_cexp_mul_pi_I_le (-2) κ
    rw [show (-(2 * π * I * κ)) = ((-2 : ℝ) : ℂ) * π * I * κ by push_cast; ring]
    simpa [abs_of_pos] using this
  have hk2 : ‖C₂ * (-1) ^ n * I * cexp (-(π * I * κ))‖ ≤ ‖C₂‖ * Real.exp (π * |κ.im|) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_I, mul_one,
      mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := norm_cexp_mul_pi_I_le (-1) κ
    rw [show (-(π * I * κ)) = ((-1 : ℝ) : ℂ) * π * I * κ by push_cast; ring]
    simpa using this
  have hexp1 : 1 ≤ Real.exp (2 * π * |κ.im|) := Real.one_le_exp (by positivity)
  have hCb0 : 0 ≤ Cb' := le_max_right _ _
  have hCw0 : 0 ≤ Cw' := le_max_right _ _
  rcases le_abs'.mp hφ1 with hneg | hpos
  · -- `φ ≤ −π`: the formula at `ζ`
    have hid := reexpRem₂_conn (l₁ := l₁) (l₂ := l₂) (A₁ := A₁) (A₂ := A₂)
      (hc₂ _ (hmem φ)) m n hΓ
    have hζ' : polarW ρ φ + π * I + 2 * π * I = polarW ρ (φ + 2 * π) + π * I := by
      simp only [polarW]; push_cast; ring
    rw [hζ'] at hid
    rw [hid]
    have h1 := hbd (φ + 2 * π) (abs_le.mpr ⟨by linarith [(abs_le.mp hφ2).1], by linarith⟩)
    have h2 := hrem₁ φ (by linarith [(abs_le.mp hφ2).1]) (by linarith)
    calc _ ≤ Real.exp (2 * π * |κ.im|) * (Cb' / ρ ^ m) + ‖C₂‖ * Real.exp (π * |κ.im|) *
          (Cw' / ρ ^ m) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_mul hk1 h1 (norm_nonneg _) (by positivity)
          · rw [norm_mul]; exact mul_le_mul hk2 h2 (norm_nonneg _) (by positivity)
      _ ≤ K / ρ ^ m := by
          simp only [K]
          field_simp
          have hX : 0 ≤ ‖C₂‖ * Real.exp (π * |κ.im|) * Cw' := by positivity
          have hA : 0 ≤ Real.exp (2 * π * |κ.im|) * Cb' := by positivity
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left hA hexp1) (le_mul_of_one_le_left hX hexp1)
  · -- `φ ≥ π`: the formula at `ζ − 2πi`
    have hid := reexpRem₂_conn (l₁ := l₁) (l₂ := l₂) (A₁ := A₁) (A₂ := A₂)
      (hc₂ _ (hmem (φ - 2 * π))) m n hΓ
    have hζ' : polarW ρ (φ - 2 * π) + π * I + 2 * π * I = polarW ρ φ + π * I := by
      simp only [polarW]; push_cast; ring
    rw [hζ'] at hid
    have hk3 : ‖cexp (2 * π * I * κ)‖ ≤ Real.exp (2 * π * |κ.im|) := by
      have := norm_cexp_mul_pi_I_le 2 κ
      simpa using this
    have hsolve : reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n (polarW ρ φ + π * I) =
        cexp (2 * π * I * κ) * (reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n
          (polarW ρ (φ - 2 * π) + π * I) + C₂ * (-1) ^ n * I * cexp (-(π * I * κ)) *
            (w₁ (polarW ρ (φ - 2 * π) + π * I) / rkE l₁ μ₁ 0 (polarW ρ (φ - 2 * π) + π * I) -
              ∑ s ∈ range m, A₁ s / cexp (polarW ρ (φ - 2 * π) + π * I) ^ s)) := by
      rw [hid]
      have : cexp (2 * π * I * κ) * cexp (-(2 * π * I * κ)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-(reexpRem₂ l₁ μ₁ μ₂ C₂ A₁ (odeRem l₂ μ₂ A₂ w₂ n) m n
        (polarW ρ φ + π * I))) * this
    rw [hsolve, norm_mul]
    have h1 := hbd (φ - 2 * π) (abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hφ2).2]⟩)
    have h2 := hrem₁ (φ - 2 * π) (by linarith) (by linarith [(abs_le.mp hφ2).2])
    calc _ ≤ Real.exp (2 * π * |κ.im|) * (Cb' / ρ ^ m + ‖C₂‖ * Real.exp (π * |κ.im|) *
          (Cw' / ρ ^ m)) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [norm_mul]; exact mul_le_mul hk2 h2 (norm_nonneg _) (by positivity)
      _ ≤ K / ρ ^ m := by
          simp only [K]
          rw [mul_div_assoc]
          gcongr
          field_simp
          have h := le_mul_of_one_le_right hCb0
            (Real.one_le_exp (by positivity : (0 : ℝ) ≤ π * |κ.im| * 2))
          linarith

end Apply

/-! ### DLMF 2.11.22–2.11.23 -/

section DLMF

variable {f g : ℂ → ℂ} {a : ℝ} {fc gc : ℕ → ℂ} (D : RankOneData f g a fc gc) {l₁ l₂ : ℂ}
  (hroots : ∀ x, rankOneChar fc gc x = (x - l₁) * (x - l₂))
include D hroots

/-- **DLMF 2.11.22–2.11.23** for the general rank-one equation 2.7.1, normalized so that
`λ₂ − λ₁ = 1` (Olde Daalhuis and Olver 1994, Theorem 2.2). For the solutions `w₁`, `w₂` of
2.7.14–2.7.16 with Stokes multipliers `C₁`, `C₂` (2.7.17), `z = ρe^{iθ}` (`polarW ρ θ`),
`|n − ρ| ≤ B` and `m` fixed, the remainders `R^{(j)}_{m,n}` of the re-expansions 2.11.20,
2.11.21 (`reexpRem₁`, `reexpRem₂`, with `R^{(j)}_n` from 2.11.19, `odeRem`) satisfy
* (2.11.22) `R^{(1)}_{m,n}(z) = O(e^{−|z|−z} z^{−m})` for `|ph z| ≤ π` and `O(z^{−m})` for
  `π ≤ |ph z| ≤ 5π/2 − δ`;
* (2.11.23) `R^{(2)}_{m,n}(z) = O(e^{−|z|+z} z^{−m})` for `0 ≤ ph z ≤ 2π` and `O(z^{−m})` for
  `−3π/2 + δ ≤ ph z ≤ 0` and `2π ≤ ph z ≤ 7π/2 − δ`,

uniformly in `ph z`. -/
theorem RankOneData.dlmf_2_11_22_23 (hd : l₂ - l₁ = 1) :
    ∃ w₁ w₂ : ℂ → ℂ, ∃ C₁ C₂ : ℂ, IsODESolution (logHalf a) (logF f) (logG g) w₁ ∧
      IsODESolution (logHalf a) (logF f) (logG g) w₂ ∧
      (∀ δ : ℝ, 0 < δ → HasExpansionOn w₁ l₁ (rankOneMu fc gc l₁) 0
        (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁)) (phSector 0 (-(3 * π / 2) + δ) (3 * π / 2 - δ))) ∧
      (∀ δ : ℝ, 0 < δ → HasExpansionOn w₂ l₂ (rankOneMu fc gc l₂) 0
        (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂)) (phSector 0 (-(π / 2) + δ) (5 * π / 2 - δ))) ∧
      (∀ ζ ∈ logHalf a,
        w₁ ζ = cexp (2 * π * I * rankOneMu fc gc l₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ ∧
        w₂ ζ = cexp (-2 * π * I * rankOneMu fc gc l₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ) ∧
      (∀ (m : ℕ) (B δ : ℝ), 0 < δ → ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ,
        |(n : ℝ) - ρ| ≤ B →
        (∀ θ : ℝ, |θ| ≤ π →
          ‖reexpRem₁ l₂ (rankOneMu fc gc l₁) (rankOneMu fc gc l₂) C₁
            (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂))
            (odeRem l₁ (rankOneMu fc gc l₁) (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁)) w₁ n)
            m n (polarW ρ θ)‖ ≤ C * (Real.exp (-ρ) * ‖cexp (-cexp (polarW ρ θ))‖) / ρ ^ m) ∧
        (∀ θ : ℝ, π ≤ |θ| → |θ| ≤ 5 * π / 2 - δ →
          ‖reexpRem₁ l₂ (rankOneMu fc gc l₁) (rankOneMu fc gc l₂) C₁
            (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂))
            (odeRem l₁ (rankOneMu fc gc l₁) (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁)) w₁ n)
            m n (polarW ρ θ)‖ ≤ C / ρ ^ m)) ∧
      (∀ (m : ℕ) (B δ : ℝ), 0 < δ → ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ n : ℕ,
        |(n : ℝ) - ρ| ≤ B →
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 2 * π →
          ‖reexpRem₂ l₁ (rankOneMu fc gc l₁) (rankOneMu fc gc l₂) C₂
            (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁))
            (odeRem l₂ (rankOneMu fc gc l₂) (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂)) w₂ n)
            m n (polarW ρ θ)‖ ≤ C * (Real.exp (-ρ) * ‖cexp (cexp (polarW ρ θ))‖) / ρ ^ m) ∧
        (∀ θ : ℝ, (-(3 * π / 2) + δ ≤ θ ∧ θ ≤ 0) ∨ (2 * π ≤ θ ∧ θ ≤ 7 * π / 2 - δ) →
          ‖reexpRem₂ l₁ (rankOneMu fc gc l₁) (rankOneMu fc gc l₂) C₂
            (rankOneCoeff fc gc l₁ (rankOneMu fc gc l₁))
            (odeRem l₂ (rankOneMu fc gc l₂) (rankOneCoeff fc gc l₂ (rankOneMu fc gc l₂)) w₂ n)
            m n (polarW ρ θ)‖ ≤ C / ρ ^ m)) := by
  have hne : l₁ ≠ l₂ := fun h => by rw [h, sub_self] at hd; exact zero_ne_one hd
  obtain ⟨w₁, w₂, hw₁, hw₂, he₁, he₂, -, -, -, C₁, C₂, hconn⟩ := D.dlmf_2_7_14_17 hroots hne
  have hc0 : (Real.log ‖l₂ - l₁‖ + ((l₂ - l₁).arg : ℂ) * I : ℂ) = 0 := by rw [hd]; simp
  have harg : (l₂ - l₁).arg = 0 := by rw [hd]; simp
  rw [hc0, harg] at he₁ he₂
  have ha := D.a_pos
  set μ₁ := rankOneMu fc gc l₁
  set μ₂ := rankOneMu fc gc l₂
  set A₁ := rankOneCoeff fc gc l₁ μ₁
  set A₂ := rankOneCoeff fc gc l₂ μ₂
  have hc₁ : ∀ ζ ∈ logHalf a, w₁ ζ = cexp (2 * π * I * μ₁) * w₁ (ζ - 2 * π * I) + C₁ * w₂ ζ :=
    fun ζ hζ => (hconn ζ hζ).1
  have hc₂ : ∀ ζ ∈ logHalf a, w₂ ζ = cexp (-2 * π * I * μ₂) * w₂ (ζ + 2 * π * I) + C₂ * w₁ ζ :=
    fun ζ hζ => (hconn ζ hζ).2
  have he₁π : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-π) π) :=
    (he₁ (π / 2) (by positivity)).mono (phSector_mono (by linarith) (by linarith))
  have he₂2π : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 0 (2 * π)) :=
    (he₂ (π / 2) (by positivity)).mono (phSector_mono (by linarith) (by linarith))
  refine ⟨w₁, w₂, C₁, C₂, hw₁, hw₂, he₁, he₂, hconn, fun m B δ hδ => ?_, fun m B δ hδ => ?_⟩
  · have he₂' : HasExpansionOn w₂ l₂ μ₂ 0 A₂ (phSector 0 (-(π / 4)) (9 * π / 4)) :=
      (he₂ (π / 4) (by positivity)).mono (phSector_mono (by linarith) (by linarith))
    obtain ⟨Ca, ρa, hρa, hCa⟩ := reexp_one_closed ha hd hw₁.1 hw₂.1 he₁π he₂' hc₁ m B
    obtain ⟨Cb, ρb, hρb, hCb⟩ := reexp_one_beyond ha hd hw₁.1 hw₂.1 he₁π he₂ hc₁ m B hδ
    refine ⟨max Ca Cb, max ρa ρb, lt_max_of_lt_left hρa, fun ρ hρ n hn => ⟨fun θ hθ => ?_,
      fun θ h1 h2 => ?_⟩⟩
    · refine (hCa ρ (le_trans (le_max_left _ _) hρ) n hn θ hθ).trans ?_
      have hρ0 : 0 < ρ := lt_of_lt_of_le hρa (le_trans (le_max_left _ _) hρ)
      gcongr; exact le_max_left _ _
    · refine (hCb ρ (le_trans (le_max_right _ _) hρ) n hn θ h1 h2).trans ?_
      have hρ0 : 0 < ρ := lt_of_lt_of_le hρa (le_trans (le_max_left _ _) hρ)
      gcongr; exact le_max_right _ _
  · have he₁' : HasExpansionOn w₁ l₁ μ₁ 0 A₁ (phSector 0 (-(5 * π / 4)) (5 * π / 4)) :=
      (he₁ (π / 4) (by positivity)).mono (phSector_mono (by linarith) (by linarith))
    obtain ⟨Ca, ρa, hρa, hCa⟩ := reexp_two_closed ha hd hw₁.1 hw₂.1 he₁' he₂2π hc₂ m B
    obtain ⟨Cb, ρb, hρb, hCb⟩ := reexp_two_beyond ha hd hw₁.1 hw₂.1 he₁ he₂2π hc₂ m B hδ
    refine ⟨max Ca Cb, max ρa ρb, lt_max_of_lt_left hρa, fun ρ hρ n hn => ⟨fun θ h1 h2 => ?_,
      fun θ hθ => ?_⟩⟩
    · have hρ0 : 0 < ρ := lt_of_lt_of_le hρa (le_trans (le_max_left _ _) hρ)
      have hW : polarW ρ θ = polarW ρ (θ - π) + π * I := by simp only [polarW]; push_cast; ring
      have hN : cexp (polarW ρ θ) = -cexp (polarW ρ (θ - π)) := by
        rw [hW, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [hN, hW]
      refine (hCa ρ (le_trans (le_max_left _ _) hρ) n hn (θ - π)
        (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      gcongr; exact le_max_left _ _
    · have hρ0 : 0 < ρ := lt_of_lt_of_le hρa (le_trans (le_max_left _ _) hρ)
      have hW : polarW ρ θ = polarW ρ (θ - π) + π * I := by simp only [polarW]; push_cast; ring
      rw [hW]
      have hb : π ≤ |θ - π| ∧ |θ - π| ≤ 5 * π / 2 - δ := by
        rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [abs_of_nonneg (by linarith [Real.pi_pos])]; constructor <;> linarith
      refine (hCb ρ (le_trans (le_max_right _ _) hρ) n hn (θ - π) hb.1 hb.2).trans ?_
      gcongr; exact le_max_right _ _

end DLMF

end Azurite.DLMF
