/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.StripContinuity
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The primitive on the boundary lines of the strip

`docs/schneider_beta_plan.md`, F3.  `vl t y = t + iy`.

* `sF_conj`, **`uF_conj`**: `uF α β (conj φ) = conj (uF α β φ)` on the closed strip.
* `hasDerivAt_uF_vl`, `hasDerivAt_uF_hl`: derivatives along vertical and horizontal lines.
* `neg_cpow_of_im_pos`, `neg_cpow_of_im_neg`: `(−w)^γ = w^γ·e^{∓iπγ}`.
* `sF_left_reflect`, `sF_right_reflect`: the two sides of the cuts,
  `s(−iy) = e^{−iπα}s(iy)`, `s(π/2 − iy) = e^{iπβ}s(π/2 + iy)` (`y > 0`).
* **`uF_left_reflect`**: `u(−iy) = −e^{−iπα}u(iy)`;
  **`uF_right_reflect`**: `u(π/2 − iy) − u(π/2) = −e^{iπβ}(u(π/2 + iy) − u(π/2))` (`y ≥ 0`).
  These are the gluing relations of the sheets of the Fermat curve.
-/

namespace Azurite.Fermat

open Complex Set MeasureTheory Filter
open scoped Real Topology

/-- The point `t + iy`. -/
noncomputable def vl (t y : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * I

@[simp] theorem vl_re (t y : ℝ) : (vl t y).re = t := by simp [vl]

@[simp] theorem vl_im (t y : ℝ) : (vl t y).im = y := by simp [vl]

theorem vl_re_im (φ : ℂ) : vl φ.re φ.im = φ := Complex.re_add_im φ

theorem conj_vl (t y : ℝ) : (starRingEnd ℂ) (vl t y) = vl t (-y) := by
  simp [vl]

theorem vl_mem_cS {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) (y : ℝ) : vl t y ∈ cS := by
  simpa [cS] using ht

theorem vl_mem_Sdom {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) {y : ℝ} (hy : y ≠ 0) :
    vl t y ∈ Sdom := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, Or.inl ?_⟩
  · rw [vl_re]; linarith [ht.1]
  · rw [vl_re]; linarith [ht.2]
  · rwa [vl_im]

/-! ### Conjugation -/

theorem arg_sin_ne_pi {φ : ℂ} (hφ : φ ∈ cS) : (Complex.sin φ).arg ≠ π := by
  rw [Ne, Complex.arg_eq_pi_iff, sin_re']
  rintro ⟨h, -⟩
  have := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1
    (by linarith [hφ.2, Real.pi_pos])) (Real.cosh_pos φ.im).le
  linarith

theorem arg_cos_ne_pi {φ : ℂ} (hφ : φ ∈ cS) : (Complex.cos φ).arg ≠ π := by
  rw [Ne, Complex.arg_eq_pi_iff, cos_re']
  rintro ⟨h, -⟩
  have := mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    (Real.cosh_pos φ.im).le
  linarith

theorem conj_mem_cS {φ : ℂ} (hφ : φ ∈ cS) : (starRingEnd ℂ) φ ∈ cS := by
  simpa [cS] using hφ

theorem sF_conj (α β : ℝ) {φ : ℂ} (hφ : φ ∈ cS) :
    sF α β ((starRingEnd ℂ) φ) = (starRingEnd ℂ) (sF α β φ) := by
  unfold sF
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by simpa using Complex.conj_ofReal 2
  rw [Complex.sin_conj, Complex.cos_conj, Complex.conj_cpow _ _ (arg_sin_ne_pi hφ),
    Complex.conj_cpow _ _ (arg_cos_ne_pi hφ), map_mul, map_mul, h2, Complex.conj_ofReal,
    Complex.conj_ofReal]

theorem seg_mem_cS {φ : ℂ} (hφ : φ ∈ cS) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c₀ + t * (φ - c₀) ∈ cS := by
  have hπ := Real.pi_pos
  have h1 : 0 ≤ (1 - t) * (π / 4) := mul_nonneg (by linarith [ht.2]) (by linarith)
  have h2 : 0 ≤ t * φ.re := mul_nonneg ht.1 hφ.1
  have h3 : t * φ.re ≤ t * (π / 2) := mul_le_mul_of_nonneg_left hφ.2 ht.1
  constructor <;> rw [seg_re] <;> nlinarith [ht.1, ht.2]

theorem segInt_conj (α β : ℝ) {φ : ℂ} (hφ : φ ∈ cS) :
    segInt (sF α β) c₀ ((starRingEnd ℂ) φ) = (starRingEnd ℂ) (segInt (sF α β) c₀ φ) := by
  have hc : (starRingEnd ℂ) c₀ = c₀ := Complex.conj_ofReal _
  unfold segInt
  have h1 : ∫ t in (0 : ℝ)..1, sF α β (c₀ + t * ((starRingEnd ℂ) φ - c₀))
      = ∫ t in (0 : ℝ)..1, (starRingEnd ℂ) (sF α β (c₀ + t * (φ - c₀))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    show sF α β (c₀ + t * ((starRingEnd ℂ) φ - c₀))
      = (starRingEnd ℂ) (sF α β (c₀ + t * (φ - c₀)))
    have e : c₀ + t * ((starRingEnd ℂ) φ - c₀) = (starRingEnd ℂ) (c₀ + t * (φ - c₀)) := by
      rw [map_add, map_mul, map_sub, hc, Complex.conj_ofReal]
    rw [e, sF_conj α β (seg_mem_cS hφ ht)]
  rw [h1, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_conj, map_mul, map_sub, hc]

theorem zero_mem_cS : (0 : ℂ) ∈ cS :=
  ⟨by simp, by simpa using (half_pos Real.pi_pos).le⟩

/-- **The primitive commutes with complex conjugation.** -/
theorem uF_conj (α β : ℝ) {φ : ℂ} (hφ : φ ∈ cS) :
    uF α β ((starRingEnd ℂ) φ) = (starRingEnd ℂ) (uF α β φ) := by
  have h0 := segInt_conj α β zero_mem_cS
  rw [map_zero] at h0
  unfold uF
  rw [segInt_conj α β hφ, map_sub, ← h0]

/-! ### Derivatives along lines -/

theorem hasDerivAt_uF_vl (α β : ℝ) {t y : ℝ} (h : vl t y ∈ Sdom) :
    HasDerivAt (fun y : ℝ => uF α β (vl t y)) (I * sF α β (vl t y)) y := by
  have h1 : HasDerivAt (fun y : ℝ => vl t y) I y := by
    unfold vl
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (t : ℂ)
  have := HasDerivAt.scomp y (hasDerivAt_uF α β h) h1
  simpa [smul_eq_mul, Function.comp_def] using this

theorem hasDerivAt_uF_hl (α β : ℝ) {t y : ℝ} (h : vl t y ∈ Sdom) :
    HasDerivAt (fun t : ℝ => uF α β (vl t y)) (sF α β (vl t y)) t := by
  have h1 : HasDerivAt (fun t : ℝ => vl t y) 1 t := by
    unfold vl
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)
  have := HasDerivAt.scomp t (hasDerivAt_uF α β h) h1
  simpa [smul_eq_mul, Function.comp_def] using this

/-! ### The two sides of the cuts -/

theorem neg_cpow_of_im_pos {w : ℂ} (hw : 0 < w.im) (γ : ℂ) :
    (-w) ^ γ = w ^ γ * cexp (-(π * I * γ)) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hlog : Complex.log (-w) = Complex.log w - π * I := by
    rw [Complex.log, Complex.log, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw, norm_neg]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0), Complex.cpow_def_of_ne_zero hw0,
    ← Complex.exp_add, hlog]
  congr 1
  ring

theorem neg_cpow_of_im_neg {w : ℂ} (hw : w.im < 0) (γ : ℂ) :
    (-w) ^ γ = w ^ γ * cexp (π * I * γ) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hlog : Complex.log (-w) = Complex.log w + π * I := by
    rw [Complex.log, Complex.log, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw, norm_neg]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0), Complex.cpow_def_of_ne_zero hw0,
    ← Complex.exp_add, hlog]
  congr 1
  ring

theorem sF_left_reflect (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    sF α β (vl 0 (-y)) = cexp (-(π * I * α)) * sF α β (vl 0 y) := by
  have h1 : vl 0 (-y) = -vl 0 y := by simp [vl]
  have him : 0 < (Complex.sin (vl 0 y)).im := by
    rw [sin_im', vl_re, vl_im, Real.cos_zero, one_mul]
    exact Real.sinh_pos_iff.mpr hy
  unfold sF
  rw [h1, Complex.sin_neg, Complex.cos_neg, neg_cpow_of_im_pos him]
  ring

theorem sF_right_reflect (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    sF α β (vl (π / 2) (-y)) = cexp (π * I * β) * sF α β (vl (π / 2) y) := by
  have e1 : vl (π / 2) y = (y : ℂ) * I + π / 2 := by simp [vl, add_comm]
  have e2 : vl (π / 2) (-y) = π / 2 - (y : ℂ) * I := by simp [vl, sub_eq_add_neg]
  have him : (Complex.cos (vl (π / 2) y)).im < 0 := by
    rw [cos_im', vl_re, vl_im, Real.sin_pi_div_two, one_mul]
    exact neg_neg_of_pos (Real.sinh_pos_iff.mpr hy)
  have hc : Complex.cos (vl (π / 2) (-y)) = -Complex.cos (vl (π / 2) y) := by
    rw [e1, e2, Complex.cos_pi_div_two_sub, Complex.cos_add_pi_div_two, neg_neg]
  have hs : Complex.sin (vl (π / 2) (-y)) = Complex.sin (vl (π / 2) y) := by
    rw [e1, e2, Complex.sin_pi_div_two_sub, Complex.sin_add_pi_div_two]
  unfold sF
  rw [hc, hs, neg_cpow_of_im_neg him]
  ring

/-- A continuous function on `[0, ∞)` with zero derivative on `(0, ∞)` is constant. -/
theorem eq_zero_of_deriv_zero {f : ℝ → ℂ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ y, 0 < y → HasDerivAt f 0 y) (h0 : f 0 = 0) : ∀ y, 0 ≤ y → f y = 0 := by
  intro y hy
  rcases hy.eq_or_lt with rfl | hy
  · exact h0
  have hconst : ∀ y₁, 0 < y₁ → y₁ ≤ y → f y₁ = f y := by
    intro y₁ h1 h2
    have := constant_of_has_deriv_right_zero (f := f) (a := y₁) (b := y)
      (hc.mono fun x hx => h1.le.trans hx.1)
      (fun x hx => (hd x (h1.trans_le hx.1)).hasDerivWithinAt) y ⟨h2, le_rfl⟩
    exact this.symm
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hc 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Tendsto f (𝓝[>] 0) (𝓝 (f y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hy] with y₁ hy₁
    exact (hconst y₁ hy₁.1 hy₁.2).symm
  rw [← tendsto_nhds_unique h1 h2, h0]

section Reflect

variable {α β κ : ℝ}

/-- **The gluing relation across the left cut.** -/
theorem uF_left_reflect (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hα : -κ ≤ α) (hβ : -κ ≤ β)
    (hα1 : α ≤ 1) (hβ1 : β ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    uF α β (vl 0 (-y)) = -cexp (-(π * I * α)) * uF α β (vl 0 y) := by
  have hπ := Real.pi_pos
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
  have hcu := continuousOn_uF hκ0 hκ1 hα hβ hα1 hβ1
  have hvc : ∀ s : ℝ, Continuous fun y : ℝ => vl 0 (s * y) := fun s => by
    unfold vl
    fun_prop
  have hcont : ContinuousOn
      (fun y : ℝ => uF α β (vl 0 (-y)) + cexp (-(π * I * α)) * uF α β (vl 0 y)) (Ici 0) := by
    refine ContinuousOn.add ?_ (continuousOn_const.mul ?_)
    · have : ContinuousOn (fun y : ℝ => uF α β (vl 0 (-1 * y))) (Ici 0) :=
        hcu.comp (hvc (-1)).continuousOn (fun y _ => vl_mem_cS h0mem _)
      simpa using this
    · have : ContinuousOn (fun y : ℝ => uF α β (vl 0 (1 * y))) (Ici 0) :=
        hcu.comp (hvc 1).continuousOn (fun y _ => vl_mem_cS h0mem _)
      simpa using this
  have key := eq_zero_of_deriv_zero hcont (fun y hy => ?_) (by simp [vl, uF_zero]) y hy
  · linear_combination key
  · have d1 := hasDerivAt_uF_vl α β (vl_mem_Sdom h0mem hy.ne')
    have d2 : HasDerivAt (fun y : ℝ => uF α β (vl 0 (-y))) (-(I * sF α β (vl 0 (-y)))) y := by
      have := (hasDerivAt_uF_vl α β (vl_mem_Sdom h0mem (neg_ne_zero.mpr hy.ne'))).scomp y
        (hasDerivAt_neg y)
      simpa [Function.comp_def] using this
    have d3 := d2.add (d1.const_mul (cexp (-(π * I * α))))
    convert d3 using 1
    rw [sF_left_reflect α β hy]
    ring

/-- **The gluing relation across the right cut.** -/
theorem uF_right_reflect (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hα : -κ ≤ α) (hβ : -κ ≤ β)
    (hα1 : α ≤ 1) (hβ1 : β ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    uF α β (vl (π / 2) (-y)) - uF α β (vl (π / 2) 0)
      = -cexp (π * I * β) * (uF α β (vl (π / 2) y) - uF α β (vl (π / 2) 0)) := by
  have hπ := Real.pi_pos
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  have hcu := continuousOn_uF hκ0 hκ1 hα hβ hα1 hβ1
  have hvc : ∀ s : ℝ, Continuous fun y : ℝ => vl (π / 2) (s * y) := fun s => by
    unfold vl
    fun_prop
  have hcont : ContinuousOn
      (fun y : ℝ => uF α β (vl (π / 2) (-y)) - uF α β (vl (π / 2) 0)
        + cexp (π * I * β) * (uF α β (vl (π / 2) y) - uF α β (vl (π / 2) 0))) (Ici 0) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_const)
      (continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const))
    · have : ContinuousOn (fun y : ℝ => uF α β (vl (π / 2) (-1 * y))) (Ici 0) :=
        hcu.comp (hvc (-1)).continuousOn (fun y _ => vl_mem_cS hmem _)
      simpa using this
    · have : ContinuousOn (fun y : ℝ => uF α β (vl (π / 2) (1 * y))) (Ici 0) :=
        hcu.comp (hvc 1).continuousOn (fun y _ => vl_mem_cS hmem _)
      simpa using this
  have key := eq_zero_of_deriv_zero hcont (fun y hy => ?_) (by simp) y hy
  · linear_combination key
  · have d1 := hasDerivAt_uF_vl α β (vl_mem_Sdom hmem hy.ne')
    have d2 : HasDerivAt (fun y : ℝ => uF α β (vl (π / 2) (-y)))
        (-(I * sF α β (vl (π / 2) (-y)))) y := by
      have := (hasDerivAt_uF_vl α β (vl_mem_Sdom hmem (neg_ne_zero.mpr hy.ne'))).scomp y
        (hasDerivAt_neg y)
      simpa [Function.comp_def] using this
    have d3 := (d2.sub_const (uF α β (vl (π / 2) 0))).add
      ((d1.sub_const (uF α β (vl (π / 2) 0))).const_mul (cexp (π * I * β)))
    convert d3 using 1
    rw [sF_right_reflect α β hy]
    ring

end Reflect

end Azurite.Fermat
