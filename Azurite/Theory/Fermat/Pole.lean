/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.LocalInverse

@[expose] public section

/-!
# Functions with a simple pole on the Fermat curve

`docs/schneider_beta_plan.md`, F7.2.  For `φ₁` in the open strip,
`hP φ₁ φ = 1/(sin²φ − sin²φ₁)` is the function `1/(x − ξ)` of the curve, `ξ = sin²φ₁`: it has a
simple pole at `φ₁` on every sheet and no other singularity.

* `eq_of_sin_sq_eq`: `sin²` separates a point of the open strip from the closed strip.
* `exists_bound_hP`: `hP φ₁` is bounded on the closed strip away from `φ₁`.
* `isForm_hP`: `φ ↦ hP φ₁ φ • dU g φ` is a form with `P g = {φ₁}`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- The function `1/(x − ξ)` with `x = sin²φ`, `ξ = sin²φ₁`. -/
noncomputable def hP (φ₁ φ : ℂ) : ℂ := (Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2)⁻¹

theorem eq_of_sin_sq_eq {φ φ₁ : ℂ} (hφ : φ ∈ cS) (hφ₁ : φ₁ ∈ oS)
    (h : Complex.sin φ ^ 2 = Complex.sin φ₁ ^ 2) : φ = φ₁ := by
  have hπ := Real.pi_pos
  have hcos : Complex.cos (2 * φ₁) = Complex.cos (2 * φ) := by
    rw [Complex.cos_two_mul, Complex.cos_two_mul, Complex.cos_sq', Complex.cos_sq', h]
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp hcos
  · have hre := congrArg Complex.re hk
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_re, intCast_re, intCast_im,
      ofReal_re, ofReal_im, mul_zero] at hre
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k := by
        by_contra hle
        push Not at hle
        nlinarith [hφ.1, hφ.2, hφ₁.1, hφ₁.2]
      have h2 : (k : ℝ) < 1 := by
        by_contra hle
        push Not at hle
        nlinarith [hφ.1, hφ.2, hφ₁.1, hφ₁.2]
      have h3 : (-1 : ℤ) < k := by exact_mod_cast h1
      have h4 : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0] at hk
    have : 2 * φ = 2 * φ₁ := by simpa using hk
    exact mul_left_cancel₀ two_ne_zero this
  · exfalso
    have hre := congrArg Complex.re hk
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, sub_re, intCast_re, intCast_im,
      ofReal_re, ofReal_im, mul_zero] at hre
    have h1 : (0 : ℝ) < k := by
      by_contra hle
      push Not at hle
      nlinarith [hφ.1, hφ.2, hφ₁.1, hφ₁.2]
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < k)
    nlinarith [hφ.1, hφ.2, hφ₁.1, hφ₁.2]

theorem sin_sq_sub_ne_zero {φ φ₁ : ℂ} (hφ : φ ∈ cS) (hφ₁ : φ₁ ∈ oS) (hne : φ ≠ φ₁) :
    Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2 ≠ 0 :=
  fun h => hne (eq_of_sin_sq_eq hφ hφ₁ (sub_eq_zero.mp h))

theorem continuousOn_hP {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS) : ContinuousOn (hP φ₁) (cS \ {φ₁}) := by
  unfold hP
  exact ContinuousOn.inv₀ (by fun_prop) fun φ hφ => sin_sq_sub_ne_zero hφ.1 hφ₁ hφ.2

theorem differentiableAt_hP {φ₁ φ : ℂ} (hφ₁ : φ₁ ∈ oS) (hφ : φ ∈ cS) (hne : φ ≠ φ₁) :
    DifferentiableAt ℂ (hP φ₁) φ := by
  unfold hP
  exact DifferentiableAt.inv (by fun_prop) (sin_sq_sub_ne_zero hφ hφ₁ hne)

/-- **The pole function is bounded away from its pole.** -/
theorem exists_bound_hP {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ cS, r ≤ dist φ φ₁ → ‖hP φ₁ φ‖ ≤ C := by
  -- far up and down the function is at most `1`
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ φ : ℂ, Y ≤ |φ.im| → ‖hP φ₁ φ‖ ≤ 1 := by
    obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ ‖Complex.sin φ₁ ^ 2‖ + 1 ≤ Y ^ 2 :=
      ⟨‖Complex.sin φ₁ ^ 2‖ + 1, by positivity, by
        have := norm_nonneg (Complex.sin φ₁ ^ 2)
        nlinarith⟩
    refine ⟨Y, hY0, fun φ hφ => ?_⟩
    have h1 : Y ^ 2 ≤ ‖Complex.sin φ‖ ^ 2 := by
      have h2 := abs_sinh_le_norm_sin φ
      have h3 : |φ.im| ≤ |Real.sinh φ.im| := by
        rw [Real.abs_sinh]
        exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
      have h4 : Y ≤ ‖Complex.sin φ‖ := hφ.trans (h3.trans h2)
      nlinarith
    have h5 : 1 ≤ ‖Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2‖ := by
      have := norm_sub_norm_le (Complex.sin φ ^ 2) (Complex.sin φ₁ ^ 2)
      rw [norm_pow] at this
      linarith
    rw [hP, norm_inv]
    exact inv_le_one_of_one_le₀ h5
  -- on the remaining compact set the function is continuous
  have hK : IsCompact (rectS Y \ ball φ₁ r) := (isCompact_rectS Y).diff isOpen_ball
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_hP hφ₁).mono fun φ hφ => ⟨rectS_subset_cS Y hφ.1, fun h => hφ.2 (by
      rw [mem_singleton_iff.mp h]
      exact mem_ball_self hr)⟩)
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun φ hφ hd => ?_⟩
  rcases le_or_gt Y |φ.im| with h | h
  · exact (hY φ h).trans (le_max_right _ _)
  · exact (hC φ ⟨mem_rectS.mpr ⟨hφ, h.le⟩, fun hb => not_lt.mpr hd (mem_ball.mp hb)⟩).trans
      (le_max_left _ _)

theorem hP_left (φ₁ : ℂ) (y : ℝ) : hP φ₁ (vl 0 (-y)) = hP φ₁ (vl 0 y) := by
  have : vl 0 (-y) = -vl 0 y := by simp [vl]
  rw [hP, hP, this, Complex.sin_neg, neg_sq]

theorem hP_right (φ₁ : ℂ) (y : ℝ) : hP φ₁ (vl (π / 2) (-y)) = hP φ₁ (vl (π / 2) y) := by
  have e1 : vl (π / 2) y = (y : ℂ) * I + π / 2 := by simp [vl, add_comm]
  have e2 : vl (π / 2) (-y) = π / 2 - (y : ℂ) * I := by simp [vl, sub_eq_add_neg]
  rw [hP, hP, e1, e2, Complex.sin_pi_div_two_sub, Complex.sin_add_pi_div_two]

theorem dist_vl_ge (t y : ℝ) (φ₁ : ℂ) : |t - φ₁.re| ≤ dist (vl t y) φ₁ := by
  rw [dist_eq_norm]
  have := Complex.abs_re_le_norm (vl t y - φ₁)
  simpa using this

/-- **The pole function times the differentials is a form.** -/
theorem exists_isForm_hP {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS) :
    ∃ (C ε₁ : ℝ), IsForm (N := N) (fun g φ => hP φ₁ φ • dU g φ) (fun _ => {φ₁})
      (fun y => C * mF (κN N) (2 / N) y) ε₁ := by
  have hπ := Real.pi_pos
  obtain ⟨ε₁, hε₁, hε₁a, hε₁b⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ 2 * ε₁ ≤ φ₁.re ∧ 2 * ε₁ ≤ π / 2 - φ₁.re :=
    ⟨min φ₁.re (π / 2 - φ₁.re) / 2, half_pos (lt_min hφ₁.1 (by linarith [hφ₁.2])),
      by linarith [min_le_left φ₁.re (π / 2 - φ₁.re)],
      by linarith [min_le_right φ₁.re (π / 2 - φ₁.re)]⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_hP hφ₁ hε₁
  have hF := isForm_dU (N := N)
  refine ⟨C, ε₁, ?_⟩
  refine
    { diff := fun g φ hφ => ?_
      cont := fun g => ?_
      hm := hF.hm.const_mul C
      hε := hε₁
      bound := fun g t ht hz y hy => ?_
      decay := fun δ hδ => ?_
      left := fun g y hy => ?_
      right := fun g y hy => ?_ }
  · have hne : φ ≠ φ₁ := fun h => hφ.2 (by simp [h])
    exact ((differentiableAt_hP hφ₁ (oS_subset_cS hφ.1) hne).smul
      ((differentiableOn_dU g).differentiableAt (isOpen_oS.mem_nhds hφ.1))).differentiableWithinAt
  · have h1 : ContinuousOn (hP φ₁) (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑({φ₁} : Finset ℂ))) :=
      (continuousOn_hP hφ₁).mono fun φ hφ => ⟨hφ.1, fun h => hφ.2 (Or.inr (by simpa using h))⟩
    have h2 : ContinuousOn (dU g) (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑({φ₁} : Finset ℂ))) :=
      (hF.cont g).mono fun φ hφ => ⟨hφ.1, fun h => hφ.2 (Or.inl (by simpa using h))⟩
    exact h1.smul h2
  · have hd : ε₁ ≤ dist (vl t y) φ₁ := by
      refine le_trans ?_ (dist_vl_ge t y φ₁)
      rcases hz with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    rw [norm_smul]
    have hb : ‖dU g (vl t y)‖ ≤ mF (κN N) (2 / N) y := by
      have := norm_dU_le g (vl_mem_cS ht y) (by rwa [vl_im])
      rwa [vl_im] at this
    exact mul_le_mul (hC _ (vl_mem_cS ht y) hd) hb (norm_nonneg _) hC0
  · obtain ⟨Y, hY⟩ := hF.decay (δ / (C + 1)) (by positivity)
    refine ⟨max Y (|φ₁.im| + ε₁), fun g t ht y hy => ?_⟩
    have hd : ε₁ ≤ dist (vl t y) φ₁ := by
      rw [dist_eq_norm]
      have h1 := Complex.abs_im_le_norm (vl t y - φ₁)
      simp only [sub_im, vl_im] at h1
      have h2 : |φ₁.im| + ε₁ ≤ |y| := (le_max_right _ _).trans hy
      have h3 := abs_sub_abs_le_abs_sub y φ₁.im
      linarith
    have h4 := hY g t ht y ((le_max_left _ _).trans hy)
    rw [norm_smul]
    calc ‖hP φ₁ (vl t y)‖ * ‖dU g (vl t y)‖ ≤ C * (δ / (C + 1)) :=
          mul_le_mul (hC _ (vl_mem_cS ht y) hd) h4 (norm_nonneg _) hC0
      _ = δ * (C / (C + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
      _ = δ := mul_one δ
  · simp only [hP_left, dU_left g hy, smul_neg]
  · simp only [hP_right, dU_right g hy, smul_neg]

theorem sin_ne_zero_of_mem_oS {φ : ℂ} (hφ : φ ∈ oS) : Complex.sin φ ≠ 0 := by
  have hπ := Real.pi_pos
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hre : φ.re = k * π := by
    rw [hk]
    simp
  have h1 : (0 : ℝ) < k := by
    by_contra hle
    push Not at hle
    nlinarith [hφ.1]
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < k)
  nlinarith [hφ.2]

theorem cos_ne_zero_of_mem_oS {φ : ℂ} (hφ : φ ∈ oS) : Complex.cos φ ≠ 0 := by
  have hπ := Real.pi_pos
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hre : φ.re = (2 * k + 1) * π / 2 := by
    rw [hk]
    simp
  rcases le_or_gt 0 k with h0 | h0
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h0
    nlinarith [hφ.2]
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [hφ.1]

theorem hasDerivAt_sin_sq_sub (φ₁ z : ℂ) :
    HasDerivAt (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2)
      (2 * Complex.sin z * Complex.cos z) z := by
  have := ((Complex.hasDerivAt_sin z).pow 2).sub_const (Complex.sin φ₁ ^ 2)
  simpa using this

namespace FermatTheta

variable {T : FermatTheta N}

theorem Aint_hP (e : Idx N → ℂ) (g : Grp N) (φ₁ : ℂ) {φ : ℂ} (hφ : φ ∈ Sdom) :
    T.Aint e (fun g φ => hP φ₁ φ • dU g φ) g φ
      = hP φ₁ φ * (deriv (T.mθ e g) φ / T.mθ e g φ) := by
  rw [(T.hasDerivAt_mθ e g hφ).deriv, Aint, ld, mθ]
  simp only [smul_apply, smul_eq_mul, map_smul]
  ring

/-- **The sum of `1/(x − ξ)` over the zeros of the theta function.** -/
theorem Good.pole_sum {e : Idx N → ℂ} (he : T.Good e) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS)
    (hne : ∀ g, T.mθ e g φ₁ ≠ 0) (Z : Grp N → Finset ℂ)
    (hZ : ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0) :
    (∑ g, ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * hP φ₁ s)
      + ∑ g, T.ld (U g φ₁ - e) (dU g φ₁) / (2 * Complex.sin φ₁ * Complex.cos φ₁)
      = I * ∑ g, T.ell ((PD N).cj g)
          (∫ y in Ioi (0 : ℝ), hP φ₁ (vl (π / 2) y) • dU g (vl (π / 2) y)) := by
  classical
  obtain ⟨C, ε₁, hform⟩ := exists_isForm_hP (N := N) hφ₁
  obtain ⟨S, hSdef⟩ : ∃ S : Grp N → Finset ℂ, S = fun g => insert φ₁ (Z g) := ⟨_, rfl⟩
  have hSmem : ∀ g s, s ∈ S g ↔ s = φ₁ ∨ s ∈ Z g := fun g s => by
    rw [hSdef]
    exact Finset.mem_insert
  have hS : ∀ g, ∀ s ∈ S g, s ∈ oS := fun g s hs => by
    rcases (hSmem g s).mp hs with rfl | h
    · exact hφ₁
    · exact ((hZ g s).mp h).1
  have hrad : ∀ g, ∃ R : ℂ → ℝ, ∀ s ∈ S g, 0 < R s ∧ ball s (R s) ⊆ oS ∧
      ∀ t ∈ S g, t ≠ s → R s ≤ dist t s := fun g => exists_radii (S g) (hS g)
  choose R hR using hrad
  have hmaster := T.master he hform S hS
    (fun g => by
      intro x hx
      exact (hSmem g x).mpr (Or.inl (Finset.mem_singleton.mp hx)))
    (fun g φ hφ h0 => (hSmem g φ).mpr (Or.inr ((hZ g φ).mpr ⟨hφ, h0⟩))) R hR
  rw [← hmaster]
  have hnot : ∀ g, φ₁ ∉ Z g := fun g h => hne g ((hZ g φ₁).mp h).2
  have hsplit : ∀ g, ∑ s ∈ S g, residue (T.Aint e (fun g φ => hP φ₁ φ • dU g φ) g) s (R g s)
      = T.ld (U g φ₁ - e) (dU g φ₁) / (2 * Complex.sin φ₁ * Complex.cos φ₁)
        + ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * hP φ₁ s := by
    intro g
    rw [hSdef, Finset.sum_insert (hnot g)]
    have hS' : ∀ s, s ∈ insert φ₁ (Z g) ↔ s ∈ S g := fun s => by rw [hSdef]
    congr 1
    · -- the pole
      obtain ⟨hR0, hRb, hRd⟩ := hR g φ₁ ((hSmem g φ₁).mpr (Or.inl rfl))
      have hsph : sphere φ₁ (R g φ₁ / 2) ⊆ oS := fun z hz =>
        hRb (by rw [mem_ball, mem_sphere.mp hz]; linarith)
      have hmne : ∀ z ∈ ball φ₁ (R g φ₁), T.mθ e g z ≠ 0 := by
        intro z hz h0
        have hzS : z ∈ S g := (hSmem g z).mpr (Or.inr ((hZ g z).mpr ⟨hRb hz, h0⟩))
        have hzne : z ≠ φ₁ := by
          rintro rfl
          exact hne g h0
        exact absurd (mem_ball.mp hz) (not_lt.mpr (hRd z hzS hzne))
      rw [residue_congr hR0.le (f' := fun z =>
        (deriv (T.mθ e g) z / T.mθ e g z / (2 * Complex.sin z * Complex.cos z))
          * (deriv (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) z
            / (Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2))) fun z hz => by
          have hzo := hsph hz
          have h1 := sin_ne_zero_of_mem_oS hzo
          have h2 := cos_ne_zero_of_mem_oS hzo
          simp only []
          rw [T.Aint_hP e g φ₁ (mem_Sdom_of_mem_oS hzo), (hasDerivAt_sin_sq_sub φ₁ z).deriv, hP]
          field_simp]
      have hfd : Differentiable ℂ fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2 :=
        fun z => (hasDerivAt_sin_sq_sub φ₁ z).differentiableAt
      have hgan : AnalyticAt ℂ (dslope (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) φ₁)
          φ₁ :=
        ((differentiableOn_dslope (s := univ) univ_mem).mpr hfd.differentiableOn).analyticAt
          univ_mem
      have h := residue_mul_logDeriv_of_differentiableOn (n := 1) hR0
        (f := fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2)
        (φ := fun z => deriv (T.mθ e g) z / T.mθ e g z / (2 * Complex.sin z * Complex.cos z))
        hfd.differentiableOn
        (fun z hz => sin_sq_sub_ne_zero
          (oS_subset_cS (hRb (by rw [mem_ball, dist_eq_norm]; exact hz.2))) hφ₁ (by
            rintro rfl
            have := hz.1
            simp at this))
        (fun z hz => by
          have hzo := hRb hz
          have hd1 : DifferentiableAt ℂ (deriv (T.mθ e g)) z :=
            ((T.differentiableOn_mθ e g).deriv isOpen_oS).differentiableAt
              (isOpen_oS.mem_nhds hzo)
          have hd2 : DifferentiableAt ℂ (T.mθ e g) z :=
            (T.differentiableOn_mθ e g).differentiableAt (isOpen_oS.mem_nhds hzo)
          have h2sc : 2 * Complex.sin z * Complex.cos z ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (sin_ne_zero_of_mem_oS hzo))
              (cos_ne_zero_of_mem_oS hzo)
          have hd3 : DifferentiableAt ℂ (fun z => 2 * Complex.sin z * Complex.cos z) z := by
            fun_prop
          exact ((hd1.div hd2 (hmne z hz)).div hd3 h2sc).differentiableWithinAt)
        hgan
        (by
          rw [dslope_same, (hasDerivAt_sin_sq_sub φ₁ φ₁).deriv]
          exact mul_ne_zero (mul_ne_zero two_ne_zero (sin_ne_zero_of_mem_oS hφ₁))
            (cos_ne_zero_of_mem_oS hφ₁))
        (Eventually.of_forall fun z => by
          have := sub_smul_dslope (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) φ₁ z
          simp only [smul_eq_mul, sub_self, sub_zero] at this
          rw [zpow_one, this])
      rw [h, (T.hasDerivAt_mθ e g (mem_Sdom_of_mem_oS hφ₁)).deriv, ld, mθ]
      simp only [smul_apply, smul_eq_mul, Int.cast_one, one_mul]
      ring
    · -- the zeros
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsS : s ∈ S g := (hSmem g s).mpr (Or.inr hs)
      obtain ⟨hR0, hRb, hRd⟩ := hR g s hsS
      have hso := hS g s hsS
      have hsne : s ≠ φ₁ := by
        rintro rfl
        exact hnot g hs
      have hsph : sphere s (R g s / 2) ⊆ oS := fun z hz =>
        hRb (by rw [mem_ball, mem_sphere.mp hz]; linarith)
      rw [residue_congr hR0.le (f' := fun z => hP φ₁ z * (deriv (T.mθ e g) z / T.mθ e g z))
        fun z hz => T.Aint_hP e g φ₁ (mem_Sdom_of_mem_oS (hsph hz))]
      have han : AnalyticAt ℂ (T.mθ e g) s :=
        (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS s hso
      obtain ⟨h, hh, hh0, hfac⟩ := exists_factor_of_analyticOrderAt han
        ((he.finite_zeros g).2 s hso)
      have hann : annulus s 0 (R g s) ⊆ oS := fun z hz =>
        hRb (by rw [mem_ball, dist_eq_norm]; exact hz.2)
      have := residue_mul_logDeriv_of_differentiableOn hR0
        ((T.differentiableOn_mθ e g).mono hann)
        (fun z hz h0 => by
          have hzS : z ∈ S g := (hSmem g z).mpr (Or.inr ((hZ g z).mpr ⟨hann hz, h0⟩))
          have hne' : z ≠ s := by
            rintro rfl
            have := hz.1
            simp at this
          have := hRd z hzS hne'
          rw [dist_eq_norm] at this
          linarith [hz.2])
        (φ := hP φ₁)
        (fun z hz => (differentiableAt_hP hφ₁ (oS_subset_cS (hRb hz)) (by
          intro hzφ
          rw [hzφ] at hz
          exact absurd (mem_ball.mp hz) (not_lt.mpr
            (hRd φ₁ ((hSmem g φ₁).mpr (Or.inl rfl)) (Ne.symm hsne))))).differentiableWithinAt)
        hh hh0 hfac
      rw [this]
      simp
  simp only [hsplit, Finset.sum_add_distrib]
  ring

end FermatTheta

end Azurite.Fermat
