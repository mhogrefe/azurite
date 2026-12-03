/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Periods

@[expose] public section

/-!
# The forms of the conjugate character

`docs/schneider_beta_plan.md`, F8.1–F8.2.  For an index `k = (r, s)` of a differential of the
first kind, `fS k = sF(−α_k, −β_k) = 2 sin^{1−2r/N} cos^{1−2s/N}` is the integrand of the
differential `x^{−r/N}(1−x)^{−s/N}dx` of the conjugate character `conj χ_k`.

* `norm_fS_le`: `‖fS k φ‖ ≤ mF·(|sin φ|² + |cos φ|²)`.
* **`exists_isForm_fS`**: `σ_g(φ) = (conj χ_k(g)·fS k φ·hP φ₁ φ) • v` is a form, with a simple
  pole at `φ₁` on every sheet.
* **`sum_conj_chi_ell_cj`**: `Σ_g conj χ_k(g)·ell (cj g) v = 0`: the right-hand side of the
  master formula vanishes for these forms (orthogonality; this uses the Hermitian
  normalization of the theta function).
* `ell_lam_single`: the quasi-periods `ell (lam g) (e_k)` of the logarithmic derivatives.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- The integrand of the conjugate character. -/
noncomputable def fS (k : Idx N) (φ : ℂ) : ℂ := sF (-eα k) (-eβ k) φ

omit [NeZero N] in
theorem differentiableAt_fS (k : Idx N) {φ : ℂ} (hφ : φ ∈ Sdom) :
    DifferentiableAt ℂ (fS k) φ :=
  (differentiableOn_sF _ _).differentiableAt (isOpen_Sdom.mem_nhds hφ)

theorem exists_mF_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, 1 < Y ∧ ∀ y : ℝ, Y ≤ |y| → mF (κN N) (2 / N) y ≤ δ := by
  have hN : 0 < 2 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  have h1 : Tendsto (fun Y : ℝ => 32 * Real.exp (-(2 / (N : ℝ) * Y))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hN))).const_mul 32
    simpa using this
  obtain ⟨Y, hY⟩ := ((h1.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 1)).exists
  refine ⟨Y, hY.2, fun y hy => ?_⟩
  unfold mF
  simp only [show ¬|y| ≤ 1 from by push Not; linarith [hY.2], ↓reduceIte]
  have h3 : Real.exp (-(2 / (N : ℝ) * |y|)) ≤ Real.exp (-(2 / (N : ℝ) * Y)) := by
    rw [Real.exp_le_exp]
    nlinarith
  linarith [hY.1]

/-- The integrand of the conjugate character against the majorant. -/
theorem norm_fS_le (k : Idx N) {φ : ℂ} (hφ : φ ∈ cS) (hy : φ.im ≠ 0) :
    ‖fS k φ‖ ≤ mF (κN N) (2 / N) φ.im * (‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2) := by
  have hN := natCast_pos' (N := N)
  have hS : φ ∈ Sdom := by
    have hπ := Real.pi_pos
    exact ⟨by linarith [hφ.1], by linarith [hφ.2], Or.inl hy⟩
  have hs : 0 < ‖Complex.sin φ‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (sin_mem_slitPlane hS))
  have hc : 0 < ‖Complex.cos φ‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (cos_mem_slitPlane hS))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = ea k + eb k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (N : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have ha₀N : u + u ≤ a₀ := by
    rw [ha₀, hu]
    exact add_le_add (inv_le_ea k) (inv_le_eb k)
  have ha₀1 : a₀ ≤ 1 - u := by
    rw [ha₀, hu]
    exact ea_add_eb_le k
  have hκu : κN N = 1 - u := by rw [hu, κN]
  have h2u : 2 / (N : ℝ) = u + u := by
    rw [hu]
    ring
  have hea := ea_pos k
  have heb := eb_pos k
  have hlt := ea_add_eb_lt_one k
  -- the part with negative exponents
  have h1 : 2 * ‖Complex.sin φ‖ ^ (-a₀) * ‖Complex.cos φ‖ ^ (-a₀) ≤ mF (κN N) (2 / N) φ.im := by
    have h := norm_sF_le_mF (α := -a₀) (β := -a₀) κN_nonneg κN_lt_one.le
      (by rw [hκu]; linarith) (by rw [hκu]; linarith) (by linarith) (by linarith)
      (by linarith) hφ hy
    rw [norm_sF] at h
    refine h.trans (mF_anti ?_ _)
    rw [h2u]
    linarith
  -- the part with nonnegative exponents
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max ‖Complex.sin φ‖ ‖Complex.cos φ‖ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ lt_max_of_lt_left hs
  have h2 : ‖Complex.sin φ‖ ^ (1 - ea k + eb k) * ‖Complex.cos φ‖ ^ (1 - eb k + ea k)
      ≤ ‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2 := by
    have h3 : ‖Complex.sin φ‖ ^ (1 - ea k + eb k) ≤ m ^ (1 - ea k + eb k) :=
      Real.rpow_le_rpow hs.le (hm ▸ le_max_left _ _) (by linarith)
    have h4 : ‖Complex.cos φ‖ ^ (1 - eb k + ea k) ≤ m ^ (1 - eb k + ea k) :=
      Real.rpow_le_rpow hc.le (hm ▸ le_max_right _ _) (by linarith)
    have h5 : m ^ (1 - ea k + eb k) * m ^ (1 - eb k + ea k) = m ^ 2 := by
      rw [← Real.rpow_add hm0, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have h6 : m ^ 2 ≤ ‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2 := by
      rw [hm]
      rcases max_cases ‖Complex.sin φ‖ ‖Complex.cos φ‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
        nlinarith [sq_nonneg ‖Complex.sin φ‖, sq_nonneg ‖Complex.cos φ‖]
    calc _ ≤ m ^ (1 - ea k + eb k) * m ^ (1 - eb k + ea k) :=
          mul_le_mul h3 h4 (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hm0.le _)
      _ = m ^ 2 := h5
      _ ≤ _ := h6
  have h7 : ‖fS k φ‖ = (2 * ‖Complex.sin φ‖ ^ (-a₀) * ‖Complex.cos φ‖ ^ (-a₀))
      * (‖Complex.sin φ‖ ^ (1 - ea k + eb k) * ‖Complex.cos φ‖ ^ (1 - eb k + ea k)) := by
    rw [fS, norm_sF]
    have e1 : -eα k = -a₀ + (1 - ea k + eb k) := by
      rw [ha₀]
      unfold eα
      ring
    have e2 : -eβ k = -a₀ + (1 - eb k + ea k) := by
      rw [ha₀]
      unfold eβ
      ring
    rw [e1, e2, Real.rpow_add hs, Real.rpow_add hc]
    ring
  rw [h7]
  exact mul_le_mul h1 h2 (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hc.le _))
    (mF_nonneg _ _ _)

/-- `(|sin|² + |cos|²)·|hP|` is bounded away from the pole. -/
theorem exists_bound_sq_hP {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ cS, r ≤ dist φ φ₁ →
      (‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2) * ‖hP φ₁ φ‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_hP hφ₁ hr
  refine ⟨C + 2 + 2 * ‖Complex.sin φ₁ ^ 2‖ * C, by positivity, fun φ hφ hd => ?_⟩
  have h1 := hC φ hφ hd
  have hne : φ ≠ φ₁ := fun h => by
    rw [h, dist_self] at hd
    linarith
  have h0 := sin_sq_sub_ne_zero hφ hφ₁ hne
  have hpos : 0 < ‖Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2‖ := norm_pos_iff.mpr h0
  have hP1 : ‖hP φ₁ φ‖ * ‖Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2‖ = 1 := by
    rw [hP, norm_inv, inv_mul_cancel₀ hpos.ne']
  have hs2 : ‖Complex.sin φ‖ ^ 2 ≤ ‖Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2‖
      + ‖Complex.sin φ₁ ^ 2‖ := by
    rw [← norm_pow]
    have := norm_add_le (Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2) (Complex.sin φ₁ ^ 2)
    rwa [sub_add_cancel] at this
  have hc2 : ‖Complex.cos φ‖ ^ 2 ≤ 1 + ‖Complex.sin φ‖ ^ 2 := by
    rw [← norm_pow, Complex.cos_sq', ← norm_pow]
    have := norm_sub_le (1 : ℂ) (Complex.sin φ ^ 2)
    rwa [norm_one] at this
  have hP0 := norm_nonneg (hP φ₁ φ)
  have h2 : ‖Complex.sin φ‖ ^ 2 * ‖hP φ₁ φ‖ ≤ 1 + ‖Complex.sin φ₁ ^ 2‖ * C := by
    calc ‖Complex.sin φ‖ ^ 2 * ‖hP φ₁ φ‖
        ≤ (‖Complex.sin φ ^ 2 - Complex.sin φ₁ ^ 2‖ + ‖Complex.sin φ₁ ^ 2‖) * ‖hP φ₁ φ‖ :=
          mul_le_mul_of_nonneg_right hs2 hP0
      _ = 1 + ‖Complex.sin φ₁ ^ 2‖ * ‖hP φ₁ φ‖ := by rw [add_mul, mul_comm, hP1]
      _ ≤ 1 + ‖Complex.sin φ₁ ^ 2‖ * C := by
          have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (Complex.sin φ₁ ^ 2))
          linarith
  calc (‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2) * ‖hP φ₁ φ‖
      ≤ (1 + 2 * ‖Complex.sin φ‖ ^ 2) * ‖hP φ₁ φ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hP0
    _ = ‖hP φ₁ φ‖ + 2 * (‖Complex.sin φ‖ ^ 2 * ‖hP φ₁ φ‖) := by ring
    _ ≤ C + 2 + 2 * ‖Complex.sin φ₁ ^ 2‖ * C := by linarith

theorem conj_psi_fst_mul (k : Idx N) :
    (starRingEnd ℂ) (psi k.1.1) * cexp (π * I * eα k) = -1 := by
  have h := congrArg (starRingEnd ℂ) (psi_fst_mul k)
  rw [map_mul, map_neg, ← Complex.exp_conj, map_one] at h
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I] at h
  have e : -((π : ℂ) * -I * (eα k : ℂ)) = π * I * eα k := by ring
  rw [e] at h
  linear_combination -h

theorem conj_psi_neg_snd_mul (k : Idx N) :
    (starRingEnd ℂ) (psi (-k.1.2)) * cexp (-(π * I * eβ k)) = -1 := by
  have h := congrArg (starRingEnd ℂ) (psi_neg_snd_mul k)
  rw [map_mul, map_neg, ← Complex.exp_conj, map_one] at h
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at h
  have e : (π : ℂ) * -I * (eβ k : ℂ) = -(π * I * eβ k) := by ring
  rw [e] at h
  linear_combination -h

omit [NeZero N] in
theorem fS_left (k : Idx N) {y : ℝ} (hy : 0 < y) :
    fS k (vl 0 (-y)) = cexp (π * I * eα k) * fS k (vl 0 y) := by
  rw [fS, sF_left_reflect _ _ hy]
  congr 2
  push_cast
  ring

omit [NeZero N] in
theorem fS_right (k : Idx N) {y : ℝ} (hy : 0 < y) :
    fS k (vl (π / 2) (-y)) = cexp (-(π * I * eβ k)) * fS k (vl (π / 2) y) := by
  rw [fS, sF_right_reflect _ _ hy]
  congr 2
  push_cast
  ring

/-- **The forms of the conjugate character with a simple pole.** -/
theorem exists_isForm_fS (k : Idx N) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS) (v : Idx N → ℂ) :
    ∃ (C ε₁ : ℝ), IsForm (N := N)
      (fun g φ => ((starRingEnd ℂ) (chi k g) * (fS k φ * hP φ₁ φ)) • v) (fun _ => {φ₁})
      (fun y => C * mF (κN N) (2 / N) y) ε₁ := by
  have hπ := Real.pi_pos
  obtain ⟨ε₁, hε₁, hε₁a, hε₁b⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ 2 * ε₁ ≤ φ₁.re ∧ 2 * ε₁ ≤ π / 2 - φ₁.re :=
    ⟨min φ₁.re (π / 2 - φ₁.re) / 2, half_pos (lt_min hφ₁.1 (by linarith [hφ₁.2])),
      by linarith [min_le_left φ₁.re (π / 2 - φ₁.re)],
      by linarith [min_le_right φ₁.re (π / 2 - φ₁.re)]⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_sq_hP hφ₁ hε₁
  have hN : 0 < 2 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  have hmain : ∀ (g : Grp N) (φ : ℂ), φ ∈ cS → φ.im ≠ 0 → ε₁ ≤ dist φ φ₁ →
      ‖((starRingEnd ℂ) (chi k g) * (fS k φ * hP φ₁ φ)) • v‖
        ≤ C * ‖v‖ * mF (κN N) (2 / N) φ.im := by
    intro g φ hφ hy hd
    rw [norm_smul, norm_mul, norm_mul, RCLike.norm_conj, norm_chi, one_mul]
    have h1 := norm_fS_le k hφ hy
    have h2 := hC φ hφ hd
    have h3 : ‖fS k φ‖ * ‖hP φ₁ φ‖ ≤ mF (κN N) (2 / N) φ.im * C := by
      calc ‖fS k φ‖ * ‖hP φ₁ φ‖
          ≤ mF (κN N) (2 / N) φ.im * (‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2)
            * ‖hP φ₁ φ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = mF (κN N) (2 / N) φ.im
            * ((‖Complex.sin φ‖ ^ 2 + ‖Complex.cos φ‖ ^ 2) * ‖hP φ₁ φ‖) := by ring
        _ ≤ mF (κN N) (2 / N) φ.im * C := mul_le_mul_of_nonneg_left h2 (mF_nonneg _ _ _)
    calc ‖fS k φ‖ * ‖hP φ₁ φ‖ * ‖v‖ ≤ mF (κN N) (2 / N) φ.im * C * ‖v‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
      _ = _ := by ring
  refine ⟨C * ‖v‖, ε₁, ?_⟩
  refine
    { diff := fun g φ hφ => ?_
      cont := fun g => ?_
      hm := (integrable_mF κN_lt_one hN).const_mul _
      hε := hε₁
      bound := fun g t ht hz y hy => ?_
      decay := fun δ hδ => ?_
      left := fun g y hy => ?_
      right := fun g y hy => ?_ }
  · have hne : φ ≠ φ₁ := fun h => hφ.2 (by simp [h])
    exact (((differentiableAt_fS k (mem_Sdom_of_mem_oS hφ.1)).mul
      (differentiableAt_hP hφ₁ (oS_subset_cS hφ.1) hne)).const_mul _).smul_const v
      |>.differentiableWithinAt
  · intro φ hφ
    have hS : φ ∈ Sdom := mem_Sdom_of_mem_cS hφ.1 (fun h => hφ.2 (Or.inl (Or.inl h)))
      (fun h => hφ.2 (Or.inl (Or.inr h)))
    have hne : φ ≠ φ₁ := fun h => hφ.2 (Or.inr (by simp [h]))
    exact (((differentiableAt_fS k hS).mul (differentiableAt_hP hφ₁ hφ.1 hne)).const_mul
      _).smul_const v |>.continuousAt.continuousWithinAt
  · have hd : ε₁ ≤ dist (vl t y) φ₁ := by
      refine le_trans ?_ (dist_vl_ge t y φ₁)
      rcases hz with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    have := hmain g (vl t y) (vl_mem_cS ht y) (by rwa [vl_im]) hd
    rwa [vl_im] at this
  · obtain ⟨Y, hY1, hY⟩ := exists_mF_le (N := N) (δ := δ / (C * ‖v‖ + 1))
      (by positivity)
    refine ⟨max Y (|φ₁.im| + ε₁), fun g t ht y hy => ?_⟩
    have hyY : Y ≤ |y| := (le_max_left _ _).trans hy
    have hy0 : y ≠ 0 := fun h => by
      rw [h, abs_zero] at hyY
      linarith
    have hd : ε₁ ≤ dist (vl t y) φ₁ := by
      rw [dist_eq_norm]
      have h1 := Complex.abs_im_le_norm (vl t y - φ₁)
      simp only [sub_im, vl_im] at h1
      have h2 : |φ₁.im| + ε₁ ≤ |y| := (le_max_right _ _).trans hy
      have h3 := abs_sub_abs_le_abs_sub y φ₁.im
      linarith
    have h4 := hmain g (vl t y) (vl_mem_cS ht y) (by rwa [vl_im]) hd
    rw [vl_im] at h4
    have h5 := hY y hyY
    have hCv : 0 ≤ C * ‖v‖ := by positivity
    calc _ ≤ C * ‖v‖ * mF (κN N) (2 / N) y := h4
      _ ≤ C * ‖v‖ * (δ / (C * ‖v‖ + 1)) := mul_le_mul_of_nonneg_left h5 hCv
      _ = δ * (C * ‖v‖ / (C * ‖v‖ + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
      _ = δ := mul_one δ
  · simp only [chi_add_one_zero, map_mul, fS_left k hy, hP_left]
    rw [← neg_smul]
    congr 1
    linear_combination ((starRingEnd ℂ) (chi k g) * fS k (vl 0 y) * hP φ₁ (vl 0 y))
      * conj_psi_fst_mul k
  · simp only [chi_sub_zero_one, map_mul, fS_right k hy, hP_right]
    rw [← neg_smul]
    congr 1
    linear_combination
      ((starRingEnd ℂ) (chi k g) * fS k (vl (π / 2) y) * hP φ₁ (vl (π / 2) y))
        * conj_psi_neg_snd_mul k

end Azurite.Fermat
