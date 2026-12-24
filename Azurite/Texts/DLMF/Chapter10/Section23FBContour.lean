/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Hankel
public import Azurite.Texts.DLMF.Chapter10.Section21Lommel
public import Azurite.Texts.DLMF.Chapter10.Section21Rho

@[expose] public section

/-!
# DLMF §10.23(iii): the Fourier–Bessel kernel as a contour integral

For `g(z) = z^{1/2}J_ν(xz)z^{1/2}J_ν(tz)H^{(1)}_ν(z)/J_ν(z)` (up to the constant `√(xt)`; `fbG`) the
residue at a zero `j` of `J_ν` is `−(i/π)ρ_j`, `ρ_j = 2√(xt)J_ν(jx)J_ν(jt)/J_{ν+1}(j)²`. Subtracting
`∑ res·2z/(z² − j²)` and integrating around the quarter disk of radius `R` (`fb_contour`):

`∑_{j<R} ρ_j = ∫₀^R √(xt)sJ_ν(xs)J_ν(ts)ds + Re ∫_{arc} g`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- Finitely many removable singularities. -/
theorem exists_removable {F : ℂ → ℂ} (Z : Finset ℂ)
    (h : ∀ c ∈ Z, (∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ F z) ∧
      Tendsto (fun z => (z - c) * F z) (𝓝[≠] c) (𝓝 0)) :
    ∃ G : ℂ → ℂ, (∀ z ∉ Z, G z = F z) ∧ (∀ z ∉ Z, DifferentiableAt ℂ F z → DifferentiableAt ℂ G z) ∧
      ∀ c ∈ Z, DifferentiableAt ℂ G c := by
  classical
  set G : ℂ → ℂ := fun z => if z ∈ Z then limUnder (𝓝[≠] z) F else F z with hG
  have hout : ∀ z ∉ Z, G z = F z := fun z hz => by simp only [hG]; rw [ite_eq_right hz]
  refine ⟨G, hout, fun z hz hF => ?_, fun c hc => ?_⟩
  · refine hF.congr_of_eventuallyEq ?_
    filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hz)] with w hw
    exact hout w (by simpa using hw)
  · obtain ⟨h1, h2⟩ := h c hc
    have h3 : ∀ᶠ z in 𝓝[≠] c, z ∉ Z := by
      have h4 : ((Z.erase c : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 c :=
        (Z.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with z hz hzc hzZ
      exact hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzc, hzZ⟩))
    have h5 : (fun z => F z - F c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
      refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz h0
        exact absurd (inv_eq_zero.1 h0) (sub_ne_zero.2 hz)
      · have h6 : Tendsto (fun z => (z - c) * F c) (𝓝[≠] c) (𝓝 0) := by
          have : ContinuousAt (fun z => (z - c) * F c) c := by fun_prop
          have h7 := this.tendsto
          simp only [sub_self, zero_mul] at h7
          exact h7.mono_left nhdsWithin_le_nhds
        have h8 := h2.sub h6
        rw [sub_zero] at h8
        refine h8.congr fun z => ?_
        rw [div_inv_eq_mul]; ring
    set s : Set ℂ := insert c {z | DifferentiableAt ℂ F z}
    have hs : s ∈ 𝓝 c := by
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz
      by_cases hzc : z = c
      · exact Or.inl hzc
      · exact Or.inr (hz hzc)
    have h9 := Complex.differentiableOn_update_limUnder_of_isLittleO hs (f := F) (fun z hz => by
      rcases hz.1 with e | e
      · exact absurd e hz.2
      · exact DifferentiableAt.differentiableWithinAt e) h5
    refine (h9.differentiableAt hs).congr_of_eventuallyEq ?_
    have h10 : ∀ᶠ z in 𝓝 c, z ≠ c → z ∉ Z := eventually_nhdsWithin_iff.1 h3
    filter_upwards [h10] with z hz
    by_cases hzc : z = c
    · subst hzc
      rw [Function.update_self]; simp only [hG]; rw [ite_eq_left hc]
    · rw [Function.update_of_ne hzc]; exact hout z (hz hzc)

/-- `Im ∫_{arc} 2z/(z² − j²)dz = π`, `0 < j < R`. -/
theorem quarter_log {R j : ℝ} (hj : 0 < j) (hjR : j < R) :
    ContinuousOn (fun θ : ℝ => I * arcPt R θ * (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2)))
      (Icc 0 (π / 2)) ∧
    (∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ *
      (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2))).im = π := by
  have hπ := Real.pi_pos
  have hR : 0 < R := hj.trans hjR
  have hc := continuous_arcPt R
  have hne : ∀ θ, arcPt R θ ^ 2 - (j : ℂ) ^ 2 ≠ 0 := fun θ h => by
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_pow, norm_pow, norm_arcPt hR.le, norm_real, Real.norm_of_nonneg hj.le] at h1
    exact (pow_lt_pow_left₀ hjR hj.le two_ne_zero).ne h1.symm
  have hcont : Continuous fun θ : ℝ => I * arcPt R θ * (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2)) :=
    (continuous_const.mul hc).mul ((continuous_const.mul hc).div (by fun_prop) hne)
  refine ⟨hcont.continuousOn, ?_⟩
  set W : ℝ → ℂ := fun θ => -I * (arcPt R θ ^ 2 - (j : ℂ) ^ 2) with hW
  have hsq : ∀ θ, arcPt R θ ^ 2 = (R ^ 2 : ℝ) * cexp ((2 * θ : ℝ) * I) := fun θ => by
    rw [arcPt, mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  have hWs : ∀ θ ∈ Icc (0 : ℝ) (π / 2), W θ ∈ slitPlane := fun θ hθ => by
    have h1 : (W θ).re = R ^ 2 * Real.sin (2 * θ) := by
      have : (W θ).re = (arcPt R θ ^ 2).im := by
        simp only [hW]; rw [← ofReal_pow]; simp [mul_re, -ofReal_pow]
      rw [this, hsq, im_ofReal_mul, exp_ofReal_mul_I_im]
    have h2 : (W θ).im = -(R ^ 2 * Real.cos (2 * θ) - j ^ 2) := by
      have : (W θ).im = -((arcPt R θ ^ 2).re - j ^ 2) := by
        simp only [hW]; rw [← ofReal_pow]; simp [mul_im, -ofReal_pow]
      rw [this, hsq, re_ofReal_mul, exp_ofReal_mul_I_re]
    rw [mem_slitPlane_iff]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * θ) (by linarith [hθ.1])
      (by linarith [hθ.2])
    rcases hs.eq_or_lt with h0 | h0
    · right
      intro h3
      have : W θ = 0 := Complex.ext (by rw [h1, ← h0, mul_zero]; rfl) h3
      exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (hne θ) this
    · left; rw [h1]; positivity
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun θ => log (W θ))
      (I * arcPt R θ * (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2))) θ := fun θ hθ => by
    rw [uIcc_of_le (by positivity)] at hθ
    have h1 : HasDerivAt W (-I * (2 * arcPt R θ * (I * arcPt R θ))) θ := by
      have := (((hasDerivAt_arcPt R θ).pow 2).sub_const ((j : ℂ) ^ 2)).const_mul (-I)
      refine this.congr_deriv ?_
      push_cast; ring
    refine (h1.clog_real (hWs θ hθ)).congr_deriv ?_
    have := hne θ
    have := I_ne_zero
    simp only [hW]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have e1 : W (π / 2) = ((R ^ 2 + j ^ 2 : ℝ) : ℂ) * I := by
    simp only [hW]; rw [hsq, show 2 * (π / 2) = π by ring, Complex.exp_pi_mul_I]; push_cast; ring
  have e2 : W 0 = ((R ^ 2 - j ^ 2 : ℝ) : ℂ) * (-I) := by
    simp only [hW]; rw [hsq, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  have hp : 0 < R ^ 2 - j ^ 2 := by nlinarith
  rw [e1, e2, sub_im, log_im, log_im, arg_real_mul _ (by positivity), arg_real_mul _ hp, arg_I,
    arg_neg_I]
  ring

/-! ### The integrand -/

noncomputable def fbG (ν x t : ℝ) (z : ℂ) : ℂ := sJ ν (x * z) * sJ ν (t * z) * sH ν z / sJ ν z

theorem half_cpow_ne {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h hz

theorem sJ_eq_zero_iff (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : sJ ν z = 0 ↔ besselJ ν z = 0 := by
  rw [sJ, mul_eq_zero, or_iff_right (half_cpow_ne hz)]

theorem fbG_eq (ν : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    fbG ν x t z = ((√x * √t : ℝ) : ℂ) * z * (besselJ ν (x * z) * besselJ ν (t * z)) *
      (hankelH1 ν z / besselJ ν z) := by
  rw [fbG, mul_div_assoc, sH, sJ, sJ, sJ, mul_div_mul_left _ _ (half_cpow_ne hz), ← half_cpow_mul hx ht hz]
  ring

theorem fbG_imag (ν : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {s : ℝ} (hs : 0 < s) :
    (I * fbG ν x t (I * s)).re = 0 := by
  obtain ⟨j1, h1⟩ := besselJ_I_mul_real ν (mul_pos hx hs)
  obtain ⟨j2, h2⟩ := besselJ_I_mul_real ν (mul_pos ht hs)
  obtain ⟨j3, h3⟩ := besselJ_I_mul_real ν hs
  obtain ⟨k, -, hk⟩ := hankelH1_I_mul_real ν hs
  have e : ∀ c : ℝ, (c : ℂ) * (I * s) = I * ((c * s : ℝ) : ℂ) := fun c => by push_cast; ring
  rw [fbG_eq ν hx ht (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hs.ne')), e x, e t, h1, h2, h3, hk]
  set E := cexp (ν * π * I / 2) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  rw [show cexp (-(ν * π * I / 2)) = E⁻¹ by rw [hE, Complex.exp_neg]]
  have : I * (((√x * √t : ℝ) : ℂ) * (I * s) * (E * j1 * (E * j2)) * (E⁻¹ * (-I * k) / (E * j3))) =
      ((√x * √t * s * j1 * j2 * k / j3 : ℝ) : ℂ) * I := by
    have e2 : E * j1 * (E * j2) * (E⁻¹ * (-I * k) / (E * j3)) = (j1 * j2 * k / j3 : ℂ) * (-I) := by
      field_simp
    push_cast
    linear_combination (I * ((√x : ℂ) * √t * (I * s))) * e2 -
      ((√x : ℂ) * √t * s * j1 * j2 * k / j3 * I) * I_sq
  rw [this, re_ofReal_mul, I_re, mul_zero]

theorem fbG_differentiableAt (ν : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {z : ℂ} (hz : z ∈ slitPlane)
    (hx' : (x : ℂ) * z ∈ slitPlane) (ht' : (t : ℂ) * z ∈ slitPlane) (h0 : sJ ν z ≠ 0) :
    DifferentiableAt ℂ (fbG ν x t) z := by
  have h1 : ∀ c : ℝ, (c : ℂ) * z ∈ slitPlane → DifferentiableAt ℂ (fun z : ℂ => sJ ν (c * z)) z :=
    fun c hc => DifferentiableAt.comp (g := sJ ν) z (differentiableAt_sJ ν hc) (by fun_prop)
  exact (((h1 x hx').mul (h1 t ht')).mul (differentiableAt_sH ν hz)).div (differentiableAt_sJ ν hz) h0

theorem slit_real_mul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ slitPlane) : (c : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rw [re_ofReal_mul, im_ofReal_mul]
  exact hz.imp (fun h => by positivity) fun h => mul_ne_zero hc.ne' h

/-- `g(z) = O(|z|^{η−1})`, `η > 0`, at `0`. -/
theorem exists_fbG_small {ν : ℝ} (hν : -1 < ν) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∃ C η r : ℝ, 0 ≤ C ∧ 0 < η ∧ 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ quadI, ‖z‖ ≤ r →
      ‖fbG ν x t z‖ ≤ C * ‖z‖ ^ (η - 1) := by
  set δ := min (1 / 2) ((1 + ν) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ (1 + ν) / 2 := min_le_right _ _
  obtain ⟨A, hA0, hA⟩ := exists_sJ_small ν hx
  obtain ⟨A', hA0', hA'⟩ := exists_sJ_small ν ht
  obtain ⟨B, hB0, hB⟩ := exists_sH_small ν hδ0 hδ1 one_pos
  have hE0 : besselE ν 0 ≠ 0 := by
    rw [besselE_zero, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    exact inv_ne_zero (ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith)).ne')
  set m := ‖besselE ν 0‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 hE0
  have hcE : ContinuousAt (besselE (ν : ℂ)) 0 := by
    have h := (besselC_entire (ν : ℂ)).hasDerivAt_qser 0
    rw [← besselE_eq_qser] at h
    exact h.continuousAt
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), m / 2 < ‖besselE ν z‖ :=
    hcE.norm.eventually_const_lt (by linarith)
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨A * A' * B / ((1 / 2) ^ ν * (m / 2)), ν - |ν| + 2 - δ, min (r / 2) 1, by positivity, ?_,
    by positivity, min_le_right _ _, fun z hz hzr => ?_⟩
  · rcases abs_cases ν with h | h <;> linarith [h.1, h.2]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have hz1 : ‖z‖ ≤ 1 := hzr.trans (min_le_right _ _)
  have hE := hr (y := z) (by rw [dist_zero_right]; linarith [hzr.trans (min_le_left _ _)])
  have h2 : ‖z‖ ^ (ν + 1 / 2) * ((1 / 2) ^ ν * (m / 2)) ≤ ‖sJ ν z‖ := by
    rw [sJ, besselJ_eq_mul_besselE, norm_mul, norm_mul, norm_half_cpow hz.2.2, norm_cpow_real, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Real.mul_rpow (by norm_num) hn.le, Real.rpow_add hn]
    calc _ = ‖z‖ ^ (1 / 2 : ℝ) * ((1 / 2) ^ ν * ‖z‖ ^ ν * (m / 2)) := by ring
      _ ≤ _ := by gcongr
  have h3 := hB z hz hz1
  rw [ofReal_one, one_mul] at h3
  have h4 : 0 < ‖z‖ ^ (ν + 1 / 2) * ((1 / 2) ^ ν * (m / 2)) := by positivity
  rw [fbG, norm_div, norm_mul, norm_mul]
  calc _ ≤ A * ‖z‖ ^ (ν + 1 / 2) * (A' * ‖z‖ ^ (ν + 1 / 2)) * (B * ‖z‖ ^ (1 / 2 - |ν| - δ)) /
        (‖z‖ ^ (ν + 1 / 2) * ((1 / 2) ^ ν * (m / 2))) := by
        gcongr
        · exact hA z hz hz1
        · exact hA' z hz hz1
    _ = A * A' * B / ((1 / 2) ^ ν * (m / 2)) * (‖z‖ ^ (ν + 1 / 2) * ‖z‖ ^ (1 / 2 - |ν| - δ)) := by
        have : 0 < ‖z‖ ^ (ν + 1 / 2) := by positivity
        field_simp
    _ = _ := by rw [← Real.rpow_add hn]; congr 2; ring

/-! ### The residues -/

/-- `ρ_j = 2√(xt)J_ν(jx)J_ν(jt)/J_{ν+1}(j)²`. -/
noncomputable def fbRho (ν x t j : ℝ) : ℝ := 2 * (jr ν (x * j) * jr ν (t * j)) / jr (ν + 1) j ^ 2

theorem jr_succ_ne {ν j : ℝ} (hj : 0 < j) (h : besselJ ν j = 0) : jr (ν + 1) j ≠ 0 := fun h0 => by
  have h1 := dlmf_10_5_2_cross ν (ofReal_ne_zero.2 hj.ne')
  have h2 : besselJ ((ν : ℂ) + 1) j = 0 := by
    have h3 := sJ_ofReal (ν + 1) hj
    rw [h0, ofReal_zero, sJ_eq_zero_iff _ (ofReal_ne_zero.2 hj.ne')] at h3
    rw [← h3]; push_cast; rfl
  rw [h, h2, zero_mul, zero_mul, sub_zero] at h1
  exact div_ne_zero two_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
    (ofReal_ne_zero.2 hj.ne')) h1.symm

theorem hasDerivAt_sJ_zero {ν j : ℝ} (hj : 0 < j) (h : besselJ ν j = 0) :
    HasDerivAt (sJ ν) (-(jr (ν + 1) j : ℂ)) j := by
  have hs : (j : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hj
  have h1 := hasDerivAt_cylinderC 1 0 (ν : ℂ) hs
  rw [show cylinderC 1 0 (ν : ℂ) = besselJ (ν : ℂ) from funext fun w => (cylinderC_besselJ _ _).symm] at h1
  simp only [← cylinderC_besselJ] at h1
  have h2 := ((hasDerivAt_id (j : ℂ)).cpow_const (c := (1 / 2 : ℂ)) hs).mul h1
  refine h2.congr_deriv ?_
  rw [h, ← sJ_ofReal (ν + 1) hj, sJ]
  push_cast
  simp only [id]
  ring

/-- `(z − j)g(z) → −(i/π)ρ_j`. -/
theorem fbG_residue {ν x t j : ℝ} (hx : 0 < x) (ht : 0 < t) (hj : 0 < j) (h : besselJ ν j = 0) :
    Tendsto (fun z : ℂ => (z - j) * fbG ν x t z) (𝓝[≠] (j : ℂ)) (𝓝 (-I * (fbRho ν x t j / π : ℝ))) := by
  have hs : (j : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hj
  have hj0 : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 hj.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hne := jr_succ_ne hj h
  have hnec : (jr (ν + 1) j : ℂ) ≠ 0 := ofReal_ne_zero.2 hne
  have hsJ : sJ ν j = 0 := (sJ_eq_zero_iff _ hj0).2 h
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sJ_zero hj h)).inv₀ (neg_ne_zero.2 hnec)
  have hcs : ∀ c : ℝ, 0 < c → ContinuousAt (fun z : ℂ => sJ ν (c * z)) j := fun c hc =>
    ContinuousAt.comp (g := sJ ν) (differentiableAt_sJ ν (slit_real_mul hc hs)).continuousAt
      (by fun_prop)
  have h2 := (((hcs x hx).mul (hcs t ht)).mul (differentiableAt_sH ν hs).continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(j : ℂ)}ᶜ))
  have h3 := h2.mul h1
  have hval : sJ ν (x * j) * sJ ν (t * j) * sH ν j * (-(jr (ν + 1) j : ℂ))⁻¹ =
      -I * (fbRho ν x t j / π : ℝ) := by
    have h4 := dlmf_10_5_2_cross ν hj0
    rw [h, zero_mul, sub_zero] at h4
    have h5 : sH ν j * (jr (ν + 1) j : ℂ) = I * (2 / π) := by
      have h6 : (j : ℂ) ^ (1 / 2 : ℂ) * (j : ℂ) ^ (1 / 2 : ℂ) = j := by
        rw [← cpow_add _ _ hj0]; norm_num
      rw [← sJ_ofReal (ν + 1) hj, sH, sJ, hankelH1, h, zero_add]
      push_cast
      have h7 : (j : ℂ) * (2 / (π * j)) = 2 / π := by field_simp
      linear_combination (I * besselY ν j * besselJ (ν + 1) j) * h6 + (I * j) * h4 + I * h7
    rw [← ofReal_mul, ← ofReal_mul, sJ_ofReal ν (mul_pos hx hj), sJ_ofReal ν (mul_pos ht hj), fbRho]
    rw [(eq_div_iff hnec).2 h5]
    push_cast
    field_simp
  simp only [Pi.mul_apply] at h3
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field, hsJ, sub_zero, inv_div, fbG]
  ring

/-- `2z/(z² − j²)`. -/
noncomputable def fbQ (j : ℝ) (z : ℂ) : ℂ := 2 * z / (z ^ 2 - (j : ℂ) ^ 2)

theorem fbQ_differentiableAt {j : ℝ} {z : ℂ} (h : z ^ 2 ≠ (j : ℂ) ^ 2) :
    DifferentiableAt ℂ (fbQ j) z :=
  DifferentiableAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 h)

theorem fbQ_tendsto {i j : ℝ} (hi : 0 < i) (hj : 0 < j) (r : ℂ) :
    Tendsto (fun z : ℂ => (z - j) * (r * fbQ i z)) (𝓝[≠] (j : ℂ)) (𝓝 (if i = j then r else 0)) := by
  split_ifs with h
  · subst h
    have h1 : ContinuousAt (fun z : ℂ => r * (2 * z / (z + i))) i := by
      refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      rw [← ofReal_add]; exact ofReal_ne_zero.2 (by positivity)
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {(i : ℂ)}ᶜ))
    have hi0 : (i : ℂ) ≠ 0 := ofReal_ne_zero.2 hi.ne'
    have e : r * (2 * (i : ℂ) / (i + i)) = r := by field_simp; ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - i ≠ 0 := sub_ne_zero.2 hz
    rw [fbQ, show z ^ 2 - (i : ℂ) ^ 2 = (z - i) * (z + i) by ring, mul_div_assoc, mul_div_assoc]
    by_cases h0 : z + i = 0
    · rw [h0]; simp
    · field_simp
  · have hne : (j : ℂ) ^ 2 ≠ (i : ℂ) ^ 2 := by
      rw [← ofReal_pow, ← ofReal_pow, Ne, ofReal_inj]
      exact fun e => h ((pow_left_inj₀ hi.le hj.le two_ne_zero).1 e.symm)
    have h1 : ContinuousAt (fun z : ℂ => (z - j) * (r * fbQ i z)) j :=
      ContinuousAt.mul (by fun_prop) (continuousAt_const.mul (fbQ_differentiableAt hne).continuousAt)
    have h2 := h1.tendsto
    simp only [sub_self, zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- `F = g − ∑ res·2z/(z² − j²)`. -/
noncomputable def fbF (ν x t : ℝ) (Z : Finset ℝ) (z : ℂ) : ℂ :=
  fbG ν x t z - ∑ j ∈ Z, (-I * (fbRho ν x t j / π : ℝ)) * fbQ j z

theorem fbF_removable {ν x t : ℝ} (hx : 0 < x) (ht : 0 < t) {Z : Finset ℝ}
    (hZ : ∀ j ∈ Z, 0 < j ∧ besselJ ν j = 0) : ∀ c ∈ Z.image (fun j : ℝ => (j : ℂ)),
    (∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ (fbF ν x t Z) z) ∧
      Tendsto (fun z => (z - c) * fbF ν x t Z z) (𝓝[≠] c) (𝓝 0) := by
  classical
  intro c hc
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hj0, hjJ⟩ := hZ j hj
  have hjc : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 hj0.ne'
  have hs : (j : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hj0
  constructor
  · have h1 : ∀ᶠ z in 𝓝[≠] (j : ℂ), sJ ν z ≠ 0 := (hasDerivAt_sJ_zero hj0 hjJ).eventually_ne
      (neg_ne_zero.2 (ofReal_ne_zero.2 (jr_succ_ne hj0 hjJ)))
    have h2 : ∀ᶠ z in 𝓝[≠] (j : ℂ), z ∈ slitPlane :=
      mem_nhdsWithin_of_mem_nhds (isOpen_slitPlane.mem_nhds hs)
    have h3 : ∀ᶠ z in 𝓝[≠] (j : ℂ), ∀ i ∈ Z, z ^ 2 ≠ (i : ℂ) ^ 2 :=
      (Filter.eventually_all_finset Z).2 fun i _ => (hasDerivAt_pow 2 (j : ℂ)).eventually_ne (by
        simpa using hjc)
    filter_upwards [h1, h2, h3] with z a1 a2 a3
    refine (fbG_differentiableAt ν hx ht a2 (slit_real_mul hx a2) (slit_real_mul ht a2) a1).sub ?_
    exact DifferentiableAt.fun_sum fun i hi => (fbQ_differentiableAt (a3 i hi)).const_mul _
  · have h1 := (fbG_residue hx ht hj0 hjJ).sub (tendsto_finsetSum Z fun i hi =>
      fbQ_tendsto (hZ i hi).1 hj0 (-I * (fbRho ν x t i / π : ℝ)))
    rw [Finset.sum_ite_eq' Z j, ite_eq_left hj, sub_self] at h1
    refine h1.congr fun z => ?_
    rw [fbF, mul_sub, Finset.mul_sum]

/-- **The kernel identity.** -/
theorem fb_contour {ν : ℝ} (hν : -1 < ν) {x t R : ℝ} (hx : 0 < x) (ht : 0 < t) (hR : 0 < R)
    {Z : Finset ℝ} (hZ : ∀ j ∈ Z, 0 < j ∧ besselJ ν j = 0) (hZR : ∀ j ∈ Z, j < R)
    (hZ' : ∀ s : ℝ, 0 < s → s ≤ R → besselJ ν s = 0 → s ∈ Z) :
    ∑ j ∈ Z, fbRho ν x t j = htK ν R x t +
      (∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * fbG ν x t (arcPt R θ)).re := by
  classical
  have hπ := Real.pi_pos
  set Zc : Finset ℂ := Z.image (fun j : ℝ => (j : ℂ)) with hZc
  have hmem : ∀ s : ℝ, (s : ℂ) ∈ Zc → s ∈ Z := fun s hs => by
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hs
    rwa [← ofReal_inj.1 e]
  obtain ⟨G, g1, g2, g3⟩ := exists_removable Zc (fbF_removable hx ht hZ)
  -- squares
  have hsqne : ∀ z ∈ quadI, z ∉ Zc → ∀ i ∈ Z, z ^ 2 ≠ (i : ℂ) ^ 2 := fun z hz hzZ i hi h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
    · exact hzZ (Finset.mem_image.2 ⟨i, hi, e.symm⟩)
    · have := hz.1
      rw [e, neg_re, ofReal_re] at this
      linarith [(hZ i hi).1]
  have hJne : ∀ z ∈ quadI, ‖z‖ ≤ R → z ∉ Zc → sJ ν z ≠ 0 := fun z hz hzR hzZ h => by
    rw [sJ_eq_zero_iff _ hz.2.2] at h
    have him := dlmf_10_21_i_real_J hν.le hz.2.2 h
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hre : 0 < z.re := lt_of_le_of_ne hz.1 fun h0 => hz.2.2 (by rw [e, ← h0, ofReal_zero])
    refine hzZ (Finset.mem_image.2 ⟨z.re, hZ' _ hre ?_ (by rwa [← e]), e.symm⟩)
    exact (re_le_norm z).trans hzR
  have hdG0 : ∀ z ∈ quadI, ‖z‖ ≤ R → z ∉ Zc → DifferentiableAt ℂ (fbG ν x t) z :=
    fun z hz hzR hzZ => fbG_differentiableAt ν hx ht (quad_slit hz) (quad_slit (quad_mul hz hx))
      (quad_slit (quad_mul hz ht)) (hJne z hz hzR hzZ)
  have hdQ : ∀ z ∈ quadI, z ∉ Zc → DifferentiableAt ℂ
      (fun z => ∑ j ∈ Z, (-I * (fbRho ν x t j / π : ℝ)) * fbQ j z) z := fun z hz hzZ =>
    DifferentiableAt.fun_sum fun i hi => (fbQ_differentiableAt (hsqne z hz hzZ i hi)).const_mul _
  have hd : ∀ z ∈ quadI, ‖z‖ ≤ R → DifferentiableAt ℂ G z := fun z hz hzR => by
    by_cases hzZ : z ∈ Zc
    · exact g3 z hzZ
    · exact g2 z hzZ ((hdG0 z hz hzR hzZ).sub (hdQ z hz hzZ))
  -- the imaginary axis
  have him : ∀ s : ℝ, 0 < s → (I * G (I * s)).re = 0 := fun s hs => by
    have h1 : I * (s : ℂ) ∉ Zc := fun h => by
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 h
      have := congrArg im e
      simp at this; exact hs.ne this
    rw [g1 _ h1, fbF, mul_sub, sub_re, fbG_imag ν hx ht hs, zero_sub, neg_eq_zero, Finset.mul_sum, re_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h2 : I * ((-I * (fbRho ν x t j / π : ℝ)) * fbQ j (I * s)) =
        ((-(fbRho ν x t j / π * (2 * s / (s ^ 2 + j ^ 2))) : ℝ) : ℂ) * I := by
      have h3 : (I * (s : ℂ)) ^ 2 - (j : ℂ) ^ 2 = -((s : ℂ) ^ 2 + (j : ℂ) ^ 2) := by
        linear_combination ((s : ℂ) ^ 2) * I_sq
      rw [fbQ, h3, div_neg]
      push_cast
      linear_combination ((fbRho ν x t j : ℂ) / π * (2 * (I * s) / ((s : ℂ) ^ 2 + (j : ℂ) ^ 2))) * I_sq
    rw [h2, re_ofReal_mul, I_re, mul_zero]
  -- near `0`
  obtain ⟨C, η, r, hC0, hη, hr0, hr1, hC⟩ := exists_fbG_small hν hx ht
  have h0Z : (0 : ℂ) ∉ Zc := fun h => by
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
    exact (hZ j hj).1.ne' (ofReal_eq_zero.1 e)
  obtain ⟨r', hr'0, hr'⟩ := Metric.eventually_nhds_iff.1
    (Zc.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using h0Z) : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ (Zc : Set ℂ)ᶜ)
  have h0 : Tendsto (fun z => z * G z) (𝓝[quadI] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z => z * fbG ν x t z) (𝓝[quadI] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun z : ℂ => C * ‖z‖ ^ η) 0 :=
        (continuous_norm.continuousAt.rpow_const (Or.inr hη.le)).const_mul C
      have h3 := h2.tendsto
      rw [norm_zero, Real.zero_rpow hη.ne', mul_zero] at h3
      refine squeeze_zero_norm' ?_ (h3.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hr0)] with z hz hz1
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
      rw [norm_mul]
      calc _ ≤ ‖z‖ * (C * ‖z‖ ^ (η - 1)) := by
            gcongr; exact hC z hz (mem_closedBall_zero_iff.1 hz1)
        _ = _ := by rw [Real.rpow_sub_one hn.ne']; field_simp
    have h2 : ContinuousAt (fun z => z * ∑ j ∈ Z, (-I * (fbRho ν x t j / π : ℝ)) * fbQ j z) 0 := by
      refine continuousAt_id.mul (DifferentiableAt.continuousAt (𝕜 := ℂ) ?_)
      refine DifferentiableAt.fun_sum fun i hi => (fbQ_differentiableAt ?_).const_mul _
      rw [zero_pow two_ne_zero]
      exact (pow_ne_zero 2 (ofReal_ne_zero.2 (hZ i hi).1.ne')).symm
    have h3 := h2.tendsto
    rw [zero_mul] at h3
    have h4 := h1.sub (h3.mono_left (nhdsWithin_le_nhds (s := quadI)))
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr'0)] with z hz
    rw [g1 z (by simpa using hr' hz), fbF, mul_sub]
  -- integrability
  have hnr : ∀ s : ℝ, 0 < s → ‖(s : ℂ)‖ = s := fun s hs => by
    rw [norm_real, Real.norm_of_nonneg hs.le]
  have hcG : ContinuousOn (fun s : ℝ => G s) (Ioc 0 R) := fun s hs =>
    (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) (g := G)
      (hd _ (ofReal_mem_quad hs.1) (by rw [hnr s hs.1]; exact hs.2)).continuousAt
        continuous_ofReal.continuousAt).continuousWithinAt
  have hi : IntervalIntegrable (fun s : ℝ => G s) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    set ε := min (min (r / 2) (r' / 2)) R with hε
    have hε0 : 0 < ε := by positivity
    have e1 : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : ε ≤ r' / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : ε ≤ R := min_le_right _ _
    have hnZ : ∀ s : ℝ, 0 ≤ s → s ≤ ε → (s : ℂ) ∉ Zc := fun s h1 h2 => by
      have := hr' (y := (s : ℂ)) (by
        rw [dist_zero_right, norm_real, Real.norm_of_nonneg h1]; linarith)
      simpa using this
    have hcg : ContinuousOn (fun s : ℝ => fbG ν x t s) (Ioc 0 ε) := fun s hs =>
      (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ)) (g := fbG ν x t)
        (hdG0 _ (ofReal_mem_quad hs.1) (by rw [hnr s hs.1]; exact hs.2.trans e3)
          (hnZ s hs.1.le hs.2)).continuousAt continuous_ofReal.continuousAt).continuousWithinAt
    have i1 : IntegrableOn (fun s : ℝ => fbG ν x t s) (Ioc 0 ε) := by
      refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < η - 1))).const_mul C)
        (hcg.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have := hC s (ofReal_mem_quad hs.1) (by rw [hnr s hs.1]; linarith [hs.2])
      rwa [hnr s hs.1] at this
    have i2 : IntegrableOn (fun s : ℝ => ∑ j ∈ Z, (-I * (fbRho ν x t j / π : ℝ)) * fbQ j s)
        (Icc 0 ε) := by
      refine ContinuousOn.integrableOn_Icc fun s hs => ?_
      refine (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ))
        (g := fun z : ℂ => ∑ j ∈ Z, (-I * (fbRho ν x t j / π : ℝ)) * fbQ j z) ?_
        continuous_ofReal.continuousAt).continuousWithinAt
      rcases hs.1.eq_or_lt with h | h
      · refine DifferentiableAt.continuousAt (𝕜 := ℂ) (DifferentiableAt.fun_sum fun i hi =>
          (fbQ_differentiableAt ?_).const_mul _)
        rw [← h, ofReal_zero, zero_pow two_ne_zero]
        exact (pow_ne_zero 2 (ofReal_ne_zero.2 (hZ i hi).1.ne')).symm
      · exact (hdQ _ (ofReal_mem_quad h) (hnZ s hs.1 hs.2)).continuousAt
    have i3 : IntegrableOn (fun s : ℝ => G s) (Ioc 0 ε) := by
      refine (i1.sub (i2.mono_set Ioc_subset_Icc_self)).congr_fun (fun s hs => ?_) measurableSet_Ioc
      exact (g1 _ (hnZ s hs.1.le hs.2)).symm
    have i4 : IntegrableOn (fun s : ℝ => G s) (Icc ε R) :=
      (hcG.mono fun s (hs : s ∈ Icc ε R) => ⟨hε0.trans_le hs.1, hs.2⟩).integrableOn_Icc
    refine (i3.union i4).mono_set fun s hs => ?_
    rcases le_total s ε with h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨h, hs.2⟩
  have key := re_integral_quarter_le hR hd him h0 hi
  -- the real axis
  have hreal : (∫ s in (0 : ℝ)..R, G s).re = htK ν R x t := by
    have h2 := Complex.reCLM.intervalIntegral_comp_comm hi
    simp only [reCLM_apply] at h2
    rw [← h2, htK]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s : ℝ, s ∉ (Z : Set ℝ) := by
      rw [ae_iff]; simpa using Z.finite_toSet.measure_zero volume
    filter_upwards [hae] with s hsZ hs
    rw [uIoc_of_le hR.le] at hs
    have hsc : (s : ℂ) ∉ Zc := fun h => hsZ (hmem s h)
    rw [g1 _ hsc, fbF, sub_re, re_sum, Finset.sum_eq_zero, sub_zero]
    · have hJ : jr ν s ≠ 0 := fun h => by
        refine hJne s (ofReal_mem_quad hs.1) (by rw [hnr s hs.1]; exact hs.2) hsc ?_
        rw [sJ_ofReal ν hs.1, h, ofReal_zero]
      rw [fbG, ← ofReal_mul, ← ofReal_mul, sJ_ofReal ν (mul_pos hx hs.1),
        sJ_ofReal ν (mul_pos ht hs.1), sJ_ofReal ν hs.1, div_ofReal_re, ← ofReal_mul, re_ofReal_mul,
        sH_re_ofReal ν hs.1]
      field_simp
    · intro j _
      have : -I * (fbRho ν x t j / π : ℝ) * fbQ j s =
          ((-(fbRho ν x t j / π * (2 * s / (s ^ 2 - j ^ 2))) : ℝ) : ℂ) * I := by
        rw [fbQ]; push_cast; ring
      rw [this, re_ofReal_mul, I_re, mul_zero]
  -- the arc
  have harc : ∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * fbG ν x t (arcPt R θ) =
      (∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * G (arcPt R θ)) +
        ∑ j ∈ Z, (-I * (fbRho ν x t j / π : ℝ)) *
          ∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2)) := by
    have hIcc : uIcc (0 : ℝ) (π / 2) = Icc 0 (π / 2) := uIcc_of_le (by positivity)
    have i1 : IntervalIntegrable (fun θ : ℝ => I * arcPt R θ * G (arcPt R θ)) volume 0 (π / 2) := by
      refine ContinuousOn.intervalIntegrable fun θ hθ => ?_
      rw [hIcc] at hθ
      exact ((continuous_const.mul (continuous_arcPt R)).continuousAt.mul
        (ContinuousAt.comp (g := G) (hd _ (arcPt_mem hR hθ) (norm_arcPt hR.le θ).le).continuousAt
          (continuous_arcPt R).continuousAt)).continuousWithinAt
    have i2 : ∀ j ∈ Z, IntervalIntegrable (fun θ : ℝ => (-I * (fbRho ν x t j / π : ℝ)) *
        (I * arcPt R θ * (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2)))) volume 0 (π / 2) :=
      fun j hj => (ContinuousOn.intervalIntegrable (by
        rw [hIcc]; exact (quarter_log (hZ j hj).1 (hZR j hj)).1)).const_mul _
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum i2, ← intervalIntegral.integral_add i1
      ((IntervalIntegrable.sum _ i2).congr fun θ _ => by rw [Finset.sum_apply])]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h1 : arcPt R θ ∉ Zc := fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      have h2 := congrArg norm e
      rw [norm_arcPt hR.le, hnr j (hZ j hj).1] at h2
      exact (hZR j hj).ne h2
    beta_reduce
    rw [g1 _ h1, fbF, mul_sub, Finset.mul_sum]
    have : ∀ j ∈ Z, I * arcPt R θ * (-I * (fbRho ν x t j / π : ℝ) * fbQ j (arcPt R θ)) =
        (-I * (fbRho ν x t j / π : ℝ)) *
        (I * arcPt R θ * (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2))) := fun j _ => by
      rw [fbQ]; ring
    rw [Finset.sum_congr rfl this, sub_add_cancel]
  rw [harc, add_re, re_sum, ← hreal, key]
  have hterm : ∀ j ∈ Z, ((-I * (fbRho ν x t j / π : ℝ)) * ∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ *
      (2 * arcPt R θ / (arcPt R θ ^ 2 - (j : ℂ) ^ 2))).re = fbRho ν x t j := fun j hj => by
    have h1 := (quarter_log (hZ j hj).1 (hZR j hj)).2
    rw [show ∀ (c : ℝ) (L : ℂ), -I * (c : ℂ) * L = (c : ℂ) * (-I * L) from fun c L => by ring,
      re_ofReal_mul]
    simp only [mul_re, neg_re, neg_im, I_re, I_im, h1]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  ring

end Azurite.DLMF
