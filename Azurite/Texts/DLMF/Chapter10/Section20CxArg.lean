/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxKap

@[expose] public section

/-!
# `ℑζ < 0` on the upper half-plane and `(2/3)ζ^{3/2} = φ`

For `ℜz > 0 < ℑz`: with `s = 1 − z²` (`ℑs < 0`) both `G(s)` and `sG(s)` lie in the lower half-plane
(their integrands do), so `arg ζ = arg s + (2/3)arg G ∈ (−π, 0)`.
For `ℜz ≤ 0 < ℑz`: `ζ/((3/2)^{2/3}φ^{2/3})` is a continuous cube root of unity on the (convex)
quadrant, equal to `1` at `z = i` (where `ℑζ ≤ 0` by continuity from the right half-plane and
`arg φ(i) ∈ (−π, −π/2)`). Hence `ζ = (3/2)^{2/3}φ^{2/3}` there, and by the identity theorem
`ζ^{3/2} = (3/2)φ` on the whole upper half-plane (principal powers).
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### The right half-plane -/

/-- `ℑ(sG(s)) < 0` when `ℑs < 0`. -/
theorem mul_ucG_im_neg {s : ℂ} (hs : s ∈ gDom) (him : s.im < 0) : (s * ucG s).im < 0 := by
  have h := (Complex.imCLM.intervalIntegral_comp_comm
    ((intervalIntegrable_integrand hs).const_mul s)).symm
  simp only [imCLM_apply] at h
  rw [ucG, ← intervalIntegral.integral_const_mul, h]
  have hfun : ∀ t : ℝ, (s * ((t : ℂ) ^ 2 / (1 - s * (t : ℂ) ^ 2))).im =
      -(t ^ 2 * (-s.im) / normSq (1 - s * (t : ℂ) ^ 2)) := fun t => by
    simp only [mul_im, div_im, div_re, ← ofReal_pow, ofReal_im, ofReal_re, Complex.sub_im,
      Complex.one_im, Complex.mul_im, Complex.sub_re, Complex.mul_re, Complex.one_re]
    rw [Complex.normSq_apply]
    simp only [sub_re, one_re, mul_re, sub_im, one_im, mul_im, ofReal_re, ofReal_im]
    field_simp
    ring
  simp only [hfun, intervalIntegral.integral_neg, neg_lt_zero]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · exact (ContinuousOn.div (by fun_prop) continuousOn_normSq fun t ht =>
      (normSq_pos_of_mem hs ht).ne').intervalIntegrable_of_Icc zero_le_one
  · have := normSq_pos_of_mem hs (Ioo_subset_Icc_self ht)
    have : 0 < t := ht.1
    have : 0 < -s.im := by linarith
    positivity

/-- `ℑG(s) < 0` when `ℑs < 0`. -/
theorem ucG_im_neg {s : ℂ} (hs : s ∈ gDom) (him : s.im < 0) : (ucG s).im < 0 := by
  rw [ucG_im hs, ← neg_neg (∫ t in (0 : ℝ)..1, _), neg_lt_zero, ← intervalIntegral.integral_neg]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · exact ((ContinuousOn.div (by fun_prop) continuousOn_normSq fun t ht =>
      (normSq_pos_of_mem hs ht).ne').neg).intervalIntegrable_of_Icc zero_le_one
  · have := normSq_pos_of_mem hs (Ioo_subset_Icc_self ht)
    have : 0 < t := ht.1
    have : 0 < -s.im := by linarith
    have : 0 < t ^ 4 * (-s.im) / normSq (1 - s * (t : ℂ) ^ 2) := by positivity
    linarith [show -(t ^ 4 * s.im / normSq (1 - s * (t : ℂ) ^ 2)) =
      t ^ 4 * (-s.im) / normSq (1 - s * (t : ℂ) ^ 2) by ring]

/-- `ℑζ < 0` for `ℜz > 0 < ℑz`. -/
theorem zetaCut_im_neg_of_re_pos {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    (zetaCut z).im < 0 := by
  rw [zetaCut_eq_zetaRH hre, zetaRH]
  set s := 1 - z ^ 2
  have hsim : s.im < 0 := by
    have : s.im = -(2 * z.re * z.im) := by simp [s, sq]; ring
    rw [this]; have := mul_pos hre him; linarith
  have hs : s ∈ gDom := by
    show 1 - s ∈ slitPlane
    rw [show 1 - s = z ^ 2 by simp [s]]
    refine Or.inr ?_
    simp only [sq, mul_im]
    have := mul_pos hre him
    intro h; linarith
  have hG := ucG_im_neg hs hsim
  have hsG := mul_ucG_im_neg hs hsim
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsim; simp at hsim
  have hG0 : ucG s ≠ 0 := fun h => by rw [h] at hG; simp at hG
  set θ := arg s
  set α := arg (ucG s)
  have hθ1 : θ < 0 := Complex.arg_neg_iff.2 hsim
  have hα1 : α < 0 := Complex.arg_neg_iff.2 hG
  have hθ0 := Complex.neg_pi_lt_arg s
  have hα0 := Complex.neg_pi_lt_arg (ucG s)
  -- `θ + α > −π` from `ℑ(sG) < 0`
  have hsum : -π < θ + α := by
    have he : s * ucG s = cexp (log s + log (ucG s)) := by
      rw [Complex.exp_add, Complex.exp_log hs0, Complex.exp_log hG0]
    rw [he, Complex.exp_im, add_im, log_im, log_im] at hsG
    have hsin : Real.sin (θ + α) < 0 := by
      by_contra h; push Not at h
      have := mul_nonneg (Real.exp_pos (log s + log (ucG s)).re).le h
      linarith
    by_contra h; push Not at h
    have : 0 ≤ Real.sin (θ + α) := by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  -- `ζ = zc · exp(log s + (2/3) log G)`
  have he : (zc : ℂ) * s * ucG s ^ (2 / 3 : ℂ) = zc * cexp (log s + log (ucG s) * (2 / 3)) := by
    rw [cpow_def_of_ne_zero hG0, Complex.exp_add, Complex.exp_log hs0]; ring
  rw [he, mul_comm, Complex.mul_im, ofReal_im, mul_zero, zero_add, ofReal_re, Complex.exp_im,
    add_im, log_im, mul_im, log_im, log_re]
  simp only [show ((2 / 3 : ℂ)).im = 0 by norm_num, show ((2 / 3 : ℂ)).re = 2 / 3 by norm_num,
    mul_zero, zero_add]
  have hsin : Real.sin (θ + α * (2 / 3)) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have := Real.exp_pos (log s + log (ucG s) * (2 / 3)).re
  have := zc_pos
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hsin) zc_pos

/-! ### The upper-left quadrant -/

/-- The closed upper-left quadrant `ℜz ≤ 0 < ℑz`. -/
def ucQ : Set ℂ := {z | z.re ≤ 0 ∧ 0 < z.im}

theorem isPreconnected_ucQ : IsPreconnected ucQ := by
  have hc : Convex ℝ ucQ := (convex_halfSpace_re_le (r := 0)).inter (convex_halfSpace_im_gt (r := 0))
  exact (hc.isPathConnected ⟨I, by simp [ucQ]⟩).isConnected.isPreconnected

theorem zc_cube : (zc : ℂ) ^ 3 = 9 / 4 := by
  have : zc ^ 3 = 9 / 4 := by
    rw [zc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [← ofReal_pow, this]; norm_num

theorem uc_cpow_two_thirds_cube (u : ℂ) : (u ^ (2 / 3 : ℂ)) ^ 3 = u ^ 2 := by
  rw [← cpow_nat_mul]; norm_num

/-- `zc = exp((2/3) log(3/2))`. -/
theorem zc_eq_exp : (zc : ℂ) = cexp (log (3 / 2) * (2 / 3)) := by
  rw [zc, ofReal_cpow (by norm_num), cpow_def_of_ne_zero (by norm_num)]; push_cast; ring_nf

theorem phiC_I : phiC I = ((Real.log (1 + Real.sqrt 2) - Real.sqrt 2 : ℝ) : ℂ) - π / 2 * I := by
  have hw : cw I = (Real.sqrt 2 : ℂ) := by
    refine cpow_half_eq_of_sq ?_ (by simp)
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp [sq]; norm_num
  rw [phiC, hw, log_I, show (1 : ℂ) + Real.sqrt 2 = ((1 + Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_log (by positivity)]
  push_cast; ring

theorem phiC_I_re_neg : (phiC I).re < 0 := by
  rw [phiC_I]
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h := Real.log_lt_sub_one_of_pos (x := 1 + Real.sqrt 2) (by positivity) (by linarith)
  have : (π / 2 : ℂ).re = π / 2 := by simp
  have : (π / 2 : ℂ).im = 0 := by simp
  simp only [div_ofNat_re, ofReal_re] at *
  linarith

/-- On the quadrant, `ζ = (3/2)^{2/3}φ^{2/3}` (principal power). -/
theorem zetaCut_eq_on_ucQ {z : ℂ} (hz : z ∈ ucQ) : zetaCut z = zc * phiC z ^ (2 / 3 : ℂ) := by
  set ω := cexp (2 * π * I / (3 : ℕ))
  have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set χ : ℂ → ℂ := fun v => zetaCut v / (zc * phiC v ^ (2 / 3 : ℂ))
  have hphi0 : ∀ v ∈ ucQ, phiC v ≠ 0 := fun v hv h => by
    have := phiC_im_neg hv.1 hv.2; rw [h] at this; simp at this
  have hzc : (zc : ℂ) ≠ 0 := ofReal_ne_zero.2 zc_pos.ne'
  have hden : ∀ v ∈ ucQ, (zc : ℂ) * phiC v ^ (2 / 3 : ℂ) ≠ 0 := fun v hv =>
    mul_ne_zero hzc (by rw [Ne, cpow_eq_zero_iff]; tauto)
  have hcube : ∀ v ∈ ucQ, χ v ^ 3 = 1 := fun v hv => by
    have hc := zetaCut_cube (mem_om0_of_re_nonpos hv.1 hv.2.ne')
    simp only [χ, div_pow, mul_pow, zc_cube, uc_cpow_two_thirds_cube, hc]
    have := hphi0 v hv
    field_simp
  have hmaps : MapsTo χ ucQ ({1, ω, ω ^ 2} : Set ℂ) := fun v hv => by
    obtain ⟨i, hi, he⟩ := hω.eq_pow_of_pow_eq_one (hcube v hv)
    interval_cases i
    · rw [← he, pow_zero]; exact Or.inl rfl
    · rw [← he, pow_one]; exact Or.inr (Or.inl rfl)
    · rw [← he]; exact Or.inr (Or.inr rfl)
  have hcont : ContinuousOn χ ucQ := by
    refine ContinuousOn.div ?_ ?_ hden
    · exact differentiableOn_zetaCut.continuousOn.mono fun v hv => Or.inr hv.2.ne'
    · refine continuousOn_const.mul fun v hv => ?_
      have hφ : ContinuousAt phiC v :=
        (differentiableOn_phiC.differentiableAt (isOpen_om0.mem_nhds
          (mem_om0_of_re_nonpos hv.1 hv.2.ne'))).continuousAt
      have hs : phiC v ∈ slitPlane := Or.inr (phiC_im_neg hv.1 hv.2).ne
      exact ((continuousAt_cpow_const_of_re_pos (by
        rcases hs with h | h; exact Or.inl h.le; exact Or.inr h) (by norm_num)).comp
        hφ).continuousWithinAt
  have hI : I ∈ ucQ := by simp [ucQ]
  have hconst := isPreconnected_ucQ.constant_of_mapsTo (Set.toFinite _).isDiscrete hcont hmaps
    hz hI
  -- `χ(i) = 1`
  have hχI : χ I = 1 := by
    -- `ℑζ(i) ≤ 0`, by continuity from the right half-plane
    have hζI : (zetaCut I).im ≤ 0 := by
      have h1 : ContinuousAt zetaCut I :=
        (differentiableOn_zetaCut.differentiableAt (isOpen_slitPlane.mem_nhds
          (Or.inr (by simp)))).continuousAt
      have hc : ContinuousAt (fun t : ℝ => (zetaCut ((t : ℂ) + I)).im) 0 :=
        Complex.continuous_im.continuousAt.comp
          (h1.comp_of_eq (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + I).continuousAt
            (by simp))
      have hlim : Tendsto (fun t : ℝ => (zetaCut ((t : ℂ) + I)).im) (𝓝[>] 0)
          (𝓝 (zetaCut I).im) := by
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
        (zetaCut_im_neg_of_re_pos (by simpa using ht) (by simp)).le)
    obtain ⟨i, hi, he⟩ := hω.eq_pow_of_pow_eq_one (hcube I hI)
    have hφI := phiC_I_re_neg
    have hφIm : (phiC I).im < 0 := phiC_im_neg (by simp) (by simp)
    have hφ0 := hphi0 I hI
    set α := arg (phiC I)
    have hα1 : α < -(π / 2) := by
      by_contra h; push Not at h
      have hc := Real.cos_nonneg_of_mem_Icc ⟨h, by linarith [Complex.arg_neg_iff.2 hφIm]⟩
      rw [Complex.cos_arg hφ0] at hc
      have := div_neg_of_neg_of_pos hφI (norm_pos_iff.2 hφ0)
      linarith
    have hα0 := Complex.neg_pi_lt_arg (phiC I)
    have hζ : zetaCut I = zc * (ω ^ i * phiC I ^ (2 / 3 : ℂ)) := by
      have : zetaCut I = χ I * (zc * phiC I ^ (2 / 3 : ℂ)) := by
        simp only [χ]; rw [div_mul_cancel₀ _ (hden I hI)]
      rw [this, ← he]; ring
    have him : ∀ w : ℂ, ((zc : ℂ) * cexp w).im = zc * (Real.exp w.re * Real.sin w.im) := by
      intro w; rw [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_im]
    have hpow : ∀ k : ℕ, ω ^ k * phiC I ^ (2 / 3 : ℂ) =
        cexp (k * (2 * π * I / 3) + log (phiC I) * (2 / 3)) := by
      intro k
      rw [cpow_def_of_ne_zero hφ0, Complex.exp_add, Complex.exp_natCast_mul]
      simp only [ω]; push_cast; ring_nf
    have himw : ∀ k : ℕ, (k * (2 * π * I / 3) + log (phiC I) * (2 / 3) : ℂ).im =
        k * (2 * π / 3) + α * (2 / 3) := by
      intro k
      simp only [add_im, mul_im, natCast_re, natCast_im, log_im, log_re, div_ofNat_im,
        div_ofNat_re, ofReal_re, ofReal_im, I_re, I_im, mul_re]
      norm_num; ring
    interval_cases i
    · rw [← he, pow_zero]
    all_goals exfalso
    all_goals rw [hζ, hpow, him, himw] at hζI
    · have hs : 0 < Real.sin (((1 : ℕ) : ℝ) * (2 * π / 3) + α * (2 / 3)) :=
        Real.sin_pos_of_pos_of_lt_pi (by push_cast; linarith) (by push_cast; linarith)
      have := mul_pos zc_pos (mul_pos
        (Real.exp_pos ((((1 : ℕ) : ℂ) * (2 * π * I / 3) + log (phiC I) * (2 / 3) : ℂ).re)) hs)
      linarith
    · have hs : 0 < Real.sin (((2 : ℕ) : ℝ) * (2 * π / 3) + α * (2 / 3)) :=
        Real.sin_pos_of_pos_of_lt_pi (by push_cast; linarith) (by push_cast; linarith)
      have := mul_pos zc_pos (mul_pos
        (Real.exp_pos ((((2 : ℕ) : ℂ) * (2 * π * I / 3) + log (phiC I) * (2 / 3) : ℂ).re)) hs)
      linarith
  have := hconst.trans hχI
  simp only [χ] at this
  rw [div_eq_one_iff_eq (hden z hz)] at this
  exact this

/-! ### The upper half-plane -/

/-- **`ℑζ(z) < 0` for `ℑz > 0`**. -/
theorem zetaCut_im_neg {z : ℂ} (him : 0 < z.im) : (zetaCut z).im < 0 := by
  rcases lt_or_ge 0 z.re with hre | hre
  · exact zetaCut_im_neg_of_re_pos hre him
  · rw [zetaCut_eq_on_ucQ ⟨hre, him⟩]
    have hφ := phiC_im_neg hre him
    have hφ0 : phiC z ≠ 0 := fun h => by rw [h] at hφ; simp at hφ
    rw [cpow_def_of_ne_zero hφ0, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      Complex.exp_im]
    have hα := Complex.arg_neg_iff.2 hφ
    have hα0 := Complex.neg_pi_lt_arg (phiC z)
    have him' : (log (phiC z) * (2 / 3)).im = arg (phiC z) * (2 / 3) := by
      simp [log_im]
    rw [him']
    have hs : Real.sin (arg (phiC z) * (2 / 3)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg zc_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hs)

theorem zetaCut_mem_slitPlane_of_im_pos {z : ℂ} (him : 0 < z.im) : zetaCut z ∈ slitPlane :=
  Or.inr (zetaCut_im_neg him).ne

theorem zetaCut_cpow_on_ucQ {z : ℂ} (hz : z ∈ ucQ) : zetaCut z ^ (3 / 2 : ℂ) = 3 / 2 * phiC z := by
  have hφ := phiC_im_neg hz.1 hz.2
  have hφ0 : phiC z ≠ 0 := fun h => by rw [h] at hφ; simp at hφ
  have hα := Complex.arg_neg_iff.2 hφ
  have hα0 := Complex.neg_pi_lt_arg (phiC z)
  rw [zetaCut_eq_on_ucQ hz, zc_eq_exp, cpow_def_of_ne_zero hφ0, ← Complex.exp_add]
  set L := log (3 / 2) * (2 / 3) + log (phiC z) * (2 / 3)
  have hL : L.im = arg (phiC z) * (2 / 3) := by
    simp only [L, add_im, mul_im, log_im, log_re]
    have : arg (3 / 2 : ℂ) = 0 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    rw [this]; norm_num
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero L),
    log_exp (by rw [hL]; linarith) (by rw [hL]; linarith),
    show L * (3 / 2) = log (3 / 2) + log (phiC z) by simp only [L]; ring, Complex.exp_add,
    Complex.exp_log (by norm_num), Complex.exp_log hφ0]

/-- **`(2/3)ζ^{3/2} = φ` on the upper half-plane** (principal power). -/
theorem zetaCut_cpow_three_halves {z : ℂ} (him : 0 < z.im) :
    zetaCut z ^ (3 / 2 : ℂ) = 3 / 2 * phiC z := by
  set H := {v : ℂ | 0 < v.im}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt (r := 0)).isPreconnected
  have hd : DifferentiableOn ℂ (fun v => zetaCut v ^ (3 / 2 : ℂ) - 3 / 2 * phiC v) H := by
    intro v (hv : 0 < v.im)
    have hv' : v ∈ slitPlane := Or.inr hv.ne'
    have h1 := (differentiableOn_zetaCut.differentiableAt (isOpen_slitPlane.mem_nhds hv')).hasDerivAt
    have h2 := h1.cpow_const (c := 3 / 2) (zetaCut_mem_slitPlane_of_im_pos hv)
    have h3 := differentiableOn_phiC.differentiableAt
      (isOpen_om0.mem_nhds (mem_om0_of_im_ne_zero hv.ne'))
    exact (h2.differentiableAt.sub (h3.const_mul _)).differentiableWithinAt
  have hz0 : (-1 + I) ∈ H := by simp [H]
  have hev : (fun v => zetaCut v ^ (3 / 2 : ℂ) - 3 / 2 * phiC v) =ᶠ[𝓝 (-1 + I)] 0 := by
    have hopen : IsOpen {v : ℂ | v.re < 0 ∧ 0 < v.im} :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds (by simp : (-1 + I) ∈ {v : ℂ | v.re < 0 ∧ 0 < v.im})]
      with v hv
    simp [zetaCut_cpow_on_ucQ ⟨hv.1.le, hv.2⟩]
  have := (hd.analyticOnNhd hH).eqOn_zero_of_preconnected_of_eventuallyEq_zero hHc hz0 hev
    (show z ∈ H from him)
  simpa [sub_eq_zero] using this

theorem arg_ne_pi_of_mem_slitPlane {u : ℂ} (hu : u ∈ slitPlane) : arg u ≠ π :=
  fun h => by rw [mem_slitPlane_iff_arg] at hu; exact hu.1 h

theorem cw_conj {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) : cw (conj z) = conj (cw z) := by
  have hc : conj (1 - z ^ 2) ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hz ⊢
    rw [Complex.conj_re, Complex.conj_im, neg_ne_zero]; exact hz
  have h := cpow_conj (conj (1 - z ^ 2)) (1 / 2) (arg_ne_pi_of_mem_slitPlane hc)
  have h12 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [h12, conj_conj] at h
  rw [cw, cw, show 1 - conj z ^ 2 = conj (1 - z ^ 2) by simp, h]

theorem phiC_conj {z : ℂ} (hz : z ∈ om0) : phiC (conj z) = conj (phiC z) := by
  rw [phiC, phiC, cw_conj hz.2, ← map_one (starRingEnd ℂ), ← map_add,
    log_conj _ (arg_ne_pi_of_mem_slitPlane (one_add_cw_mem hz.2)),
    log_conj _ (arg_ne_pi_of_mem_slitPlane hz.1)]
  simp

/-- `(2/3)ζ^{3/2} = φ` off the real axis. -/
theorem zetaCut_cpow_three_halves' {z : ℂ} (him : z.im ≠ 0) :
    zetaCut z ^ (3 / 2 : ℂ) = 3 / 2 * phiC z := by
  rcases lt_or_gt_of_ne him with h | h
  · have hc : 0 < (conj z).im := by simpa using h
    have hz : z ∈ slitPlane := Or.inr him
    have e1 : zetaCut z = conj (zetaCut (conj z)) := by
      rw [← zetaCut_conj (Or.inr (by simpa using him) : conj z ∈ slitPlane), conj_conj]
    have hs := zetaCut_mem_slitPlane_of_im_pos hc
    have hc' : (conj (zetaCut (conj z))).arg ≠ π := by
      refine arg_ne_pi_of_mem_slitPlane (Or.inr ?_)
      simpa using (zetaCut_im_neg hc).ne
    have h2 := cpow_conj (conj (zetaCut (conj z))) (3 / 2) hc'
    simp only [map_div₀, map_ofNat, conj_conj] at h2
    have h32 : conj (3 / 2 : ℂ) = 3 / 2 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
    rw [e1, h2, zetaCut_cpow_three_halves hc, map_mul, phiC_conj (mem_om0_of_im_ne_zero
      (by simpa using him)), conj_conj, h32]
  · exact zetaCut_cpow_three_halves h

/-- `ℜ((2/3)ζ^{3/2}) = −log|z e^w/(1 + w)|` off the real axis. -/
theorem re_zetaCut_cpow {z : ℂ} (him : z.im ≠ 0) :
    (zetaCut z ^ (3 / 2 : ℂ)).re = -(3 / 2) * Real.log (kapF z) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at him; simp at him
  rw [zetaCut_cpow_three_halves' him, kapF_eq_exp hz0, Real.log_exp]
  simp

end Azurite.DLMF
