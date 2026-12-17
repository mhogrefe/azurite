/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.HalfPlane
public import Azurite.Texts.DLMF.Chapter1.Section13Primitive
public import Azurite.Texts.DLMF.Chapter8.Section12W
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

/-!
# Continuous logarithms on the closed right half-plane

`exists_log_closedRHP`: if `Q` is continuous and zero-free on `ℜζ ≥ 0`, holomorphic and zero-free
on `ℂ ∖ (−∞, 0]`, and `|Q(ζ) − 1| ≤ K/|ζ|` for `|ζ| ≥ R₁ ≥ 2K`, then `Q = e^L` with `L`
continuous on `ℜζ ≥ 0`, holomorphic on `ℜζ > 0`, and `|L(ζ)| ≤ (3/2)K/|ζ|` for `|ζ| ≥ R₁`.

`L` is a primitive of `Q′/Q` on the slit plane (simply connected, §1.13), corrected by a
constant so that `L = Log Q` far out; near `0` it equals `Log(Q/Q(0)) + c`. Both corrections use
that a continuous function with `e^f = 1` on a connected set is constant (`eq_of_exp_eq_one`),
on polar images of rectangles.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

theorem isSimplyConnectedDLMF_slitPlane : IsSimplyConnectedDLMF slitPlane := by
  refine isSimplyConnectedDLMF_of_rays isOpen_slitPlane fun p hp => ⟨p + 1, by simp, ?_⟩
  intro t ht hmem
  rw [mem_slitPlane_iff] at hp hmem
  push Not at hp
  have e : p + 1 + t • (p - (p + 1)) = p + ((1 - t : ℝ) : ℂ) := by
    simp only [real_smul]; push_cast; ring
  rw [e] at hmem
  rcases hmem with h | h
  · simp only [add_re, ofReal_re] at h; linarith [hp.1]
  · simp only [add_im, ofReal_im, add_zero] at h; exact h hp.2

theorem isConnected_slitPlane : IsConnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected

/-- A continuous `f` with `e^f = 1` on a preconnected set is constant there. -/
theorem eq_of_exp_eq_one {S : Set ℂ} (hS : IsPreconnected S) {f : ℂ → ℂ}
    (hf : ContinuousOn f S) (he : ∀ ζ ∈ S, cexp (f ζ) = 1) {a b : ℂ} (ha : a ∈ S)
    (hb : b ∈ S) : f a = f b := by
  have hint : ∀ ζ ∈ S, ∃ n : ℤ, f ζ = n * (2 * π * I) := fun ζ hζ =>
    Complex.exp_eq_one_iff.1 (he ζ hζ)
  set g : ℂ → ℝ := fun ζ => (f ζ).im / (2 * π) with hg
  have hgc : ContinuousOn g S := (continuous_im.comp_continuousOn hf).div_const _
  have hgn : ∀ ζ ∈ S, ∃ n : ℤ, g ζ = n ∧ f ζ = n * (2 * π * I) := fun ζ hζ => by
    obtain ⟨n, hn⟩ := hint ζ hζ
    refine ⟨n, ?_, hn⟩
    simp only [hg, hn]
    simp [Real.pi_ne_zero]
  obtain ⟨na, hga, hfa⟩ := hgn a ha
  obtain ⟨nb, hgb, hfb⟩ := hgn b hb
  suffices na = nb by rw [hfa, hfb, this]
  by_contra hne
  have key : ∀ {x y : ℂ} {nx ny : ℤ}, x ∈ S → y ∈ S → g x = nx → g y = ny → nx < ny → False := by
    intro x y nx ny hx hy hgx hgy hlt
    have hmem : ((nx : ℝ) + 1 / 2) ∈ Icc (g x) (g y) := by
      rw [hgx, hgy]
      have : (nx : ℝ) + 1 ≤ ny := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨w, hw, hgw⟩ := hS.intermediate_value hx hy hgc hmem
    obtain ⟨nw, hnw, -⟩ := hgn w hw
    rw [hnw] at hgw
    have h1 : ((nw - nx : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have h2 : (0 : ℝ) < ((nw - nx : ℤ) : ℝ) := by rw [h1]; norm_num
    have h3 : ((nw - nx : ℤ) : ℝ) < 1 := by rw [h1]; norm_num
    have h2' : 0 < nw - nx := by exact_mod_cast h2
    have h3' : nw - nx < 1 := by exact_mod_cast h3
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key ha hb hga hgb h
  · exact key hb ha hgb hga h

/-- The polar image of `I × [−π/2, π/2]`. -/
theorem image_polar_eq {J : Set ℝ} (hI : J ⊆ Ioi 0) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) '' (J ×ˢ Icc (-(π / 2)) (π / 2)) =
      {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ∈ J} := by
  ext ζ
  constructor
  · rintro ⟨⟨ρ, α⟩, ⟨hρ, hα⟩, rfl⟩
    have hρ0 : 0 < ρ := hI hρ
    refine ⟨?_, ?_⟩
    · simp only [re_ofReal_mul]
      rw [exp_ofReal_mul_I_re]
      exact mul_nonneg hρ0.le (Real.cos_nonneg_of_mem_Icc hα)
    · rwa [norm_mul, Complex.norm_real, norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hρ0.le]
  · rintro ⟨hre, hn⟩
    refine ⟨(‖ζ‖, arg ζ), ⟨hn, ?_⟩, norm_mul_exp_arg_mul_I ζ⟩
    have := (abs_arg_le_pi_div_two_iff.2 hre)
    exact ⟨by linarith [neg_abs_le (arg ζ)], le_trans (le_abs_self _) this⟩

theorem isPreconnected_polar {J : Set ℝ} (hI : J ⊆ Ioi 0) (hIc : IsPreconnected J) :
    IsPreconnected {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ∈ J} := by
  rw [← image_polar_eq hI]
  exact (hIc.prod isPreconnected_Icc).image _ (by fun_prop)

theorem rhp_mem_slitPlane {ζ : ℂ} (hre : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : ζ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hre.lt_or_eq with h | h
  · left; exact h
  · right; intro him; exact h0 (Complex.ext h.symm him)

/-- **Continuous logarithm on the closed right half-plane.** -/
theorem exists_log_closedRHP {Q : ℂ → ℂ} (hQc : ContinuousOn Q closedRHP)
    (hQd : DifferentiableOn ℂ Q slitPlane) (hQ0 : ∀ ζ ∈ closedRHP, Q ζ ≠ 0)
    (hQs : ∀ ζ ∈ slitPlane, Q ζ ≠ 0) {K R1 : ℝ} (hR1 : 0 < R1) (hKR : 2 * K ≤ R1)
    (hbnd : ∀ ζ : ℂ, 0 ≤ ζ.re → R1 ≤ ‖ζ‖ → ‖Q ζ - 1‖ ≤ K / ‖ζ‖) :
    ∃ L : ℂ → ℂ, ContinuousOn L closedRHP ∧ DifferentiableOn ℂ L openRHP ∧
      (∀ ζ ∈ closedRHP, cexp (L ζ) = Q ζ) ∧
      ∀ ζ : ℂ, 0 ≤ ζ.re → R1 ≤ ‖ζ‖ → ‖L ζ‖ ≤ 3 / 2 * (K / ‖ζ‖) := by
  -- the primitive of `Q′/Q`
  have hlogd : DifferentiableOn ℂ (fun z => deriv Q z / Q z) slitPlane :=
    (hQd.deriv isOpen_slitPlane).div hQd hQs
  obtain ⟨H, hH1, hHd⟩ := exists_primitive_of_simplyConnected isOpen_slitPlane
    isConnected_slitPlane isSimplyConnectedDLMF_slitPlane hlogd one_mem_slitPlane
  have hE : ∀ z ∈ slitPlane, Q z * cexp (-H z) = Q 1 := by
    intro z hz
    have hd : ∀ w ∈ slitPlane, HasDerivAt (fun w => Q w * cexp (-H w)) 0 w := fun w hw => by
      have hQw := (hQd.differentiableAt (isOpen_slitPlane.mem_nhds hw)).hasDerivAt
      have h := hQw.mul (hHd w hw).neg.cexp
      refine h.congr_deriv ?_
      have := hQs w hw
      field_simp
      ring
    have := isOpen_slitPlane.is_const_of_deriv_eq_zero isConnected_slitPlane.isPreconnected
      (f := fun w => Q w * cexp (-H w))
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz one_mem_slitPlane
    simpa [hH1] using this
  set L0 : ℂ → ℂ := fun z => H z + log (Q 1) with hL0
  have hL0e : ∀ z ∈ slitPlane, cexp (L0 z) = Q z := fun z hz => by
    have h := hE z hz
    have h1 := hQs 1 one_mem_slitPlane
    have hQz : Q z = Q 1 * cexp (H z) := by
      rw [← h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    simp only [hL0, Complex.exp_add, exp_log h1, hQz]
    ring
  -- far out: `L0 − Log Q` is constant
  set Sinf := {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ∈ Ici R1} with hSinf
  have hSinf_slit : ∀ ζ ∈ Sinf, ζ ∈ slitPlane := fun ζ hζ =>
    rhp_mem_slitPlane hζ.1 (norm_pos_iff.1 (lt_of_lt_of_le hR1 hζ.2))
  have hQnear : ∀ ζ ∈ Sinf, ‖Q ζ - 1‖ ≤ 1 / 2 := fun ζ hζ => by
    have h := hbnd ζ hζ.1 hζ.2
    have hz : 0 < ‖ζ‖ := lt_of_lt_of_le hR1 hζ.2
    refine h.trans ?_
    rw [div_le_iff₀ hz]
    have h2 := hζ.2
    simp only [mem_Ici] at h2
    linarith
  have hQslit : ∀ ζ ∈ Sinf, Q ζ ∈ slitPlane := fun ζ hζ => by
    rw [mem_slitPlane_iff]; left
    have h := hQnear ζ hζ
    have h2 := abs_re_le_norm (Q ζ - 1)
    rw [sub_re, one_re] at h2
    have := abs_le.1 (h2.trans h)
    linarith [this.1]
  have hpR : (R1 : ℂ) ∈ Sinf := ⟨by simp [hR1.le], by simp [abs_of_pos hR1]⟩
  set k := L0 R1 - log (Q R1) with hk
  have hconst : ∀ ζ ∈ Sinf, L0 ζ - log (Q ζ) = k := fun ζ hζ =>
    eq_of_exp_eq_one (isPreconnected_polar (fun _ h => lt_of_lt_of_le hR1 h) isPreconnected_Ici)
      (f := fun ζ => L0 ζ - log (Q ζ))
      (fun w hw => ((hHd w (hSinf_slit w hw)).continuousAt.add continuousAt_const).sub
        (ContinuousAt.clog (hQd.continuousOn.continuousAt (isOpen_slitPlane.mem_nhds
          (hSinf_slit w hw))) (hQslit w hw)) |>.continuousWithinAt)
      (fun w hw => by
        simp only [Complex.exp_sub, hL0e w (hSinf_slit w hw),
          exp_log (slitPlane_ne_zero (hQslit w hw)), div_self (slitPlane_ne_zero (hQslit w hw))])
      hζ hpR
  have hk1 : cexp k = 1 := by
    simp only [hk, Complex.exp_sub, hL0e _ (hSinf_slit _ hpR),
      exp_log (slitPlane_ne_zero (hQslit _ hpR)), div_self (slitPlane_ne_zero (hQslit _ hpR))]
  set L1 : ℂ → ℂ := fun z => L0 z - k with hL1
  have hL1e : ∀ z ∈ slitPlane, cexp (L1 z) = Q z := fun z hz => by
    simp only [hL1, Complex.exp_sub, hL0e z hz, hk1, div_one]
  have hL1far : ∀ ζ ∈ Sinf, L1 ζ = log (Q ζ) := fun ζ hζ => by
    simp only [hL1]; rw [← hconst ζ hζ]; ring
  -- near `0`
  have hQ00 := hQ0 0 (by simp [closedRHP])
  have hcw : ContinuousWithinAt (fun ζ => Q ζ / Q 0) closedRHP 0 :=
    (hQc 0 (by simp [closedRHP])).div_const _
  obtain ⟨r, hr, hrb⟩ := Metric.continuousWithinAt_iff.1 hcw (1 / 2) (by norm_num)
  set r' := r / 2 with hr'
  have hr'0 : 0 < r' := by positivity
  set S0 := {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ∈ Ioc 0 r'} with hS0
  have hS0_slit : ∀ ζ ∈ S0, ζ ∈ slitPlane := fun ζ hζ =>
    rhp_mem_slitPlane hζ.1 (norm_pos_iff.1 hζ.2.1)
  have hnear : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ r' → Q ζ / Q 0 ∈ slitPlane := fun ζ hre hn => by
    have h := hrb (x := ζ) hre (by rw [dist_zero_right]; linarith)
    rw [div_self hQ00, dist_eq_norm] at h
    rw [mem_slitPlane_iff]; left
    have := (abs_re_le_norm (Q ζ / Q 0 - 1)).trans h.le
    rw [sub_re, one_re] at this
    linarith [(abs_le.1 this).1]
  have hpr : (r' : ℂ) ∈ S0 := ⟨by simp [hr'0.le], by simp [abs_of_pos hr'0, hr'0]⟩
  set c0 := L1 r' - log (Q r' / Q 0) with hc0
  have hconst0 : ∀ ζ ∈ S0, L1 ζ - log (Q ζ / Q 0) = c0 := fun ζ hζ => by
    have hdiff := eq_of_exp_eq_one (S := S0) (isPreconnected_polar (fun _ h => h.1)
      isPreconnected_Ioc) (f := fun ζ => L1 ζ - log (Q ζ / Q 0) - log (Q 0))
      (fun w hw => ((((hHd w (hS0_slit w hw)).continuousAt.add continuousAt_const).sub
        continuousAt_const).sub (ContinuousAt.clog ((hQd.continuousOn.continuousAt
          (isOpen_slitPlane.mem_nhds (hS0_slit w hw))).div_const _)
          (hnear w hw.1 hw.2.2))).sub continuousAt_const |>.continuousWithinAt)
      (fun w hw => by
        have hn := slitPlane_ne_zero (hnear w hw.1 hw.2.2)
        have hQw := hQs w (hS0_slit w hw)
        simp only [Complex.exp_sub, hL1e w (hS0_slit w hw), exp_log hn, exp_log hQ00]
        field_simp)
      hζ hpr
    rw [hc0]; linear_combination hdiff
  -- the logarithm
  set L : ℂ → ℂ := fun ζ => if ζ = 0 then c0 else L1 ζ with hL
  have hLeq0 : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ r' → L ζ = log (Q ζ / Q 0) + c0 := fun ζ hre hn => by
    by_cases h0 : ζ = 0
    · subst h0; simp [hL, div_self hQ00]
    · simp only [hL, h0, ite_false]
      rw [← hconst0 ζ ⟨hre, norm_pos_iff.2 h0, hn⟩]; ring
  have hLne : ∀ ζ ≠ 0, L =ᶠ[𝓝 ζ] L1 := fun ζ hζ => by
    filter_upwards [isOpen_ne.mem_nhds hζ] with w hw
    simp [hL, hw]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    by_cases h0 : ζ = 0
    · subst h0
      have hg : ContinuousWithinAt (fun ζ => log (Q ζ / Q 0) + c0) closedRHP 0 := by
        refine (ContinuousAt.comp_continuousWithinAt (g := log) ?_ hcw).add continuousWithinAt_const
        rw [div_self hQ00]; exact continuousAt_clog one_mem_slitPlane
      refine hg.congr_of_eventuallyEq ?_ (hLeq0 0 le_rfl (by simp [hr'0.le]))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds 0 hr'0)]
        with w hw hwb
      exact hLeq0 w hw (by simpa using hwb)
    · have hs := rhp_mem_slitPlane hζ h0
      exact ((hHd ζ hs).continuousAt.add continuousAt_const |>.sub continuousAt_const
        |>.congr (hLne ζ h0).symm).continuousWithinAt
  · intro ζ hζ
    have h0 : ζ ≠ 0 := fun h => by simp [h, openRHP] at hζ
    have hs := rhp_mem_slitPlane (le_of_lt hζ) h0
    exact (((hHd ζ hs).differentiableAt.add (differentiableAt_const _)).sub
      (differentiableAt_const _)).congr_of_eventuallyEq (hLne ζ h0) |>.differentiableWithinAt
  · intro ζ hζ
    by_cases h0 : ζ = 0
    · subst h0
      simp only [hL, ite_true]
      have hn := slitPlane_ne_zero (hnear _ hpr.1 hpr.2.2)
      have hQr := hQs _ (hS0_slit _ hpr)
      rw [hc0, Complex.exp_sub, hL1e _ (hS0_slit _ hpr), exp_log hn]
      field_simp
    · simp only [hL, h0, ite_false]
      exact hL1e ζ (rhp_mem_slitPlane hζ h0)
  · intro ζ hre hR
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hR1 hR)
    have hmem : ζ ∈ Sinf := ⟨hre, hR⟩
    simp only [hL, h0, ite_false]
    rw [hL1far ζ hmem, show Q ζ = 1 + (Q ζ - 1) by ring]
    exact (norm_log_one_add_half_le_self (hQnear ζ hmem)).trans
      (mul_le_mul_of_nonneg_left (hbnd ζ hre hR) (by norm_num))

end Azurite.DLMF
