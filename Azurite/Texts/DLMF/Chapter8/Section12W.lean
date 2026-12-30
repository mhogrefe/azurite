/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12SectorBound
public import Azurite.Texts.DLMF.Chapter3.Section7

@[expose] public section

/-!
# DLMF §8.12: `η` as a function of `w = ln λ`

For complex `λ` the functions of §8.12 live on the Riemann surface of the logarithm. With
`w = ln λ`, `½η² = φ(w) = e^w − 1 − w` (`phiW`) is entire, and its only zero in

`Ω = {|ℑw| < 2π} ∪ {ℜw < 0}` (`etaOm`)

is the double zero at `w = 0` (`phiW_ne_zero`; the other zeros have `ℜw > 0`, `|ℑw| > 2π`).
`Ω` is a simply-connected domain, so `2φ(w)/w²` has a holomorphic logarithm there
(`etaLog`), and

`η(w) = w exp(½ etaLog w)` (`etaW`)

is the branch of 8.12.1: holomorphic on `Ω`, `η² = 2φ` (`etaW_sq`), `η′(0) = 1`
(`hasDerivAt_etaW_zero`), `η′ = (e^w − 1)/η` off `0` (`hasDerivAt_etaW`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### Simply-connected domains from rays -/

/-- An open set whose complement is a union of closed rays to `∞` is simply connected in the
sense of §1.13(i). -/
theorem isSimplyConnectedDLMF_of_rays {D : Set ℂ} (hDo : IsOpen D)
    (h : ∀ p ∉ D, ∃ c, p ≠ c ∧ ∀ t : ℝ, 1 ≤ t → c + t • (p - c) ∉ D) :
    IsSimplyConnectedDLMF D := by
  rw [IsSimplyConnectedDLMF]
  have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' D)ᶜ :=
    (OnePoint.isOpen_image_coe.mpr hDo).isClosed_compl
  refine ⟨⟨OnePoint.infty, fun ⟨x, _, hx⟩ => OnePoint.coe_ne_infty x hx⟩,
    isPreconnected_of_forall OnePoint.infty fun y hy => ?_⟩
  induction y using OnePoint.rec with
  | infty => exact ⟨{OnePoint.infty}, by simp, rfl, rfl, isPreconnected_singleton⟩
  | coe p =>
    have hp : p ∉ D := fun h => hy ⟨p, h, rfl⟩
    obtain ⟨c, hpc, hray⟩ := h p hp
    set R := ((fun t : ℝ => c + t • (p - c)) '' Ici 1)
    have hcont : Continuous fun t : ℝ => c + t • (p - c) := by fun_prop
    have hRc : IsPreconnected R := isPreconnected_Ici.image _ hcont.continuousOn
    refine ⟨closure (((↑) : ℂ → OnePoint ℂ) '' R), ?_, infty_mem_closure_ray hpc,
      subset_closure ⟨p, ⟨1, self_mem_Ici, by simp⟩, rfl⟩,
      (hRc.image _ OnePoint.continuous_coe.continuousOn).closure⟩
    refine closure_minimal ?_ hcl
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨x, hx, hxe⟩
    rw [OnePoint.coe_injective.eq_iff] at hxe
    subst hxe
    exact hray t ht hx

/-! ### `φ(w) = e^w − 1 − w` and the domain `Ω` -/

/-- `φ(w) = e^w − 1 − w = ½η²`. -/
noncomputable def phiW (w : ℂ) : ℂ := cexp w - 1 - w

/-- `Ω = {|ℑw| < 2π} ∪ {ℜw < 0}`. -/
def etaOm : Set ℂ := {w | |w.im| < 2 * π ∨ w.re < 0}

theorem differentiable_phiW : Differentiable ℂ phiW := by
  unfold phiW; fun_prop

theorem hasDerivAt_phiW (w : ℂ) : HasDerivAt phiW (cexp w - 1) w := by
  have := ((Complex.hasDerivAt_exp w).sub_const 1).sub (hasDerivAt_id' w)
  exact this

theorem phiW_zero : phiW 0 = 0 := by simp [phiW]

theorem phiW_conj (w : ℂ) : phiW (starRingEnd ℂ w) = starRingEnd ℂ (phiW w) := by
  simp [phiW, Complex.exp_conj]

theorem phiW_re (w : ℂ) : (phiW w).re = Real.exp w.re * Real.cos w.im - 1 - w.re := by
  simp [phiW, Complex.exp_re]

theorem phiW_im (w : ℂ) : (phiW w).im = Real.exp w.re * Real.sin w.im - w.im := by
  simp [phiW, Complex.exp_im]

theorem zero_mem_etaOm : (0 : ℂ) ∈ etaOm := Or.inl (by simp; positivity)

theorem isOpen_etaOm : IsOpen etaOm := by
  have h1 : IsOpen {w : ℂ | |w.im| < 2 * π} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have h2 : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  exact h1.union h2

theorem conj_mem_etaOm {w : ℂ} (hw : w ∈ etaOm) : starRingEnd ℂ w ∈ etaOm := by
  rcases hw with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

theorem starConvex_etaOm : StarConvex ℝ (0 : ℂ) etaOm := by
  intro w hw a b ha hb hab
  rw [smul_zero, zero_add]
  rcases hb.eq_or_lt with rfl | hb0
  · simpa using zero_mem_etaOm
  have hb1 : b ≤ 1 := by linarith
  rcases hw with h | h
  · left
    simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rw [abs_mul, abs_of_pos hb0]
    calc b * |w.im| ≤ 1 * |w.im| := by gcongr
      _ < 2 * π := by rwa [one_mul]
  · right
    simp only [real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hb0 h

theorem isConnected_etaOm : IsConnected etaOm :=
  (starConvex_etaOm.isPathConnected zero_mem_etaOm).isConnected

theorem isSimplyConnectedDLMF_etaOm : IsSimplyConnectedDLMF etaOm := by
  refine isSimplyConnectedDLMF_of_rays isOpen_etaOm fun p hp => ⟨p - 1, by
    intro h; have := congrArg Complex.re h; simp at this; linarith, fun t ht hmem => hp ?_⟩
  have hp' : ¬ (|p.im| < 2 * π ∨ p.re < 0) := hp
  push Not at hp'
  have e : p - 1 + t • (p - (p - 1)) = p + ((t - 1 : ℝ) : ℂ) := by
    simp only [real_smul]; push_cast; ring
  rw [e] at hmem
  rcases hmem with h | h
  · left; simpa using h
  · right
    simp only [add_re, ofReal_re] at h
    linarith

/-- The only zero of `φ` in `Ω` with `ℑw ≥ 0` is `w = 0`. -/
theorem phiW_ne_zero_of_im_nonneg {w : ℂ} (hw : w ∈ etaOm) (h0 : w ≠ 0) (him : 0 ≤ w.im) :
    phiW w ≠ 0 := by
  intro hφ
  have hre := congrArg Complex.re hφ
  have hi := congrArg Complex.im hφ
  rw [phiW_re, zero_re] at hre
  rw [phiW_im, zero_im] at hi
  set u := w.re
  set v := w.im
  have hE := Real.exp_pos u
  rcases him.eq_or_lt with hv0 | hv
  · -- `v = 0`
    rw [← hv0, Real.cos_zero, mul_one] at hre
    have hu : u = 0 := by
      by_contra hne
      have := Real.add_one_lt_exp hne
      linarith
    exact h0 (Complex.ext hu hv0.symm)
  -- `v > 0`: `e^u sin v = v`
  have hsin : 0 < Real.sin v := by
    by_contra hs
    push Not at hs
    nlinarith
  have hsv : Real.sin v < v := Real.sin_lt hv
  have hu : 0 < u := by
    by_contra hu
    push Not at hu
    have : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    nlinarith
  have hcos : 0 < Real.cos v := by
    by_contra hc
    push Not at hc
    nlinarith
  -- so `v < π/2`, and `tan v = v/(1 + u) < v`
  have hvpi : v < π / 2 := by
    by_contra hge
    push Not at hge
    rcases hw with h | h
    · rw [abs_of_pos hv] at h
      by_cases hv2 : v ≤ π
      · have : Real.cos v ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
        linarith
      · push Not at hv2
        have : Real.sin v < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := v - π) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        linarith
    · linarith
  have htan := Real.lt_tan hv hvpi
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
  -- `v cos v < sin v`, times `e^u`: `v (1 + u) < v`
  have h1 : v * (Real.exp u * Real.cos v) < Real.exp u * Real.sin v := by nlinarith
  have h2 : Real.exp u * Real.cos v = 1 + u := by linarith
  have h3 : Real.exp u * Real.sin v = v := by linarith
  rw [h2, h3] at h1
  nlinarith

/-- **The zeros of `φ` in `Ω`**: only `w = 0`. -/
theorem phiW_ne_zero {w : ℂ} (hw : w ∈ etaOm) (h0 : w ≠ 0) : phiW w ≠ 0 := by
  rcases le_total 0 w.im with h | h
  · exact phiW_ne_zero_of_im_nonneg hw h0 h
  · intro hφ
    refine phiW_ne_zero_of_im_nonneg (conj_mem_etaOm hw) (by simpa using h0) (by simpa using h) ?_
    rw [phiW_conj, hφ, map_zero]

/-! ### `2φ(w)/w²` -/

/-- `g(w) = 2φ(w)/w²`, entire, `g(0) = 1`. -/
noncomputable def gW (w : ℂ) : ℂ := 2 * dslope (dslope phiW 0) 0 w

theorem differentiable_gW : Differentiable ℂ gW := by
  have h1 : Differentiable ℂ (dslope phiW 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact differentiable_phiW
  have h2 : Differentiable ℂ (dslope (dslope phiW 0) 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact h1
  exact h2.const_mul 2

theorem gW_of_ne {w : ℂ} (hw : w ≠ 0) : gW w = 2 * phiW w / w ^ 2 := by
  have hd0 : dslope phiW 0 0 = 0 := by
    rw [dslope_same, (hasDerivAt_phiW 0).deriv]; simp
  rw [gW, dslope_of_ne _ hw, slope_def_field, dslope_of_ne _ hw, slope_def_field, hd0, phiW_zero]
  field_simp
  ring

theorem gW_zero : gW 0 = 1 := by
  have hcont : Tendsto gW (𝓝[≠] 0) (𝓝 (gW 0)) :=
    (differentiable_gW.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto gW (𝓝[≠] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun w hw hd => ?_⟩
    rw [dist_zero_right] at hd
    have hw0 : w ≠ 0 := hw
    have hn1 : ‖w‖ ≤ 1 := (hd.le).trans (min_le_left _ _)
    have hb := Complex.exp_bound hn1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [dist_eq_norm, gW_of_ne hw0, phiW]
    have e : 2 * (cexp w - 1 - w) / w ^ 2 - 1 = 2 * (cexp w - (1 + w + w ^ 2 / 2)) / w ^ 2 := by
      field_simp; ring
    rw [e, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, div_lt_iff₀ (by positivity)]
    have hlt : ‖w‖ < ε := hd.trans_le (min_le_right _ _)
    calc 2 * ‖cexp w - (1 + w + w ^ 2 / 2)‖ ≤ 2 * (‖w‖ ^ 3 * (2 / 9)) := by
          gcongr
      _ ≤ ‖w‖ ^ 3 := by nlinarith [pow_pos hwn 3]
      _ = ‖w‖ * ‖w‖ ^ 2 := by ring
      _ < ε * ‖w‖ ^ 2 := by gcongr
  exact tendsto_nhds_unique hcont hlim

theorem gW_ne_zero {w : ℂ} (hw : w ∈ etaOm) : gW w ≠ 0 := by
  by_cases h0 : w = 0
  · rw [h0, gW_zero]; exact one_ne_zero
  · rw [gW_of_ne h0]
    exact div_ne_zero (mul_ne_zero two_ne_zero (phiW_ne_zero hw h0)) (pow_ne_zero 2 h0)

theorem mul_gW (w : ℂ) : w ^ 2 * gW w = 2 * phiW w := by
  by_cases h0 : w = 0
  · rw [h0, phiW_zero]; simp
  · rw [gW_of_ne h0]; field_simp

/-! ### The logarithm of `g` and `η` -/

theorem exists_etaLog : ∃ L : ℂ → ℂ, L 0 = 0 ∧
    ∀ w ∈ etaOm, HasDerivAt L (deriv gW w / gW w) w :=
  exists_primitive_of_simplyConnected isOpen_etaOm isConnected_etaOm isSimplyConnectedDLMF_etaOm
    (fun w hw => ((differentiable_gW.differentiableOn.deriv isOpen_univ w (mem_univ w)).div
      (differentiable_gW w).differentiableWithinAt (gW_ne_zero hw)).mono (subset_univ _))
    zero_mem_etaOm

/-- A holomorphic logarithm of `g = 2φ/w²` on `Ω`, zero at `0`. -/
noncomputable def etaLog : ℂ → ℂ := Classical.choose exists_etaLog

theorem etaLog_zero : etaLog 0 = 0 := (Classical.choose_spec exists_etaLog).1

theorem hasDerivAt_etaLog {w : ℂ} (hw : w ∈ etaOm) :
    HasDerivAt etaLog (deriv gW w / gW w) w := (Classical.choose_spec exists_etaLog).2 w hw

theorem exp_etaLog {w : ℂ} (hw : w ∈ etaOm) : cexp (etaLog w) = gW w := by
  set k : ℂ → ℂ := fun w => gW w * cexp (-etaLog w) with hk
  have hd : ∀ z ∈ etaOm, HasDerivAt k 0 z := by
    intro z hz
    have h := (differentiable_gW z).hasDerivAt.mul (hasDerivAt_etaLog hz).neg.cexp
    refine h.congr_deriv ?_
    have := gW_ne_zero hz
    field_simp
    ring
  have hconst := isOpen_etaOm.is_const_of_deriv_eq_zero isConnected_etaOm.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hw zero_mem_etaOm
  simp only [hk, etaLog_zero, gW_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [Complex.exp_neg] at hconst
  have he := Complex.exp_ne_zero (etaLog w)
  field_simp at hconst
  exact hconst.symm

/-- **DLMF 8.12.1 on the Riemann surface**: `η` as a function of `w = ln λ`, holomorphic on
`Ω`. -/
noncomputable def etaW (w : ℂ) : ℂ := w * cexp (etaLog w / 2)

theorem etaW_zero : etaW 0 = 0 := by simp [etaW]

/-- `η² = 2(e^w − 1 − w)`. -/
theorem etaW_sq {w : ℂ} (hw : w ∈ etaOm) : etaW w ^ 2 = 2 * phiW w := by
  rw [etaW, mul_pow, ← Complex.exp_natCast_mul, ← mul_gW, ← exp_etaLog hw]
  congr 2
  push_cast; ring

theorem etaW_ne_zero {w : ℂ} (h0 : w ≠ 0) : etaW w ≠ 0 :=
  mul_ne_zero h0 (Complex.exp_ne_zero _)

theorem differentiableAt_etaW {w : ℂ} (hw : w ∈ etaOm) : DifferentiableAt ℂ etaW w := by
  unfold etaW
  exact differentiableAt_id.mul ((hasDerivAt_etaLog hw).differentiableAt.div_const 2).cexp

theorem differentiableOn_etaW : DifferentiableOn ℂ etaW etaOm := fun _ hw =>
  (differentiableAt_etaW hw).differentiableWithinAt

/-- `η′(0) = 1`: the branch with `η ∼ w` (`∼ λ − 1`). -/
theorem hasDerivAt_etaW_zero : HasDerivAt etaW 1 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).mul
    ((hasDerivAt_etaLog zero_mem_etaOm).div_const 2).cexp
  unfold etaW
  refine h.congr_deriv ?_
  simp [etaLog_zero]

/-- **DLMF 8.12.2** in the variable `w`: `dη/dw = (e^w − 1)/η`. -/
theorem hasDerivAt_etaW {w : ℂ} (hw : w ∈ etaOm) (h0 : w ≠ 0) :
    HasDerivAt etaW ((cexp w - 1) / etaW w) w := by
  have hd := (differentiableAt_etaW hw).hasDerivAt
  have hsq : (etaW ^ 2) =ᶠ[𝓝 w] fun z => 2 * phiW z := by
    filter_upwards [isOpen_etaOm.mem_nhds hw] with z hz
    simpa using etaW_sq hz
  have h1 : deriv (etaW ^ 2) w = 2 * etaW w * deriv etaW w := by
    simpa using (hd.pow 2).deriv
  have h2 := ((hasDerivAt_phiW w).const_mul 2).deriv
  rw [hsq.deriv_eq, h2] at h1
  have hη := etaW_ne_zero h0
  refine hd.congr_deriv ?_
  field_simp
  linear_combination (-1 / 2 : ℂ) * h1

end Azurite.DLMF
