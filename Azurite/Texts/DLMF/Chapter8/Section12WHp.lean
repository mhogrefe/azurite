/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WPath

@[expose] public section

/-!
# DLMF §8.12: the horizontal move in the plane of `p = z/|a|`

For `|p| ≥ 2` (`p = e^u e^{iψ} = z/|a|`) the path `p + t`, `t ≥ 0`, i.e.
`w(t) = w + ln(1 + t/p)`, has `d/dt ℜ(aφ) = |a| (1 − ℜ(e^{iθ}/(p + t))) ≥ |a|/2` as long as
`|p + t| ≥ 2`, and `|B| |w′| ≤ b (1 + |p + t|)^{1/2}/|p + t| ≤ b`. So the remainder changes by
at most `2 b |a/2|^{1/2} π^{−1/2} |e^{−aφ(w)}|` (`hp_step`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

/-- `p = z/|a| = e^u e^{iψ}`. -/
noncomputable def pOf (u ψ : ℝ) : ℂ := (Real.exp u : ℂ) * cexp (ψ * I)

theorem pOf_re (u ψ : ℝ) : (pOf u ψ).re = Real.exp u * Real.cos ψ := by
  rw [pOf, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem pOf_im (u ψ : ℝ) : (pOf u ψ).im = Real.exp u * Real.sin ψ := by
  rw [pOf, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem norm_pOf (u ψ : ℝ) : ‖pOf u ψ‖ = Real.exp u := by
  rw [pOf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos u).le]

theorem pOf_ne_zero (u ψ : ℝ) : pOf u ψ ≠ 0 := by
  rw [← norm_pos_iff, norm_pOf]; exact Real.exp_pos u

theorem wOf_eq (θ u ψ : ℝ) : wOf θ u ψ = (u : ℂ) + ((ψ - θ : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [wOf]

theorem cexp_wOf_mul (θ u ψ : ℝ) : cexp (wOf θ u ψ) * cexp (θ * I) = pOf u ψ := by
  rw [wOf_eq, pOf, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem pOf_re_im (w : ℂ) (θ : ℝ) : pOf w.re (θ + w.im) = cexp w * cexp (θ * I) := by
  have : w = wOf θ w.re (θ + w.im) := by apply Complex.ext <;> simp [wOf]
  rw [this, cexp_wOf_mul]
  simp

/-- The phase stays principal along the move: `|ψ + ph(1 + t/p)| ≤ π`. -/
theorem abs_add_arg_le {u ψ t : ℝ} (hψ : |ψ| ≤ π) (ht : 0 ≤ t)
    (hslit : 1 + (t : ℂ) / pOf u ψ ∈ slitPlane) :
    |ψ + arg (1 + (t : ℂ) / pOf u ψ)| ≤ π := by
  set z := 1 + (t : ℂ) / pOf u ψ with hz
  have hE := Real.exp_pos u
  have him : z.im = -(t * (Real.exp u * Real.sin ψ)) / normSq (pOf u ψ) := by
    rw [hz, add_im, one_im, zero_add, div_eq_mul_inv, im_ofReal_mul, inv_im, pOf_im]
    ring
  have hns : 0 < normSq (pOf u ψ) := normSq_pos.mpr (pOf_ne_zero u ψ)
  have hargπ : arg z ≠ π := (mem_slitPlane_iff_arg.mp hslit).1
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi z
  rcases le_or_gt 0 ψ with hpos | hneg
  · -- `sin ψ ≥ 0`, so `ℑ(1 + t/p) ≤ 0` and `ph ≤ 0`
    have hsin : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hpos (abs_le.mp hψ).2
    have hzim : z.im ≤ 0 := by
      rw [him]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg ht (mul_nonneg hE.le hsin)])
        hns.le
    have hargle : arg z ≤ 0 := by
      rcases hzim.eq_or_lt with h0 | hlt
      · have hre : 0 < z.re := by
          rcases mem_slitPlane_iff.mp hslit with h | h
          · exact h
          · exact absurd h0 h
        exact (Complex.arg_eq_zero_iff.mpr ⟨hre.le, h0⟩).le
      · exact (Complex.arg_neg_iff.mpr hlt).le
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hψ).2]
  · have hsin : Real.sin ψ ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg.le (abs_le.mp hψ).1
    have hzim : 0 ≤ z.im := by
      rw [him]
      exact div_nonneg (by nlinarith [mul_nonneg ht (mul_nonneg hE.le (neg_nonneg.mpr hsin))])
        hns.le
    have hargge : 0 ≤ arg z := Complex.arg_nonneg_iff.mpr hzim
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hψ).1]

/-- **The horizontal move in the `p`-plane**, from `p = e^u e^{iψ}` to `p + T`, while
`|p + t| ≥ 2`. -/
theorem hp_step (h : RemCtx a K δ₁ b N) (hθ : |arg a| ≤ π - δ₁) {u ψ T : ℝ} (hψ : |ψ| ≤ π)
    (hT : 0 ≤ T) (hp2 : ∀ t ∈ Icc 0 T, 2 ≤ ‖pOf u ψ + (t : ℂ)‖)
    (hslit : ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / pOf u ψ ∈ slitPlane) :
    ∃ u' ψ' : ℝ, |ψ'| ≤ π ∧ pOf u' ψ' = pOf u ψ + (T : ℂ) ∧
      ∀ D : ℝ, 0 ≤ D → Bd a K D u' ψ' → Bd a K (D + remC a * b * 2) u ψ := by
  set θ := arg a with hθdef
  set w := wOf θ u ψ with hw
  set p := pOf u ψ with hp
  have hp0 : p ≠ 0 := pOf_ne_zero u ψ
  have hpw : cexp w * cexp (θ * I) = p := cexp_wOf_mul θ u ψ
  have ha' : a = ‖a‖ * cexp (θ * I) := (Complex.norm_mul_exp_arg_mul_I a).symm
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr h.ha
  have hcθ : ‖cexp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set γ : ℝ → ℂ := fun t => w + Complex.log (1 + (t : ℂ) / p) with hγ
  have hγ0 : γ 0 = w := by simp [hγ]
  have hz0 : ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / p ≠ 0 := fun t ht => slitPlane_ne_zero (hslit t ht)
  have hpt : ∀ t : ℝ, 1 + (t : ℂ) / p = (p + t) / p := fun t => by field_simp
  -- `e^{γ(t)} e^{iθ} = p + t`
  have hexp : ∀ t ∈ Icc 0 T, cexp (γ t) * cexp (θ * I) = p + t := by
    intro t ht
    rw [hγ]
    simp only
    rw [Complex.exp_add, Complex.exp_log (hz0 t ht), mul_right_comm, hpw, hpt t]
    field_simp
  -- the derivative of `γ`
  have hγd : ∀ t ∈ Icc 0 T, HasDerivAt γ ((p + t)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) / p) (1 / p) t := by
      have := (((hasDerivAt_id' t).ofReal_comp).div_const p).const_add 1
      simpa using this
    have h2 := (h1.clog_real (hslit t ht)).const_add w
    refine h2.congr_deriv ?_
    rw [hpt t]
    have hpt0 : p + (t : ℂ) ≠ 0 := by
      have := hz0 t ht
      rw [hpt t] at this
      exact fun h => this (by rw [h, zero_div])
    field_simp
  -- `ℜγ` and the phase
  have hnorm : ∀ t ∈ Icc 0 T, Real.exp (γ t).re = ‖p + (t : ℂ)‖ := by
    intro t ht
    have := congrArg norm (hexp t ht)
    rwa [norm_mul, hcθ, mul_one, Complex.norm_exp] at this
  have him : ∀ t ∈ Icc 0 T, (γ t).im = ψ - θ + arg (1 + (t : ℂ) / p) := by
    intro t _
    rw [hγ]
    simp only [add_im, log_im, hw, wOf_im]
  have hphase : ∀ t ∈ Icc 0 T, |θ + (γ t).im| ≤ π := by
    intro t ht
    rw [him t ht]
    have := abs_add_arg_le hψ ht.1 (hslit t ht)
    rwa [show θ + (ψ - θ + arg (1 + (t : ℂ) / p)) = ψ + arg (1 + (t : ℂ) / p) by ring]
  have hstrip : ∀ t ∈ Icc 0 T, |(γ t).im| ≤ 2 * π - δ₁ := by
    intro t ht
    have h1 := hphase t ht
    have h2 : |(γ t).im| ≤ |θ + (γ t).im| + |θ| := by
      have := abs_sub (θ + (γ t).im) θ
      simpa using this
    linarith
  -- the change of `ℜ(aφ)`
  have hΦ : ∀ t ∈ Icc 0 T, (a * phiW (γ t)).re - (a * phiW w).re =
      ‖a‖ * t - (a * Complex.log (1 + (t : ℂ) / p)).re := by
    intro t ht
    have e1 : a * cexp (γ t) = ‖a‖ * (p + t) := by
      rw [← hexp t ht]
      nth_rewrite 1 [ha']
      ring
    have e2 : a * cexp w = ‖a‖ * p := by
      rw [← hpw]
      nth_rewrite 1 [ha']
      ring
    have e3 : a * phiW (γ t) - a * phiW w =
        ((‖a‖ * t : ℝ) : ℂ) - a * Complex.log (1 + (t : ℂ) / p) := by
      simp only [phiW]
      have : γ t - w = Complex.log (1 + (t : ℂ) / p) := by simp [hγ]
      push_cast
      linear_combination e1 - e2 - a * this
    have := congrArg Complex.re e3
    rwa [sub_re, sub_re, ofReal_re] at this
  have hgain : ∀ t ∈ Icc 0 T, ‖a‖ * t / 2 ≤ (a * phiW (γ t)).re - (a * phiW w).re := by
    set g : ℝ → ℝ := fun t => ‖a‖ * t / 2 - (a * Complex.log (1 + (t : ℂ) / p)).re with hg
    have hgd : ∀ t ∈ Icc 0 T, HasDerivAt g (‖a‖ / 2 - (a * (p + t)⁻¹).re) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => a * Complex.log (1 + (t : ℂ) / p)) (a * (p + t)⁻¹) t := by
        have := ((hγd t ht).sub_const w).const_mul a
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp [hγ]
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun t : ℝ => ‖a‖ * t / 2) (‖a‖ / 2) t := by
        have := ((hasDerivAt_id' t).const_mul ‖a‖).div_const 2
        simpa using this
      exact h3.sub h2
    have hmono : MonotoneOn g (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      rw [(hgd t ht').deriv]
      have h1 : (a * (p + t)⁻¹).re ≤ ‖a * (p + (t : ℂ))⁻¹‖ := Complex.re_le_norm _
      have h2 : ‖a * (p + (t : ℂ))⁻¹‖ ≤ ‖a‖ / 2 := by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hA0.le (by norm_num) (hp2 t ht')
      linarith
    intro t ht
    have := hmono (left_mem_Icc.mpr hT) ht ht.1
    simp only [hg, Complex.ofReal_zero, zero_div, add_zero, Complex.log_one, mul_zero, zero_re,
      sub_zero] at this
    rw [hΦ t ht]
    linarith
  -- the comparison
  have key := path_step h (γ := γ) (γ' := fun t => (p + (t : ℂ))⁻¹)
    (β := fun t => Real.exp (-(t / 2))) (m := fun t => -2 * Real.exp (-(t / 2))) (T := T) (J := 2)
    hT hγd (fun t ht => mem_etaOm_of_strip h (hstrip t ht))
    (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2)) t := by
        have := ((hasDerivAt_id' t).div_const 2).neg
        exact this
      have h2 := (h1.exp).const_mul (-2)
      refine h2.congr_deriv ?_
      ring)
    ?_ (by
      have := Real.exp_pos (-(T / 2))
      simp only [zero_div, neg_zero, Real.exp_zero]
      linarith)
  swap
  · intro t ht
    rw [hγ0]
    have hB := h.hB1 (γ t) (hstrip t ht)
    rw [hnorm t ht] at hB
    have hr := hp2 t ht
    set r := ‖p + (t : ℂ)‖ with hr_def
    have hsq : Real.sqrt (1 + r) ≤ r := by
      rw [Real.sqrt_le_iff]; constructor
      · linarith
      · nlinarith
    have hexp' : Real.exp (-((a * phiW (γ t)).re - (a * phiW w).re)) ≤ Real.exp (-(t / 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have := hgain t ht
      have hA := h.hA
      nlinarith [ht.1]
    have hr0 : 0 < r := by linarith
    have h1 : ‖remB a K (γ t)‖ * ‖(p + (t : ℂ))⁻¹‖ ≤ b := by
      rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hr0]
      exact hB.trans (mul_le_mul_of_nonneg_left hsq h.hb)
    exact mul_le_mul h1 hexp' (Real.exp_pos _).le h.hb
  -- the end point
  refine ⟨(γ T).re, θ + (γ T).im, hphase T ⟨hT, le_rfl⟩, ?_, fun D hD0 hD => ?_⟩
  · rw [pOf_re_im, hexp T ⟨hT, le_rfl⟩]
  · have hend : wOf θ (γ T).re (θ + (γ T).im) = γ T := by
      apply Complex.ext <;> simp [wOf]
    unfold Bd at hD ⊢
    rw [← hθdef, hend, ← re_mul_phiW_wOf h.ha, ← hθdef, hend] at hD
    rw [← hθdef, ← re_mul_phiW_wOf h.ha, ← hθdef, ← hw]
    rw [hγ0] at key
    have hge := hgain T ⟨hT, le_rfl⟩
    have he : Real.exp (-(a * phiW (γ T)).re) ≤ Real.exp (-(a * phiW w).re) :=
      Real.exp_le_exp.mpr (by nlinarith [hA0])
    calc ‖etaRW a K w‖ ≤ ‖etaRW a K (γ T)‖ +
          remC a * b * Real.exp (-(a * phiW w).re) * 2 := key
      _ ≤ D * Real.exp (-(a * phiW w).re) +
          remC a * b * Real.exp (-(a * phiW w).re) * 2 :=
          add_le_add (hD.trans (mul_le_mul_of_nonneg_left he hD0)) le_rfl
      _ = _ := by ring

end Azurite.DLMF
