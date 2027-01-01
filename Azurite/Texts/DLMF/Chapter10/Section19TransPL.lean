/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Phragmén–Lindelöf on a half-strip

If `f` is holomorphic on the half-strip `{ℜz > ℓ, a < ℑz < b}` (`b − a < π/2`), continuous on its
closure, `|f| ≤ A exp(B e^{ℜz})` inside and `|f| ≤ C` on the three boundary pieces, then
`|f| ≤ C` on the closed half-strip (`halfStrip_phragmenLindelof`). Proof: the maximum principle on
the rectangles `(ℓ, M) × (a, b)` for `f · exp(−ε e^{2(z − im)})`, `m = (a + b)/2`, whose real
part of the exponent is `≥ ε cos(b − a) e^{2ℜz}`; then `ε → 0`.

Used for the transition-region expansion in the band around `ph ν = ½π`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-- `ℜ e^{2(z − im)} ≥ cos(b − a) e^{2ℜz}` on `a ≤ ℑz ≤ b`, `m = (a + b)/2`, `b − a ≤ π`. -/
theorem re_damp_ge {a b : ℝ} (_hab : a ≤ b) (hπ : b - a ≤ π) {z : ℂ} (h1 : a ≤ z.im)
    (h2 : z.im ≤ b) :
    Real.cos (b - a) * Real.exp (2 * z.re) ≤ (cexp (2 * (z - ((a + b) / 2 : ℝ) * I))).re := by
  rw [Complex.exp_re]
  have hre : (2 * (z - ((a + b) / 2 : ℝ) * I)).re = 2 * z.re := by simp
  have him : (2 * (z - ((a + b) / 2 : ℝ) * I)).im = 2 * z.im - (a + b) := by simp; ring
  rw [hre, him, mul_comm]
  gcongr
  rw [← Real.cos_abs (2 * z.im - (a + b))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **Phragmén–Lindelöf on a half-strip.** -/
theorem halfStrip_phragmenLindelof {f : ℂ → ℂ} {ℓ a b A B C : ℝ} (hab : a < b)
    (hw : b - a < π / 2) (hd : DiffContOnCl ℂ f (Ioi ℓ ×ℂ Ioo a b))
    (hg : ∀ z : ℂ, ℓ < z.re → a < z.im → z.im < b → ‖f z‖ ≤ A * Real.exp (B * Real.exp z.re))
    (hbd : ∀ z : ℂ, ℓ ≤ z.re → a ≤ z.im → z.im ≤ b → (z.re = ℓ ∨ z.im = a ∨ z.im = b) →
      ‖f z‖ ≤ C) {z : ℂ} (hz1 : ℓ ≤ z.re) (hz2 : a ≤ z.im) (hz3 : z.im ≤ b) :
    ‖f z‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbd (ℓ + a * I) (by simp) (by simp) (by simp; linarith)
    (Or.inl (by simp)))
  set κ := Real.cos (b - a)
  have hκ : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set m : ℝ := (a + b) / 2
  set E : ℂ → ℂ := fun w => cexp (2 * (w - m * I))
  have hE : ∀ w : ℂ, a ≤ w.im → w.im ≤ b → κ * Real.exp (2 * w.re) ≤ (E w).re := fun w h1 h2 =>
    re_damp_ge hab.le (by linarith [Real.pi_pos]) h1 h2
  -- the bound with the damping, for each `ε, η > 0`
  have key : ∀ ε η : ℝ, 0 < ε → 0 < η → ‖f z‖ ≤ (C + η) * Real.exp (ε * (E z).re) := by
    intro ε η hε hη
    set g : ℂ → ℂ := fun w => f w * cexp (-(ε * E w))
    have hgn : ∀ w, ‖g w‖ = ‖f w‖ * Real.exp (-(ε * (E w).re)) := fun w => by
      simp only [g, norm_mul, Complex.norm_exp, neg_re, re_ofReal_mul]
    -- the right edge
    have hY : Tendsto (fun Y : ℝ => Y * (B - ε * κ * Y)) atTop atBot := by
      refine tendsto_id.atTop_mul_atBot₀ ?_
      have h : Tendsto (fun Y : ℝ => ε * κ * Y) atTop atTop :=
        tendsto_id.const_mul_atTop (by positivity)
      exact (tendsto_atBot_add_const_left atTop B (tendsto_neg_atTop_atBot.comp h)).congr
        fun Y => by simp only [Function.comp_apply]; ring
    have hlim : Tendsto (fun X : ℝ => max A 1 * Real.exp (B * Real.exp X - ε * κ *
        Real.exp (2 * X))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp (hY.comp Real.tendsto_exp_atTop)).const_mul (max A 1)
      rw [mul_zero] at h
      refine h.congr fun X => ?_
      simp only [Function.comp_apply]
      congr 2
      rw [show 2 * X = X + X by ring, Real.exp_add]; ring
    obtain ⟨M, hM1, hM2⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < C + η))).and
      (eventually_ge_atTop (max ℓ z.re + 1))).exists
    have hℓM : ℓ < M := by linarith [le_max_left ℓ z.re]
    set U := Ioo ℓ M ×ℂ Ioo a b
    have hU : Bornology.IsBounded U := Metric.isBounded_Ioo ℓ M |>.reProdIm (Metric.isBounded_Ioo a b)
    have hUsub : U ⊆ Ioi ℓ ×ℂ Ioo a b := fun w hw => ⟨hw.1.1, hw.2⟩
    have hdd : Differentiable ℂ fun w : ℂ => cexp (-(ε * E w)) := by fun_prop
    have hgd : DiffContOnCl ℂ g U :=
      ⟨(hd.mono hUsub).differentiableOn.mul hdd.differentiableOn,
        (hd.mono hUsub).continuousOn.mul hdd.continuous.continuousOn⟩
    have hcl : closure U = Icc ℓ M ×ℂ Icc a b := by
      rw [closure_reProdIm, closure_Ioo hℓM.ne, closure_Ioo hab.ne]
    have hfr : ∀ w ∈ frontier U, ‖g w‖ ≤ C + η := fun w hw => by
      have hU' : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
      rw [frontier, hU'.interior_eq, hcl] at hw
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩ := hw
      have hEw := hE w h3 h4
      have hεE := mul_le_mul_of_nonneg_left hEw hε.le
      have hdamp : Real.exp (-(ε * (E w).re)) ≤ Real.exp (-(ε * κ * Real.exp (2 * w.re))) :=
        Real.exp_le_exp.2 (by linarith)
      have hd1 : Real.exp (-(ε * (E w).re)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε.le (le_trans (by positivity) hEw)))
      rw [hgn]
      by_cases hb : w.re = ℓ ∨ w.im = a ∨ w.im = b
      · calc ‖f w‖ * Real.exp (-(ε * (E w).re)) ≤ C * 1 :=
            mul_le_mul (hbd w h1 h3 h4 hb) hd1 (Real.exp_pos _).le hC
          _ ≤ C + η := by linarith
      · push Not at hb
        obtain ⟨hb1, hb2, hb3⟩ := hb
        have hwM : w.re = M := by
          by_contra hne
          exact hn ⟨⟨lt_of_le_of_ne h1 (Ne.symm hb1), lt_of_le_of_ne h2 hne⟩,
            lt_of_le_of_ne h3 (Ne.symm hb2), lt_of_le_of_ne h4 hb3⟩
        have hgr := hg w (by linarith) (lt_of_le_of_ne h3 (Ne.symm hb2)) (lt_of_le_of_ne h4 hb3)
        rw [hwM] at hgr hdamp
        calc ‖f w‖ * Real.exp (-(ε * (E w).re))
            ≤ (max A 1 * Real.exp (B * Real.exp M)) * Real.exp (-(ε * κ * Real.exp (2 * M))) :=
              mul_le_mul (hgr.trans (by gcongr; exact le_max_left _ _)) hdamp
                (Real.exp_pos _).le (by positivity)
          _ = max A 1 * Real.exp (B * Real.exp M - ε * κ * Real.exp (2 * M)) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ C + η := hM1.le
    have hzU : z ∈ closure U := by
      rw [hcl]; exact ⟨⟨hz1, by linarith [le_max_right ℓ z.re]⟩, hz2, hz3⟩
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le hU hgd hfr hzU
    rw [hgn] at h
    have hpos := Real.exp_pos (-(ε * (E z).re))
    calc ‖f z‖ = ‖f z‖ * Real.exp (-(ε * (E z).re)) * Real.exp (ε * (E z).re) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (C + η) * Real.exp (ε * (E z).re) := by gcongr
  -- `ε → 0`, `η → 0`
  refine le_of_forall_pos_le_add fun η hη => ?_
  have ht : Tendsto (fun ε : ℝ => (C + η) * Real.exp (ε * (E z).re)) (𝓝[>] 0) (𝓝 (C + η)) := by
    have : Continuous fun ε : ℝ => (C + η) * Real.exp (ε * (E z).re) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => key ε η hε hη)

end Azurite.DLMF
