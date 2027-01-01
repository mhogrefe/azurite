/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12W

@[expose] public section

/-!
# DLMF §8.12: the branch of `η(w)` near `0`, on the reals, on the left and on the right

`etaW` (`Section12W.lean`) is identified with explicit square roots:

* `etaW_eq_etaFun_exp_nhds`, `etaW_ofReal`: `η(w) = etaFun (e^w)` near `w = 0` and for real `w`
  (so `etaW` continues the `η(λ)` of `Section12.lean`);
* `etaW_eq_left`: `η(w) = −(2φ(w))^{1/2}` (principal) for `ℜw < 0`;
* `etaW_eq_right`: `η(w) = √2 e^{w/2} (1 − (1 + w)e^{−w})^{1/2}` for `ℜw > 4`, `|ℑw| < 2π`.

From these, the sign of `ℜ(η(w)(a/2)^{1/2})` — which decides between `erfc ζ` and
`2 − erfc(−ζ)` — in terms of `ph a + ℑw` (`re_etaW_mul_halfSqrt_right_nonneg`,
`…_right_nonpos`) or of `ph φ(w) + ph a` (`re_etaW_mul_halfSqrt_left`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### Near `0` and on the real axis -/

theorem exp_mem_etaDom_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), cexp w ∈ etaDom ∧ |w.im| < π := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), cexp w ∈ etaDom :=
    (Complex.continuous_exp.tendsto 0).eventually
      (by rw [Complex.exp_zero]; exact etaDom_mem_nhds one_mem_etaDom)
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), |w.im| < π := by
    have : Tendsto (fun w : ℂ => |w.im|) (𝓝 0) (𝓝 |(0 : ℂ).im|) :=
      (continuous_abs.comp Complex.continuous_im).tendsto 0
    rw [zero_im, abs_zero] at this
    exact this.eventually (gt_mem_nhds Real.pi_pos)
  exact h1.and h2

theorem etaFun_exp_sq {w : ℂ} (hw : |w.im| < π) : etaFun (cexp w) ^ 2 = 2 * phiW w := by
  rw [etaFun_sq, etaP, phiW, Complex.log_exp (by linarith [(abs_lt.mp hw).1]) (abs_lt.mp hw).2.le]

/-- Near `w = 0`, `etaW w = η(e^w)`. -/
theorem etaW_eq_etaFun_exp_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), etaW w = etaFun (cexp w) := by
  set H : ℂ → ℂ := fun w => etaFun (cexp w) with hH
  have hFan : AnalyticAt ℂ etaFun 1 :=
    differentiableOn_etaFun.analyticAt (etaDom_mem_nhds one_mem_etaDom)
  have hHan : AnalyticAt ℂ H 0 := by
    have h1 : AnalyticAt ℂ etaFun (cexp 0) := by rw [Complex.exp_zero]; exact hFan
    exact h1.comp (analyticAt_cexp)
  have hEan : AnalyticAt ℂ etaW 0 :=
    differentiableOn_etaW.analyticAt (isOpen_etaOm.mem_nhds zero_mem_etaOm)
  have hHd : HasDerivAt H 1 0 := by
    have h1 : HasDerivAt etaFun 1 (cexp 0) := by
      have := (differentiableOn_etaFun.differentiableAt
        (etaDom_mem_nhds one_mem_etaDom)).hasDerivAt
      rw [deriv_etaFun_one] at this
      rwa [Complex.exp_zero]
    have := h1.comp (0 : ℂ) (Complex.hasDerivAt_exp 0)
    rw [Complex.exp_zero, one_mul] at this
    exact this
  have hsq : ∀ᶠ w in 𝓝 (0 : ℂ), (H w - etaW w) * (H w + etaW w) = 0 := by
    filter_upwards [exp_mem_etaDom_nhds, isOpen_etaOm.mem_nhds zero_mem_etaOm] with w hw hΩ
    have h1 := etaFun_exp_sq hw.2
    have h2 := etaW_sq hΩ
    simp only [hH]
    linear_combination h1 - h2
  rcases (hHan.sub hEan).eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [h] with w hw
    exact (sub_eq_zero.mp hw).symm
  · exfalso
    have hG0 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w + etaW w = 0 := by
      filter_upwards [h, hsq.filter_mono nhdsWithin_le_nhds] with w hw1 hw2
      exact (mul_eq_zero.mp hw2).resolve_left hw1
    rcases (hHan.add hEan).eventually_eq_zero_or_eventually_ne_zero with h' | h'
    · have hd : HasDerivAt (fun w => H w + etaW w) (1 + 1) 0 := hHd.add hasDerivAt_etaW_zero
      have hd0 : HasDerivAt (fun w => H w + etaW w) 0 0 :=
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h'
      have := hd.unique hd0
      norm_num at this
    · exact (hG0.and h').exists.elim fun w hw => hw.2 hw.1

theorem ofReal_mem_etaOm (t : ℝ) : (t : ℂ) ∈ etaOm := Or.inl (by simp; positivity)

theorem etaFun_exp_ofReal_sq (t : ℝ) : etaFun (cexp t) ^ 2 = 2 * phiW t :=
  etaFun_exp_sq (by simp; positivity)

/-- For real `w`, `etaW w = η(e^w)`. -/
theorem etaW_ofReal (t : ℝ) : etaW t = etaFun (cexp t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp etaW_eq_etaFun_exp_nhds
  have hcf : Continuous fun s : ℝ => etaW (s : ℂ) :=
    continuous_iff_continuousAt.mpr fun s =>
      (differentiableAt_etaW (ofReal_mem_etaOm s)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
  have hcg : Continuous fun s : ℝ => etaFun (cexp (s : ℂ)) :=
    continuous_iff_continuousAt.mpr fun s => by
      have hmem : cexp (s : ℂ) ∈ etaDom := by
        rw [← Complex.ofReal_exp]; exact ofReal_mem_etaDom (Real.exp_pos s)
      exact ((differentiableOn_etaFun.differentiableAt (etaDom_mem_nhds hmem)).continuousAt.comp
        Complex.continuous_exp.continuousAt).comp Complex.continuous_ofReal.continuousAt
  have hne : ∀ s : ℝ, s ≠ 0 → etaFun (cexp (s : ℂ)) ≠ 0 := by
    intro s hs
    have hmem : cexp (s : ℂ) ∈ etaDom := by
      rw [← Complex.ofReal_exp]; exact ofReal_mem_etaDom (Real.exp_pos s)
    refine etaFun_ne_zero hmem fun h1 => hs ?_
    rw [← Complex.ofReal_exp] at h1
    have : Real.exp s = 1 := by exact_mod_cast h1
    exact Real.exp_eq_one_iff s |>.mp this
  have hsq : ∀ s : ℝ, etaW (s : ℂ) ^ 2 = etaFun (cexp (s : ℂ)) ^ 2 := fun s => by
    rw [etaW_sq (ofReal_mem_etaOm s), etaFun_exp_ofReal_sq]
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hy : etaW ((-(ε / 2) : ℝ) : ℂ) = etaFun (cexp ((-(ε / 2) : ℝ) : ℂ)) :=
      hball (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]; linarith)
    exact (isPreconnected_Iio (a := (0 : ℝ))).eq_of_sq_eq hcf.continuousOn hcg.continuousOn
      (fun s _ => hsq s) (fun {s} hs => hne s (ne_of_lt hs)) (y := -(ε / 2))
      (by simp; positivity) hy ht
  · subst ht; simp [etaW_zero, etaFun_one]
  · have hy : etaW ((ε / 2 : ℝ) : ℂ) = etaFun (cexp ((ε / 2 : ℝ) : ℂ)) :=
      hball (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith)
    exact (isPreconnected_Ioi (a := (0 : ℝ))).eq_of_sq_eq hcf.continuousOn hcg.continuousOn
      (fun s _ => hsq s) (fun {s} hs => hne s (ne_of_gt hs)) (y := ε / 2)
      (by simp; positivity) hy ht

theorem etaW_ofReal_eq (t : ℝ) : etaW t = (etaR (Real.exp t) : ℂ) := by
  rw [etaW_ofReal, ← Complex.ofReal_exp, etaFun_ofReal_eq (Real.exp_pos t)]

/-! ### The left half-plane -/

theorem two_phiW_mem_slitPlane {w : ℂ} (hw : w.re < 0) : 2 * phiW w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hv : w.im = 0
  · left
    have : (2 * phiW w).re = 2 * (Real.exp w.re - 1 - w.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, phiW_re, hv, Real.cos_zero,
        mul_one]
    rw [this]
    linarith [Real.add_one_lt_exp hw.ne]
  · right
    have him : (2 * phiW w).im = 2 * (Real.exp w.re * Real.sin w.im - w.im) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, im_ofReal_mul, phiW_im]
    rw [him]
    intro h0
    have h1 : Real.exp w.re * Real.sin w.im = w.im := by linarith
    have hE : Real.exp w.re < 1 := by simpa using Real.exp_lt_exp.mpr hw
    have hE0 := Real.exp_pos w.re
    have hs : |Real.sin w.im| ≤ |w.im| := Real.abs_sin_le_abs
    have h2 : |w.im| = Real.exp w.re * |Real.sin w.im| := by
      rw [← h1, abs_mul, abs_of_pos hE0, h1]
    have hpos : 0 < |w.im| := abs_pos.mpr hv
    nlinarith

/-- **`η` on the left half-plane**: `η(w) = −(2φ(w))^{1/2}` (principal) for `ℜw < 0`. -/
theorem etaW_eq_left {w : ℂ} (hw : w.re < 0) :
    etaW w = -cexp (Complex.log (2 * phiW w) / 2) := by
  set S : Set ℂ := {w | w.re < 0} with hS
  have hSc : IsPreconnected S := (convex_halfSpace_re_lt 0).isPreconnected
  have hcf : ContinuousOn etaW S := differentiableOn_etaW.continuousOn.mono fun z hz => Or.inr hz
  have hcg : ContinuousOn (fun z => cexp (Complex.log (2 * phiW z) / 2)) S := by
    intro z hz
    have h1 : ContinuousAt (fun z => Complex.log (2 * phiW z)) z :=
      ((differentiable_phiW.continuous.const_mul 2).continuousAt).clog
        (two_phiW_mem_slitPlane hz)
    exact ((h1.div_const 2).cexp).continuousWithinAt
  have hsq : EqOn (etaW ^ 2) ((fun z => cexp (Complex.log (2 * phiW z) / 2)) ^ 2) S := by
    intro z hz
    simp only [Pi.pow_apply]
    rw [etaW_sq (Or.inr hz), ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log (2 * phiW z) / 2) = Complex.log (2 * phiW z) by
        push_cast; ring, Complex.exp_log (slitPlane_ne_zero (two_phiW_mem_slitPlane hz))]
  rcases hSc.eq_or_eq_neg_of_sq_eq hcf hcg hsq (fun {z} _ => Complex.exp_ne_zero _) with h | h
  · exfalso
    have h1 : etaW ((-1 : ℝ) : ℂ) = cexp (Complex.log (2 * phiW ((-1 : ℝ) : ℂ)) / 2) :=
      h (show ((-1 : ℝ) : ℂ) ∈ S by simp [hS])
    have hre := congrArg Complex.re h1
    rw [etaW_ofReal_eq, ofReal_re] at hre
    have hneg : etaR (Real.exp (-1)) ≤ 0 :=
      etaR_nonpos (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by norm_num))
    have hval : 2 * phiW ((-1 : ℝ) : ℂ) = ((2 * Real.exp (-1) : ℝ) : ℂ) := by
      simp only [phiW]; push_cast; ring
    have hpos : (0 : ℝ) < 2 * Real.exp (-1) := by positivity
    rw [hval, ← Complex.ofReal_log hpos.le, Complex.exp_re] at hre
    have him : ((Real.log (2 * Real.exp (-1)) : ℂ) / 2).im = 0 := by
      rw [show ((Real.log (2 * Real.exp (-1)) : ℂ) / 2) =
        ((Real.log (2 * Real.exp (-1)) / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_im]
    rw [him, Real.cos_zero, mul_one] at hre
    linarith [Real.exp_pos ((Real.log (2 * Real.exp (-1)) : ℂ) / 2).re]
  · exact h hw

/-- For `ℜw < 0`, `ℜ(η(w)(a/2)^{1/2}) ≤ 0` when `|ph φ(w) + ph a| ≤ π`. -/
theorem re_etaW_mul_halfSqrt_left {a w : ℂ} (ha : a ≠ 0) (hw : w.re < 0)
    (harg : |arg (phiW w) + arg a| ≤ π) : (etaW w * halfSqrt a).re ≤ 0 := by
  have hφ := two_phiW_mem_slitPlane hw
  rw [etaW_eq_left hw, halfSqrt_eq_exp ha, neg_mul, neg_re,
    show cexp (Complex.log (2 * phiW w) / 2) * (cexp (Complex.log a / 2) / (Real.sqrt 2 : ℂ)) =
      cexp ((Complex.log (2 * phiW w) + Complex.log a) / 2) / (Real.sqrt 2 : ℂ) by
      rw [← mul_div_assoc, ← Complex.exp_add]; congr 2; ring,
    div_ofReal_re, Complex.exp_re]
  have him : ((Complex.log (2 * phiW w) + Complex.log a) / 2).im =
      (arg (phiW w) + arg a) / 2 := by
    rw [show (Complex.log (2 * phiW w) + Complex.log a) / 2 =
      (Complex.log (2 * phiW w) + Complex.log a) / ((2 : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_im, add_im, log_im, log_im,
      show (2 : ℂ) * phiW w = ((2 : ℝ) : ℂ) * phiW w by push_cast; rfl,
      Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 2) _]
  rw [him]
  have hc : 0 ≤ Real.cos ((arg (phiW w) + arg a) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp harg).1], by linarith [(abs_le.mp harg).2]⟩
  have := Real.exp_pos ((Complex.log (2 * phiW w) + Complex.log a) / 2).re
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have : 0 ≤ Real.exp ((Complex.log (2 * phiW w) + Complex.log a) / 2).re *
      Real.cos ((arg (phiW w) + arg a) / 2) / Real.sqrt 2 := by positivity
  linarith

/-! ### The right part of the strip -/

/-- `ε(w) = (1 + w)e^{−w}`. -/
noncomputable def epsW (w : ℂ) : ℂ := (1 + w) * cexp (-w)

theorem norm_epsW_le {w : ℂ} (hu : 4 < w.re) (hv : |w.im| < 2 * π) : ‖epsW w‖ ≤ 1 / 2 := by
  rw [epsW, norm_mul, Complex.norm_exp, neg_re, Real.exp_neg]
  have h1 : ‖1 + w‖ ≤ 1 + w.re + 2 * π := by
    calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 + (|w.re| + |w.im|) := by rw [norm_one]; gcongr; exact Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 1 + w.re + 2 * π := by rw [abs_of_pos (by linarith)]; linarith
  have he4 : (53 : ℝ) ≤ Real.exp 4 := by
    have h := Real.exp_one_gt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    have : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr; linarith
    norm_num at this ⊢
    linarith
  have hexp : 53 * (w.re - 3) ≤ Real.exp w.re := by
    have h1 : Real.exp w.re = Real.exp 4 * Real.exp (w.re - 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (w.re - 4)
    rw [h1]
    nlinarith
  have hE := Real.exp_pos w.re
  rw [← div_eq_mul_inv, div_le_iff₀ hE]
  have hpi := Real.pi_lt_d2
  nlinarith

theorem one_sub_epsW_re {w : ℂ} (hu : 4 < w.re) (hv : |w.im| < 2 * π) :
    1 / 2 ≤ (1 - epsW w).re := by
  have h := norm_epsW_le hu hv
  have h2 : |(epsW w).re| ≤ ‖epsW w‖ := Complex.abs_re_le_norm _
  rw [sub_re, one_re]
  linarith [(abs_le.mp (h2.trans h)).2]

/-- `q(w) = (1 − (1 + w)e^{−w})^{1/2}` (principal), with `ℜq > |ℑq|` on the right part of the
strip. -/
noncomputable def rightQ (w : ℂ) : ℂ := halfSqrt (2 * (1 - epsW w))

theorem rightQ_sq (w : ℂ) : rightQ w ^ 2 = 1 - epsW w := by
  rw [rightQ, halfSqrt_sq]; ring

theorem abs_im_rightQ_lt {w : ℂ} (hu : 4 < w.re) (hv : |w.im| < 2 * π) :
    |(rightQ w).im| < (rightQ w).re := by
  have h0 : 0 ≤ (rightQ w).re := halfSqrt_re_nonneg _
  have hsq := congrArg Complex.re (rightQ_sq w)
  have h1 := one_sub_epsW_re hu hv
  rw [sq, mul_re] at hsq
  rw [← hsq] at h1
  exact abs_lt_of_sq_lt_sq (by nlinarith) h0

/-- **`η` on the right**: `η(w) = √2 e^{w/2} (1 − (1 + w)e^{−w})^{1/2}` for `ℜw > 4`,
`|ℑw| < 2π`. -/
theorem etaW_eq_right {w : ℂ} (hu : 4 < w.re) (hv : |w.im| < 2 * π) :
    etaW w = (Real.sqrt 2 : ℂ) * cexp (w / 2) * rightQ w := by
  set S : Set ℂ := {w | 4 < w.re ∧ |w.im| < 2 * π} with hS
  have hSconv : Convex ℝ S := by
    have h1 : Convex ℝ {w : ℂ | 4 < w.re} := convex_halfSpace_re_gt 4
    have h2 : Convex ℝ {w : ℂ | |w.im| < 2 * π} := by
      have : {w : ℂ | |w.im| < 2 * π} = {w : ℂ | -(2 * π) < w.im} ∩ {w : ℂ | w.im < 2 * π} := by
        ext z; simp [abs_lt]
      rw [this]
      exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
    exact h1.inter h2
  have hcf : ContinuousOn etaW S :=
    differentiableOn_etaW.continuousOn.mono fun z hz => Or.inl hz.2
  have hcg : ContinuousOn (fun z => (Real.sqrt 2 : ℂ) * cexp (z / 2) * rightQ z) S := by
    intro z hz
    have hmem : 2 * (1 - epsW z) / 2 ∈ slitPlane := by
      rw [mul_div_cancel_left₀ _ (two_ne_zero)]
      left; linarith [one_sub_epsW_re hz.1 hz.2]
    have hε : Continuous epsW := by unfold epsW; fun_prop
    have hc : Continuous fun z => 2 * (1 - epsW z) / 2 := by fun_prop
    have h1 : ContinuousAt rightQ z := by
      show ContinuousAt (fun z => (2 * (1 - epsW z) / 2) ^ (1 / 2 : ℂ)) z
      exact hc.continuousAt.cpow continuousAt_const hmem
    have h2 : ContinuousAt (fun z : ℂ => (Real.sqrt 2 : ℂ) * cexp (z / 2)) z := by fun_prop
    exact (h2.mul h1).continuousWithinAt
  have hsq : EqOn (etaW ^ 2) ((fun z => (Real.sqrt 2 : ℂ) * cexp (z / 2) * rightQ z) ^ 2) S := by
    intro z hz
    simp only [Pi.pow_apply]
    rw [etaW_sq (Or.inl hz.2), mul_pow, mul_pow, rightQ_sq, ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (z / 2) = z by push_cast; ring, epsW, phiW]
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have he : cexp z * cexp (-z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h2]
    linear_combination (2 * (1 + z)) * he
  have hq0 : ∀ {z : ℂ}, z ∈ S → rightQ z ≠ 0 := fun {z} hz h0 => by
    have := abs_im_rightQ_lt hz.1 hz.2
    rw [h0] at this
    simp at this
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hg0 : ∀ {z : ℂ}, z ∈ S → (Real.sqrt 2 : ℂ) * cexp (z / 2) * rightQ z ≠ 0 := fun {z} hz =>
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hs2.ne') (Complex.exp_ne_zero _)) (hq0 hz)
  rcases hSconv.isPreconnected.eq_or_eq_neg_of_sq_eq hcf hcg hsq hg0 with h | h
  · exact h ⟨hu, hv⟩
  · exfalso
    have h5 : ((5 : ℝ) : ℂ) ∈ S := ⟨by simp; norm_num, by simp; positivity⟩
    have h1 := h h5
    have hre := congrArg Complex.re h1
    rw [etaW_ofReal_eq, ofReal_re] at hre
    have hpos : 0 ≤ etaR (Real.exp 5) :=
      etaR_nonneg (Real.exp_pos _) (Real.one_le_exp (by norm_num))
    simp only [Pi.neg_apply, neg_re] at hre
    have hc : (Real.sqrt 2 : ℂ) * cexp (((5 : ℝ) : ℂ) / 2) =
        ((Real.sqrt 2 * Real.exp (5 / 2) : ℝ) : ℂ) := by
      push_cast; congr 2
    rw [hc, re_ofReal_mul] at hre
    have hq := abs_im_rightQ_lt h5.1 h5.2
    have hq' : 0 < (rightQ ((5 : ℝ) : ℂ)).re := lt_of_le_of_lt (abs_nonneg _) hq
    have : 0 < Real.sqrt 2 * Real.exp (5 / 2) * (rightQ ((5 : ℝ) : ℂ)).re := by positivity
    linarith

/-- `η(w)(a/2)^{1/2} = e^{(w + ln a)/2} q(w)` on the right part of the strip. -/
theorem etaW_mul_halfSqrt_right {a w : ℂ} (ha : a ≠ 0) (hu : 4 < w.re) (hv : |w.im| < 2 * π) :
    etaW w * halfSqrt a = cexp ((w + Complex.log a) / 2) * rightQ w := by
  rw [etaW_eq_right hu hv, halfSqrt_eq_exp ha,
    show (w + Complex.log a) / 2 = w / 2 + Complex.log a / 2 by ring, Complex.exp_add]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
  field_simp

theorem re_exp_mul_rightQ {a w : ℂ} :
    (cexp ((w + Complex.log a) / 2) * rightQ w).re =
      Real.exp ((w.re + Real.log ‖a‖) / 2) *
        (Real.cos ((w.im + arg a) / 2) * (rightQ w).re -
          Real.sin ((w.im + arg a) / 2) * (rightQ w).im) := by
  have hre : ((w + Complex.log a) / 2).re = (w.re + Real.log ‖a‖) / 2 := by
    rw [show (w + Complex.log a) / 2 = (w + Complex.log a) / ((2 : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_re, add_re, log_re]
  have him : ((w + Complex.log a) / 2).im = (w.im + arg a) / 2 := by
    rw [show (w + Complex.log a) / 2 = (w + Complex.log a) / ((2 : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_im, add_im, log_im]
  rw [mul_re, Complex.exp_re, Complex.exp_im, hre, him]
  ring

/-- On the right, `ℜ(η(w)(a/2)^{1/2}) ≥ 0` when `cos α ≥ |sin α|`, `α = (ℑw + ph a)/2`. -/
theorem re_etaW_mul_halfSqrt_right_nonneg {a w : ℂ} (ha : a ≠ 0) (hu : 4 < w.re)
    (hv : |w.im| < 2 * π)
    (hα : |Real.sin ((w.im + arg a) / 2)| ≤ Real.cos ((w.im + arg a) / 2)) :
    0 ≤ (etaW w * halfSqrt a).re := by
  rw [etaW_mul_halfSqrt_right ha hu hv, re_exp_mul_rightQ]
  have hq := abs_im_rightQ_lt hu hv
  refine mul_nonneg (Real.exp_pos _).le ?_
  have h1 : Real.sin ((w.im + arg a) / 2) * (rightQ w).im ≤
      |Real.sin ((w.im + arg a) / 2)| * |(rightQ w).im| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |Real.sin ((w.im + arg a) / 2)| * |(rightQ w).im| ≤
      Real.cos ((w.im + arg a) / 2) * (rightQ w).re :=
    mul_le_mul hα hq.le (abs_nonneg _) ((abs_nonneg _).trans hα)
  linarith

/-- On the right, `ℜ(η(w)(a/2)^{1/2}) ≤ 0` when `cos α ≤ −|sin α|`, `α = (ℑw + ph a)/2`. -/
theorem re_etaW_mul_halfSqrt_right_nonpos {a w : ℂ} (ha : a ≠ 0) (hu : 4 < w.re)
    (hv : |w.im| < 2 * π)
    (hα : Real.cos ((w.im + arg a) / 2) ≤ -|Real.sin ((w.im + arg a) / 2)|) :
    (etaW w * halfSqrt a).re ≤ 0 := by
  rw [etaW_mul_halfSqrt_right ha hu hv, re_exp_mul_rightQ]
  have hq := abs_im_rightQ_lt hu hv
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  have h1 : -(Real.sin ((w.im + arg a) / 2) * (rightQ w).im) ≤
      |Real.sin ((w.im + arg a) / 2)| * |(rightQ w).im| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : |Real.sin ((w.im + arg a) / 2)| * |(rightQ w).im| ≤
      -Real.cos ((w.im + arg a) / 2) * (rightQ w).re :=
    mul_le_mul (by linarith) hq.le (abs_nonneg _) (by linarith [abs_nonneg (Real.sin ((w.im + arg a) / 2))])
  linarith

end Azurite.DLMF
