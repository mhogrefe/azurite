/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransH2
public import Azurite.Texts.DLMF.Chapter10.Section19TransSector
public import Azurite.Texts.DLMF.Chapter11.Section11TransSector
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# DLMF 11.11.16–11.11.19: `𝐀_{−ν}(ν + aν^{1/3})`, `𝐉_ν(ν)`, `𝐄_ν(ν)` for large `ν`

* `hasDerivAt_angerAL`, `angerAL_ode`: derivative and differential equation of `𝐀_ν(e^w)` on the log surface.
* `dlmf_11_11_17`: uniformly for bounded complex `a` and `|ph ν| ≤ 2π − δ` (`ν = e^L`, `ν + aν^{1/3} = e^{w}`, `w = transW L a` as in §10.19(iii)). As a function of `a`,
  `𝐀_{−ν}(ν + aν^{1/3})` satisfies `y″ = −2ay + 2ν^{−1/3}/π` up to `O(ν^{−2/3})(|y| + |y′| + |ν|^{−1/3})`, and `2^{1/3}ν^{−1/3}Hi(−2^{1/3}a)` satisfies it exactly (9.12.1).
  Values and derivatives at `a = 0` agree up to `O(ν^{−1})` (`angT_expansion`); Gronwall's inequality. `dlmf_11_11_17_principal`: `|ph ν| ≤ π − δ`.
* `dlmf_11_11_16`, `dlmf_11_11_18`, `dlmf_11_11_19`, with errors `O(ν^{−1})`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Derivative and differential equation on the log surface -/

theorem differentiable_angerAL_w (ν : ℂ) : Differentiable ℂ (angerAL ν) := differentiable_angerAL (differentiable_const ν) differentiable_id

theorem eq_of_eventuallyEq_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : f =ᶠ[𝓝 0] g) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) h

/-- `d𝐀_ν(e^w)/dw = ½e^w(𝐀_{ν+1}(e^w) − 𝐀_{ν−1}(e^w))`. -/
theorem hasDerivAt_angerAL (ν w : ℂ) : HasDerivAt (angerAL ν) (1 / 2 * cexp w * (angerAL (ν + 1) w - angerAL (ν - 1) w)) w := by
  have hd := differentiable_angerAL_w ν
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hpath : ∀ (n w : ℂ), |w.im| < π / 2 → angerAL n w = 1 / π * ∫ x in Ioi (0 : ℝ), angerInt n (cexp w) x := fun n w hw => by
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    obtain ⟨G, hG⟩ := exists_angerPrim n (cexp w)
    have h := angerAL_eq_path hG (p := 0) le_rfl (by simpa using hw)
    rw [sub_self, zero_add] at h
    simp only [zero_add] at h
    rw [← h]; field_simp
  have hint : ∀ (n w : ℂ), |w.im| < π / 2 → IntegrableOn (fun x : ℝ => angerInt n (cexp w) x) (Ioi 0) := fun n w hw => by
    have := integrableOn_angerInt n w (p := 0) le_rfl (by simpa using hw)
    simpa only [zero_add] using this
  have key : deriv (angerAL ν) = fun w => 1 / 2 * cexp w * (angerAL (ν + 1) w - angerAL (ν - 1) w) := by
    refine eq_of_eventuallyEq_entire hd.deriv ((Complex.differentiable_exp.const_mul _).mul ((differentiable_angerAL_w _).sub (differentiable_angerAL_w _))) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with w₀ hw₀
    rw [mem_ball_zero_iff] at hw₀
    have hsmall : ∀ w ∈ Metric.closedBall w₀ (2 * (1 / 8)), ‖w‖ ≤ 1 / 2 := fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have := norm_le_norm_add_norm_sub' w w₀
      linarith
    have him : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → |w.im| < π / 2 := fun w hw => (abs_im_le_norm w).trans_lt (by linarith)
    have hw0' : ‖w₀‖ ≤ 1 / 2 := by linarith
    have h1 : HasDerivAt (fun w => ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w) x) (∫ x in Ioi (0 : ℝ), angerInt ν (cexp w₀) x * (-(cexp w₀ * sinh x))) w₀ := by
      refine hasDerivAt_integral_of_holo (F := fun w (x : ℝ) => angerInt ν (cexp w) x) (F' := fun w (x : ℝ) => angerInt ν (cexp w) x * (-(cexp w * sinh x))) (r := 1 / 8) (by norm_num)
        (g := fun x => Real.exp (Real.exp 1) * Real.exp (‖ν‖ * x - Real.exp (-1) * (1 / 2) * Real.sinh x))
        ((integrableOn_exp_mul_sub_sinh ‖ν‖ (by positivity)).const_mul _) (fun w _ => (continuous_angerInt_comp _ _ continuous_ofReal).aestronglyMeasurable)
        ((continuous_angerInt_comp _ _ continuous_ofReal).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun x w _ => ?_)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx w hw => ?_))
      · have h2 := (((Complex.hasDerivAt_exp w).mul_const (sinh (x : ℂ))).const_sub (-(ν * x))).cexp
        exact h2
      · have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
        have hwn := hsmall w hw
        have hre := (abs_le.1 ((abs_re_le_norm w).trans hwn))
        have hcos : 1 / 2 ≤ Real.cos (w.im + 0) := by
          rw [add_zero, ← Real.cos_pi_div_three]
          refine cos_ge_of_abs (by rw [abs_of_pos (by positivity)]; linarith) ?_
          rw [abs_of_pos (by positivity : (0 : ℝ) < π / 3)]
          exact ((abs_im_le_norm w).trans hwn).trans (by linarith)
        have h2 := norm_angerInt_le ν w hx0 hcos
        rw [ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero, zero_add] at h2
        refine h2.trans (mul_le_mul (Real.exp_le_exp.2 (Real.exp_le_exp.2 (by linarith))) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le)
        have h3 : Real.exp (-1) ≤ Real.exp w.re := Real.exp_le_exp.2 (by linarith)
        have h4 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx0
        have h5 : Real.exp (-1) * (1 / 2) * Real.sinh x ≤ Real.exp w.re * (1 / 2) * Real.sinh x := by gcongr
        linarith
    have h2 : HasDerivAt (angerAL ν) (1 / π * ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w₀) x * (-(cexp w₀ * sinh x))) w₀ := by
      refine (h1.const_mul (1 / π : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds w₀ (show (0 : ℝ) < 2 * (1 / 8) by norm_num)] with w hw using hpath ν w (him w (hsmall w hw))
    have e : ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w₀) x * (-(cexp w₀ * sinh x)) =
        1 / 2 * cexp w₀ * ∫ x in Ioi (0 : ℝ), (angerInt (ν + 1) (cexp w₀) x - angerInt (ν - 1) (cexp w₀) x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [angerInt]
      rw [show -((ν + 1) * (x : ℂ)) - cexp w₀ * sinh x = -(ν * x) - cexp w₀ * sinh x + -x by ring, show -((ν - 1) * (x : ℂ)) - cexp w₀ * sinh x = -(ν * x) - cexp w₀ * sinh x + x by ring,
        Complex.exp_add _ (-(x : ℂ)), Complex.exp_add _ (x : ℂ)]
      generalize cexp (-(ν * (x : ℂ)) - cexp w₀ * sinh x) = E
      rw [Complex.sinh]; ring
    rw [h2.deriv, hpath _ _ (him _ hw0'), hpath _ _ (him _ hw0'), ← mul_sub, ← integral_sub (hint _ _ (him _ hw0')) (hint _ _ (him _ hw0')), e]
    ring
  have := (hd w).hasDerivAt
  rwa [key] at this

/-- `d²𝐀_ν(e^w)/dw² = (ν² − e^{2w})𝐀_ν(e^w) + (e^w − ν)/π`. -/
theorem angerAL_ode (ν w : ℂ) : HasDerivAt (deriv (angerAL ν)) ((ν ^ 2 - cexp w ^ 2) * angerAL ν w + (cexp w - ν) / π) w := by
  have hd := differentiable_angerAL_w ν
  have hπ := Real.pi_pos
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have key : deriv (deriv (angerAL ν)) = fun w => (ν ^ 2 - cexp w ^ 2) * angerAL ν w + (cexp w - ν) / π := by
    refine eq_of_eventuallyEq_entire hd.deriv.deriv (by
      exact (((differentiable_const _).sub (Complex.differentiable_exp.pow 2)).mul hd).add ((Complex.differentiable_exp.sub_const _).div_const _)) ?_
    have hO : IsOpen {w : ℂ | |w.im| < π / 2} := isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im|) continuous_const
    filter_upwards [hO.mem_nhds (show |(0 : ℂ).im| < π / 2 by simp [hπ])] with w₀ hw₀
    have hsl : ∀ w : ℂ, |w.im| < π / 2 → cexp w ∈ slitPlane := fun w hw =>
      mem_slitPlane_iff.2 (Or.inl (by rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (cos_pos_of_abs hw)))
    have hA : ∀ z ∈ slitPlane, HasDerivAt (angerAc ν) (deriv (angerAc ν) z) z ∧
        HasDerivAt (deriv (angerAc ν)) ((1 / π * z⁻¹ - ν / π * (z ^ 2)⁻¹) - (1 / z * deriv (angerAc ν) z + (1 - ν ^ 2 / z ^ 2) * angerAc ν z)) z := fun z hz => by
      have h0 := dlmf_11_9_1_S 0 ν
      have h1 := dlmf_11_9_1_S (-1) ν
      have hdA : ∀ y ∈ slitPlane, HasDerivAt (angerAc ν) (1 / π * (deriv (lommelS 0 ν) y - ν * deriv (lommelS (-1) ν) y)) y := fun y hy =>
        ((h0.hasDerivAt isOpen_slitPlane hy).1.sub ((h1.hasDerivAt isOpen_slitPlane hy).1.const_mul ν)).const_mul _
      refine ⟨(hdA z hz).differentiableAt.hasDerivAt, ?_⟩
      have h2 := (((h0.hasDerivAt isOpen_slitPlane hz).2.sub ((h1.hasDerivAt isOpen_slitPlane hz).2.const_mul ν)).const_mul (1 / π : ℂ)).congr_of_eventuallyEq
        (f₁ := deriv (angerAc ν)) (by filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy using (hdA y hy).deriv)
      refine h2.congr_deriv ?_
      have e1 : z ^ ((0 : ℂ) - 1) = z⁻¹ := by rw [zero_sub, cpow_neg_one]
      have e2 : z ^ ((-1 : ℂ) - 1) = (z ^ 2)⁻¹ := by rw [show (-1 : ℂ) - 1 = -((2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
      rw [(hdA z hz).deriv, e1, e2, angerAc]; ring
    have hloc : ∀ w : ℂ, |w.im| < π / 2 → HasDerivAt (angerAL ν) (deriv (angerAc ν) (cexp w) * cexp w) w := fun w hw => by
      refine ((hA _ (hsl w hw)).1.comp w (Complex.hasDerivAt_exp w)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hw] with y hy using angerAL_eq_angerAc ν (lt_trans hy (by linarith))
    have h3 : HasDerivAt (deriv (angerAL ν)) (((1 / π * (cexp w₀)⁻¹ - ν / π * (cexp w₀ ^ 2)⁻¹) -
        (1 / cexp w₀ * deriv (angerAc ν) (cexp w₀) + (1 - ν ^ 2 / cexp w₀ ^ 2) * angerAc ν (cexp w₀))) * cexp w₀ * cexp w₀ + deriv (angerAc ν) (cexp w₀) * cexp w₀) w₀ := by
      refine (((hA _ (hsl w₀ hw₀)).2.comp w₀ (Complex.hasDerivAt_exp w₀)).mul (Complex.hasDerivAt_exp w₀)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hw₀] with y hy using (hloc y hy).deriv
    rw [h3.deriv, angerAL_eq_angerAc ν (lt_trans hw₀ (by linarith))]
    have hE := Complex.exp_ne_zero w₀
    generalize cexp w₀ = E at *
    field_simp; ring
  have := (hd.deriv w).hasDerivAt
  rwa [key] at this

/-! ### Comparison of two solutions -/

/-- Elementary bounds for `p = bε²`, `|p| ≤ ½`. -/
theorem trans_q_facts {ε b : ℂ} {M : ℝ} (hη : M * ‖ε‖ ^ 2 ≤ 1 / 2) (hb : ‖b‖ ≤ M) :
    ‖b * ε ^ 2‖ ≤ M * ‖ε‖ ^ 2 ∧ 1 / 2 ≤ ‖1 + b * ε ^ 2‖ ∧ 1 + b * ε ^ 2 ∈ slitPlane := by
  have h1 : ‖b * ε ^ 2‖ ≤ M * ‖ε‖ ^ 2 := by rw [norm_mul, norm_pow]; gcongr
  have h2 : 1 - ‖b * ε ^ 2‖ ≤ ‖1 + b * ε ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(b * ε ^ 2)); rw [norm_one, norm_neg, sub_neg_eq_add] at this; exact this
  refine ⟨h1, by linarith, mem_slitPlane_iff.2 (Or.inl ?_)⟩
  have := (abs_le.1 (abs_re_le_norm (b * ε ^ 2))).1
  rw [add_re, one_re]; linarith

/-- The residual of the comparison equation. -/
theorem trans_residual_le {ε b Yb Y1b : ℂ} {M B : ℝ} (hM : 0 ≤ M) (hη : M * ‖ε‖ ^ 2 ≤ 1 / 2) (hb : ‖b‖ ≤ M) (hY : ‖Yb‖ ≤ 2 * ‖ε‖ * B) (hY1 : ‖Y1b‖ ≤ 4 * ‖ε‖ * B) :
    ‖b * ((3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2) / (1 + b * ε ^ 2) ^ 2) * Yb - ε / π * ((3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2) / (1 + b * ε ^ 2) ^ 2) -
      ε ^ 2 / (1 + b * ε ^ 2) * Y1b‖ ≤ (32 * M ^ 2 * B + 16 * M + 8 * B) * ‖ε‖ ^ 3 := by
  obtain ⟨q1, q2, q3⟩ := trans_q_facts hη hb
  set η := ‖ε‖
  have hη0 : 0 ≤ η := norm_nonneg _
  have hq0 : 0 < ‖1 + b * ε ^ 2‖ := by linarith
  have p1 : ‖b * ε ^ 2‖ ≤ 1 / 2 := q1.trans hη
  have hXb : ‖(3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2) / (1 + b * ε ^ 2) ^ 2‖ ≤ 16 * (M * η ^ 2) := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have h1 : ‖3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2‖ ≤ 4 * (M * η ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (3 : ℂ), norm_mul (2 : ℂ), norm_pow (b * ε ^ 2), Complex.norm_ofNat, Complex.norm_ofNat]
      nlinarith [norm_nonneg (b * ε ^ 2)]
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ ‖1 + b * ε ^ 2‖ ^ 2 := by gcongr
    have h3 : 0 ≤ M * η ^ 2 := by positivity
    nlinarith
  generalize (3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2) / (1 + b * ε ^ 2) ^ 2 = X at hXb ⊢
  have hπn : ‖(π : ℂ)‖ = π := by rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have t1 : ‖b * X * Yb‖ ≤ M * (16 * (M * η ^ 2)) * (2 * η * B) := by rw [norm_mul, norm_mul]; gcongr
  have t2 : ‖ε / π * X‖ ≤ η * (16 * (M * η ^ 2)) := by
    rw [norm_mul, norm_div, hπn]
    gcongr
    exact div_le_self hη0 (by linarith [Real.pi_gt_three])
  have t3 : ‖ε ^ 2 / (1 + b * ε ^ 2) * Y1b‖ ≤ 2 * η ^ 2 * (4 * η * B) := by
    rw [norm_mul, norm_div, norm_pow]
    gcongr
    rw [div_le_iff₀ hq0]; nlinarith [sq_nonneg η]
  calc _ ≤ M * (16 * (M * η ^ 2)) * (2 * η * B) + η * (16 * (M * η ^ 2)) + 2 * η ^ 2 * (4 * η * B) := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3)
    _ = _ := by ring

/-- The right-hand side of the linear system for the difference `(e₁, e₂)`. -/
theorem trans_system_le {ε a b e₁ e₂ ρ : ℂ} {M C₁ E : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hη1 : ‖ε‖ ≤ 1) (hη : M * ‖ε‖ ^ 2 ≤ 1 / 2) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (h1 : ‖e₁‖ ≤ E) (h2 : ‖e₂‖ ≤ E) (hρ : ‖ρ‖ ≤ C₁ * ‖ε‖ ^ 3) :
    ‖(a * e₂, a * (-(b * (2 + b * ε ^ 2)) / (1 + b * ε ^ 2) ^ 2 * e₁ - ε ^ 2 / (1 + b * ε ^ 2) * e₂ + ρ))‖ ≤ (M * (10 * M + 3) + 1) * E + M * C₁ * ‖ε‖ ^ 3 := by
  obtain ⟨q1, q2, q3⟩ := trans_q_facts hη hb
  set η := ‖ε‖
  have hη0 : 0 ≤ η := norm_nonneg _
  have hE0 : 0 ≤ E := (norm_nonneg _).trans h1
  have hq0 : 0 < ‖1 + b * ε ^ 2‖ := by linarith
  have c1 : ‖-(b * (2 + b * ε ^ 2)) / (1 + b * ε ^ 2) ^ 2‖ ≤ 10 * M := by
    rw [norm_div, norm_neg, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
    have h2 : ‖2 + b * ε ^ 2‖ ≤ 5 / 2 := (norm_add_le _ _).trans (by rw [Complex.norm_two]; linarith)
    calc _ ≤ M * (5 / 2) := by gcongr
      _ = 10 * M * (1 / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have c2 : ‖ε ^ 2 / (1 + b * ε ^ 2)‖ ≤ 2 := by
    rw [norm_div, norm_pow, div_le_iff₀ hq0]
    have : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1
    linarith
  have hη30 : 0 ≤ M * C₁ * η ^ 3 := by positivity
  have hME : 0 ≤ M * E := by positivity
  have hMME : 0 ≤ M * M * E := by positivity
  rw [Prod.norm_def, max_le_iff]
  constructor
  · simp only
    rw [norm_mul]
    calc ‖a‖ * ‖e₂‖ ≤ M * E := by gcongr
      _ ≤ _ := by nlinarith
  · simp only
    rw [norm_mul]
    have h5 : ‖-(b * (2 + b * ε ^ 2)) / (1 + b * ε ^ 2) ^ 2 * e₁ - ε ^ 2 / (1 + b * ε ^ 2) * e₂ + ρ‖ ≤ 10 * M * E + 2 * E + C₁ * η ^ 3 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hρ)
      · rw [norm_mul]; gcongr
      · rw [norm_mul]; gcongr
    calc _ ≤ M * (10 * M * E + 2 * E + C₁ * η ^ 3) := by gcongr
      _ ≤ _ := by nlinarith

/-- Gronwall's inequality for the equation of `𝐀_{−ν}(ν + bν^{1/3})` as a function of `b` and its limit equation. -/
theorem trans_gronwall {y v Y Y1 : ℂ → ℂ} {ε a : ℂ} {M B C₀ : ℝ} (hM : 0 ≤ M) (hB0 : 0 ≤ B) (hη1 : ‖ε‖ ≤ 1) (hη : M * ‖ε‖ ^ 2 ≤ 1 / 2) (ha : ‖a‖ ≤ M)
    (hyd : ∀ b : ℂ, ‖b‖ ≤ M → HasDerivAt y (v b) b)
    (hvd : ∀ b : ℂ, ‖b‖ ≤ M → HasDerivAt v ((-(b * (2 + b * ε ^ 2)) * y b + ε * (2 + b * ε ^ 2) / π) / (1 + b * ε ^ 2) ^ 2 - ε ^ 2 / (1 + b * ε ^ 2) * v b) b)
    (hYd : ∀ b : ℂ, HasDerivAt Y (Y1 b) b) (hY1d : ∀ b : ℂ, HasDerivAt Y1 (-(2 * b) * Y b + 2 * ε / π) b)
    (hYb : ∀ b : ℂ, ‖b‖ ≤ M → ‖Y b‖ ≤ 2 * ‖ε‖ * B) (hY1b : ∀ b : ℂ, ‖b‖ ≤ M → ‖Y1 b‖ ≤ 4 * ‖ε‖ * B)
    (h0 : ‖y 0 - Y 0‖ ≤ C₀ * ‖ε‖ ^ 3) (h0' : ‖v 0 - Y1 0‖ ≤ C₀ * ‖ε‖ ^ 3) :
    ‖y a - Y a‖ ≤ (C₀ * Real.exp (M * (10 * M + 3) + 1) + M * (32 * M ^ 2 * B + 16 * M + 8 * B) / (M * (10 * M + 3) + 1) * (Real.exp (M * (10 * M + 3) + 1) - 1)) * ‖ε‖ ^ 3 := by
  set C₁ := 32 * M ^ 2 * B + 16 * M + 8 * B with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K := M * (10 * M + 3) + 1 with hK
  have hK0 : 0 < K := by positivity
  set ρ : ℂ → ℂ := fun b => b * ((3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2) / (1 + b * ε ^ 2) ^ 2) * Y b - ε / π * ((3 * (b * ε ^ 2) + 2 * (b * ε ^ 2) ^ 2) / (1 + b * ε ^ 2) ^ 2) -
      ε ^ 2 / (1 + b * ε ^ 2) * Y1 b with hρ
  have hsa : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖(s : ℂ) * a‖ ≤ M := fun s h0 h1 => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
    calc s * ‖a‖ ≤ 1 * ‖a‖ := by gcongr
      _ ≤ M := by rwa [one_mul]
  have hd2 : ∀ b : ℂ, ‖b‖ ≤ M → HasDerivAt (fun b => v b - Y1 b)
      (-(b * (2 + b * ε ^ 2)) / (1 + b * ε ^ 2) ^ 2 * (y b - Y b) - ε ^ 2 / (1 + b * ε ^ 2) * (v b - Y1 b) + ρ b) b := fun b hb => by
    refine ((hvd b hb).sub (hY1d b)).congr_deriv ?_
    have hq0 := slitPlane_ne_zero (trans_q_facts hη hb).2.2
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [hρ]
    generalize y b = y0
    generalize Y b = Y0
    generalize v b = v0
    generalize Y1 b = Z0
    field_simp
    ring
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * a) a s := fun s => by simpa using ((hasDerivAt_id s).ofReal_comp).mul_const a
  have hEd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → HasDerivAt (fun s : ℝ => (y (s * a) - Y (s * a), v (s * a) - Y1 (s * a)))
      (a * (v (s * a) - Y1 (s * a)), a * (-(s * a * (2 + s * a * ε ^ 2)) / (1 + s * a * ε ^ 2) ^ 2 * (y (s * a) - Y (s * a)) -
        ε ^ 2 / (1 + s * a * ε ^ 2) * (v (s * a) - Y1 (s * a)) + ρ (s * a))) s := fun s h0 h1 => by
    have hb := hsa s h0 h1
    have d1 := ((hyd _ hb).sub (hYd _)).comp s (hl s)
    have d2 := (hd2 _ hb).comp s (hl s)
    exact (d1.prodMk d2).congr_deriv (Prod.ext (mul_comm _ _) (mul_comm _ _))
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := C₀ * ‖ε‖ ^ 3) (K := K) (ε := M * C₁ * ‖ε‖ ^ 3) (a := 0) (b := 1)
    (fun s hs => (hEd s hs.1 hs.2).continuousAt.continuousWithinAt) (fun s hs => (hEd s hs.1 hs.2.le).hasDerivWithinAt)
    (by rw [Prod.norm_def, max_le_iff]; simp only [ofReal_zero, zero_mul]; exact ⟨h0, h0'⟩)
    (fun s hs => trans_system_le hM hC₁0 hη1 hη ha (hsa s hs.1 hs.2.le) (by rw [Prod.norm_def]; exact le_max_left _ _) (by rw [Prod.norm_def]; exact le_max_right _ _)
      (trans_residual_le hM hη (hsa s hs.1 hs.2.le) (hYb _ (hsa s hs.1 hs.2.le)) (hY1b _ (hsa s hs.1 hs.2.le)))) 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 hK0.ne'] at hgr
  simp only [mul_one] at hgr
  have h6 := (norm_fst_le _).trans hgr
  simp only [ofReal_one, one_mul] at h6
  refine h6.trans (le_of_eq ?_)
  ring

/-! ### 11.11.17 -/

/-- **DLMF 11.11.17**: `𝐀_{−ν}(ν + aν^{1/3}) = 2^{1/3}ν^{−1/3}Hi(−2^{1/3}a) + O(ν^{−1})`, uniformly for `|a| ≤ M`, `|ph ν| ≤ 2π − δ`; `ν = e^L` on the log surface,
`ν + aν^{1/3} = e^{transW L a}`. -/
theorem dlmf_11_11_17 {δ : ℝ} (hδ : 0 < δ) (M : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ L a : ℂ, R ≤ L.re → |L.im| ≤ 2 * π - δ → ‖a‖ ≤ M →
    ‖angerAL (-cexp L) (transW L a) - ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * cexp (-(L / 3)) * scorerHi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a))‖ ≤ C / ‖cexp L‖ := by
  by_cases hM : M < 0
  · exact ⟨0, 0, le_rfl, fun L a _ _ h => absurd (norm_nonneg a) (by linarith)⟩
  push Not at hM
  obtain ⟨C₀, hC₀, hT⟩ := angT_expansion hδ
  set κ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ3 : κ ^ 3 = 2 := by rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have hκ2 : κ ≤ 2 := by
    by_contra h; push Not at h
    have : 2 ^ 3 < κ ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hκ3] at this; norm_num at this
  have hκsq : (2 : ℝ) ^ (2 / 3 : ℝ) = κ ^ 2 := by rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have hκ3c : (κ : ℂ) ^ 3 = 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hκ3
  -- bounds of `Hi`, `Hi′`
  have cHi : Continuous scorerHi := continuous_iff_continuousAt.2 fun z => (hasDerivAt_scorerHi z).continuousAt
  have cHiD : Continuous scorerHiD := continuous_iff_continuousAt.2 fun z => (hasDerivAt_scorerHiD z).continuousAt
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) (κ * M)).exists_bound_of_continuousOn cHi.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) (κ * M)).exists_bound_of_continuousOn cHiD.continuousOn
  set B := max |B₁| |B₂| with hB
  have hB0 : 0 ≤ B := le_max_of_le_left (abs_nonneg _)
  set C₁ := 32 * M ^ 2 * B + 16 * M + 8 * B with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K := M * (10 * M + 3) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨C₀ * Real.exp K + M * C₁ / K * (Real.exp K - 1), max 0 (3 / 2 * Real.log (max 1 (2 * M))), ?_, fun L a hR him ha => ?_⟩
  · have : 1 ≤ Real.exp K := Real.one_le_exp hK0.le
    have : 0 ≤ M * C₁ / K * (Real.exp K - 1) := mul_nonneg (by positivity) (by linarith)
    positivity
  have hL0 : 0 ≤ L.re := (le_max_left _ _).trans hR
  set ε : ℂ := cexp (-(L / 3)) with hε
  set η := ‖ε‖ with hη
  have hη0 : 0 < η := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hηe : η = Real.exp (-(L.re / 3)) := by
    rw [hη, hε, Complex.norm_exp]; congr 1
    rw [show -(L / 3) = ((-(1 / 3) : ℝ) : ℂ) * L by push_cast; ring, re_ofReal_mul]; ring
  have hη1 : η ≤ 1 := by rw [hηe]; exact Real.exp_le_one_iff.2 (by linarith)
  have hη3 : η ^ 3 = Real.exp (-L.re) := by rw [hηe, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hε0 : ε ≠ 0 := Complex.exp_ne_zero _
  have hεL : cexp L * ε ^ 3 = 1 := by rw [hε, ← Complex.exp_natCast_mul, ← Complex.exp_add]; push_cast; rw [show L + 3 * -(L / 3) = 0 by ring, Complex.exp_zero]
  have hε2 : cexp (-(2 * L / 3)) = ε ^ 2 := by rw [hε, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hMη : M * η ^ 2 ≤ 1 / 2 := by
    have h1 : 2 * M ≤ Real.exp (2 / 3 * L.re) := by
      calc 2 * M ≤ max 1 (2 * M) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (2 * M))) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.2 (by have := (le_max_right _ _).trans hR; linarith)
    have h2 : η ^ 2 * Real.exp (2 / 3 * L.re) = 1 := by rw [hηe, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; rw [show 2 * -(L.re / 3) + 2 / 3 * L.re = 0 by ring, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg η)]
  -- the functions of `b`, `|b| ≤ M`
  set N : ℂ := -cexp L with hN
  set W : ℂ → ℂ := transW L with hW
  set D := deriv (angerAL N) with hD
  set y : ℂ → ℂ := fun b => angerAL N (W b) with hy
  set v : ℂ → ℂ := fun b => D (W b) * (ε ^ 2 / (1 + b * ε ^ 2)) with hv
  set Y : ℂ → ℂ := fun b => κ * ε * scorerHi (-(κ * b)) with hY
  set Y1 : ℂ → ℂ := fun b => -(κ ^ 2 * ε * scorerHiD (-(κ * b))) with hY1
  have hq : ∀ b : ℂ, ‖b‖ ≤ M → _ := fun b hb => trans_q_facts (ε := ε) hMη hb
  have hWd : ∀ b : ℂ, ‖b‖ ≤ M → HasDerivAt W (ε ^ 2 / (1 + b * ε ^ 2)) b ∧ cexp (W b) = cexp L * (1 + b * ε ^ 2) := fun b hb => by
    have h1 := (hq b hb).2.2
    have h2 : HasDerivAt (fun b : ℂ => 1 + b * ε ^ 2) (ε ^ 2) b := by simpa using ((hasDerivAt_id b).mul_const (ε ^ 2)).const_add 1
    have e : W = fun b => L + log (1 + b * ε ^ 2) := by funext b; rw [hW, transW, hε2]
    constructor
    · rw [e]; exact (h2.clog h1).const_add L
    · rw [e]; simp only; rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero h1)]
  have hyd : ∀ b : ℂ, ‖b‖ ≤ M → HasDerivAt y (v b) b := fun b hb =>
    ((differentiable_angerAL_w N (W b)).hasDerivAt).comp b (hWd b hb).1
  have hvd : ∀ b : ℂ, ‖b‖ ≤ M → HasDerivAt v ((-(b * (2 + b * ε ^ 2)) * y b + ε * (2 + b * ε ^ 2) / π) / (1 + b * ε ^ 2) ^ 2 - ε ^ 2 / (1 + b * ε ^ 2) * v b) b := fun b hb => by
    obtain ⟨h1, h2⟩ := hWd b hb
    have hq0 := slitPlane_ne_zero (hq b hb).2.2
    have h3 : HasDerivAt (fun b : ℂ => 1 + b * ε ^ 2) (ε ^ 2) b := by simpa using ((hasDerivAt_id b).mul_const (ε ^ 2)).const_add 1
    have h4 := ((angerAL_ode N (W b)).comp b h1).mul ((hasDerivAt_const b (ε ^ 2)).div h3 hq0)
    refine h4.congr_deriv ?_
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have eL : cexp L = (ε ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left hεL
    simp only [hv, hy, Function.comp, h2, hD, hN, eL, Pi.div_apply]
    generalize angerAL _ (W b) = AA
    generalize deriv (angerAL (-(ε ^ 3)⁻¹)) (W b) = DD
    field_simp
    ring
  have hlin : ∀ b : ℂ, HasDerivAt (fun b : ℂ => -((κ : ℂ) * b)) (-κ) b := fun b =>
    ((((hasDerivAt_id b).const_mul (κ : ℂ)).neg).congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hYd : ∀ b : ℂ, HasDerivAt Y (Y1 b) b := fun b => by
    refine (((hasDerivAt_scorerHi (-(κ * b))).comp b (hlin b)).const_mul (κ * ε)).congr_deriv ?_
    simp only [hY1]; ring
  have hY1d : ∀ b : ℂ, HasDerivAt Y1 (-(2 * b) * Y b + 2 * ε / π) b := fun b => by
    refine ((((hasDerivAt_scorerHiD (-(κ * b))).comp b (hlin b)).const_mul (κ ^ 2 * ε)).neg).congr_deriv ?_
    simp only [hY]
    linear_combination (ε * (-(κ * b) * scorerHi (-(κ * b)) + 1 / π)) * hκ3c
  have hbk : ∀ b : ℂ, ‖b‖ ≤ M → -((κ : ℂ) * b) ∈ Metric.closedBall (0 : ℂ) (κ * M) := fun b hb => by
    rw [mem_closedBall_zero_iff, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hκ0.le]; gcongr
  have hYb : ∀ b : ℂ, ‖b‖ ≤ M → ‖Y b‖ ≤ 2 * ‖ε‖ * B := fun b hb => by
    simp only [hY]; rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hκ0.le]
    gcongr
    exact (hB₁ _ (hbk b hb)).trans ((le_abs_self _).trans (le_max_left _ _))
  have hY1b : ∀ b : ℂ, ‖b‖ ≤ M → ‖Y1 b‖ ≤ 4 * ‖ε‖ * B := fun b hb => by
    simp only [hY1]; rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hκ0.le]
    gcongr
    · nlinarith
    · exact (hB₂ _ (hbk b hb)).trans ((le_abs_self _).trans (le_max_right _ _))
  have hE0 : ‖y 0 - Y 0‖ ≤ C₀ * ‖ε‖ ^ 3 ∧ ‖v 0 - Y1 0‖ ≤ C₀ * ‖ε‖ ^ 3 := by
    obtain ⟨t0, t1⟩ := hT L hL0 him
    have hW0 : W 0 = L := by rw [hW, transW, zero_mul, add_zero, Complex.log_one, add_zero]
    have eL : cexp L = (ε ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left hεL
    rw [← hη]
    constructor
    · rw [hη3]
      refine le_trans (le_of_eq ?_) t0
      simp only [hy, hY, hW0, mul_zero, neg_zero, angT0, hN, hε]; congr 1; ring
    · have e1 : D L = -(cexp L) * angT1 L := by
        rw [hD, (hasDerivAt_angerAL N L).deriv, angT1, hN]; ring
      have e2 : v 0 - Y1 0 = -ε⁻¹ * (angT1 L - ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * scorerHiD 0 * cexp (-(2 * L / 3))) := by
        simp only [hv, hY1, hW0, mul_zero, neg_zero, zero_mul, add_zero, div_one, e1, hε2, hκsq, eL]
        push_cast; field_simp; ring
      rw [e2, norm_mul, norm_neg, norm_inv, ← hη]
      have h3 : Real.exp (-(4 / 3 * L.re)) = η ^ 4 := by rw [hηe, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [h3] at t1
      calc η⁻¹ * _ ≤ η⁻¹ * (C₀ * η ^ 4) := by gcongr
        _ = _ := by field_simp
  have h6 := trans_gronwall hM hB0 hη1 hMη ha hyd hvd hYd hY1d hYb hY1b hE0.1 hE0.2
  refine h6.trans (le_of_eq ?_)
  rw [Complex.norm_exp L, div_eq_mul_inv _ (Real.exp L.re), ← Real.exp_neg, ← hη3]

/-- **DLMF 11.11.17** for principal values: `ν + aν^{1/3}`, `|ph ν| ≤ π − δ`, `|a| ≤ M`. -/
theorem dlmf_11_11_17_principal {δ : ℝ} (hδ : 0 < δ) (M : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ ν a : ℂ, R ≤ ‖ν‖ → |arg ν| ≤ π - δ → ‖a‖ ≤ M →
    ‖angerAc (-ν) (ν + a * ν ^ (1 / 3 : ℂ)) - ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / ν ^ (1 / 3 : ℂ) * scorerHi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a))‖ ≤ C / ‖ν‖ := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, hC, h⟩ := dlmf_11_11_17 hδ M
  -- `|ph(1 + p)| < δ` for small `p`
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ p : ℂ, ‖p‖ < r → 1 + p ≠ 0 ∧ |(log (1 + p)).im| < δ := by
    have hc : ContinuousAt (fun p : ℂ => |(log (1 + p)).im|) 0 :=
      (continuous_abs.comp continuous_im).continuousAt.comp (ContinuousAt.clog (by fun_prop) (by simp))
    have h1 : ∀ᶠ p : ℂ in 𝓝 0, |(log (1 + p)).im| < δ := hc.eventually_lt_const (by simpa using hδ)
    have h2 : ∀ᶠ p : ℂ in 𝓝 0, 1 + p ≠ 0 := (by fun_prop : ContinuousAt (fun p : ℂ => 1 + p) 0).eventually_ne (by simp)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 (h2.and h1)
    exact ⟨r, hr, fun p hp => h3 (by simpa using hp)⟩
  set m := max 1 (|M| / r + 1) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  refine ⟨C, max (Real.exp R) (m ^ 3), hC, lt_max_of_lt_left (Real.exp_pos R), fun ν a hR harg ha => ?_⟩
  have hR1 := (le_max_left _ _).trans hR
  have hR2 := (le_max_right _ _).trans hR
  have hn0 : 0 < ‖ν‖ := (Real.exp_pos R).trans_le hR1
  have hν : ν ≠ 0 := norm_pos_iff.1 hn0
  have h1 := h (log ν) a (by rw [log_re, Real.le_log_iff_exp_le hn0]; exact hR1) (by rw [log_im]; linarith) ha
  rw [Complex.exp_log hν] at h1
  have hc3 : ν ^ (1 / 3 : ℂ) = cexp (log ν / 3) := by rw [cpow_def_of_ne_zero hν]; congr 1; ring
  -- smallness of `aν^{−2/3}`
  have hsm : ‖a * cexp (-(2 * log ν / 3))‖ < r := by
    set t := ‖cexp (log ν / 3)‖ with ht
    have ht3 : t ^ 3 = ‖ν‖ := by rw [ht, norm_cexp_div_three, Complex.exp_log hν]
    have ht0 : 0 ≤ t := norm_nonneg _
    have hmt : m ≤ t := by by_contra hlt; push Not at hlt; have : t ^ 3 < m ^ 3 := pow_lt_pow_left₀ hlt ht0 (by norm_num); rw [ht3] at this; linarith
    have ht1 : 0 < t := by linarith
    rw [norm_mul, norm_cexp_neg_two_thirds, ← ht, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have h4 : |M| / r + 1 ≤ t := (le_max_right _ _).trans hmt
    have h5 : |M| < r * t := by
      have : |M| / r < t := by linarith
      rwa [div_lt_iff₀ hr, mul_comm] at this
    calc ‖a‖ ≤ |M| := ha.trans (le_abs_self M)
      _ < r * t := h5
      _ ≤ r * t ^ 2 := by gcongr; nlinarith
  obtain ⟨g1, g2⟩ := hr' _ hsm
  have hW : |(transW (log ν) a).im| < π := by
    rw [transW, add_im, log_im]
    refine (abs_add_le _ _).trans_lt ?_
    rw [log_im] at g2 ⊢
    linarith
  have e : cexp (transW (log ν) a) = ν + a * ν ^ (1 / 3 : ℂ) := by rw [cexp_transW g1, Complex.exp_log hν, hc3]
  rw [angerAL_eq_angerAc _ hW, e, Complex.exp_neg, ← hc3, ← div_eq_mul_inv] at h1
  exact h1

/-! ### `a = 0` -/

/-- `Hi(0) = 2/(3^{7/6}Γ(2/3))`. -/
theorem scorerHi_zero_eq : scorerHi 0 = ((2 / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
  have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three] at hrefl
  have h3 : (3 : ℝ) ^ (7 / 6 : ℝ) = 3 ^ (2 / 3 : ℝ) * √3 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add three_pos]; norm_num
  have hs : √3 ≠ 0 := by positivity
  have hs2 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc : scorerCoeff 0 = 3 ^ (-(2 / 3) : ℝ) * Real.Gamma (1 / 3) := by
    rw [scorerCoeff]; norm_num
  rw [scorerHi_zero_coeff, hc]
  have e : 1 / π * (3 ^ (-(2 / 3) : ℝ) * Real.Gamma (1 / 3)) = 2 / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) := by
    have hp : (0 : ℝ) < 3 ^ (2 / 3 : ℝ) := by positivity
    rw [h3, Real.rpow_neg three_pos.le]
    have hG1 : Real.Gamma (1 / 3) = 2 * π / √3 / Real.Gamma (2 / 3) := by rw [eq_div_iff hG.ne', hrefl]; field_simp
    rw [hG1]
    have := Real.pi_pos
    field_simp
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) e

theorem two_rpow_mul_Hi_zero : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * scorerHi 0 = ((2 ^ (4 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
  have h : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) * 2 := by nth_rw 3 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos]; norm_num
  rw [scorerHi_zero_eq, h, ← ofReal_mul]; congr 1; ring

/-- **DLMF 11.11.16**: `𝐀_{−ν}(ν) = 2^{4/3}/(3^{7/6}Γ(2/3)ν^{1/3}) + O(ν^{−1})`, `ν = e^L`, `|ph ν| ≤ 2π − δ`. -/
theorem dlmf_11_11_16 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℂ, 0 ≤ L.re → |L.im| ≤ 2 * π - δ →
    ‖angerAL (-cexp L) L - ((2 ^ (4 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) / cexp (L / 3)‖ ≤ C / ‖cexp L‖ := by
  obtain ⟨C, hC, h⟩ := angT_expansion hδ
  refine ⟨C, hC, fun L h0 h1 => ?_⟩
  have h2 := (h L h0 h1).1
  rw [two_rpow_mul_Hi_zero, Complex.exp_neg, ← div_eq_mul_inv, angT0] at h2
  rwa [Complex.norm_exp L, div_eq_mul_inv C, ← Real.exp_neg]

/-! ### `𝐉_ν(ν)`, `𝐄_ν(ν)`, `ν → +∞` -/

theorem norm_angerAc_self_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℝ, 1 ≤ ν → ‖angerAc ν ν‖ ≤ C / ν := by
  obtain ⟨C, hC, h⟩ := dlmf_11_11_8 one_pos (Θ := 0) Real.pi_pos (Or.inl le_rfl) 0
  refine ⟨C, hC, fun ν hν => ?_⟩
  have h0 : 0 < ν := by linarith
  have h1 := h ν (by rw [arg_ofReal_of_nonneg h0.le, abs_zero]) (by rw [norm_real, Real.norm_of_nonneg h0.le]; exact hν)
  rwa [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, ofReal_one, one_mul, norm_real, Real.norm_of_nonneg h0.le, mul_zero, zero_add, pow_one] at h1

theorem rpow_neg_three_thirds {ν : ℝ} : ν ^ (-(2 * ((1 : ℕ) : ℝ) + 1 : ℝ) / 3) = ν⁻¹ := by rw [← Real.rpow_neg_one]; norm_num

/-- **DLMF 11.11.18**: `𝐉_ν(ν) = 2^{1/3}/(3^{2/3}Γ(2/3)ν^{1/3}) + O(ν^{−1})`, `ν → +∞`. -/
theorem dlmf_11_11_18 : ∃ C R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν →
    ‖angerJ ν ν - ((2 ^ (1 / 3 : ℝ) / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) / (ν : ℂ) ^ (1 / 3 : ℂ)‖ ≤ C / ν := by
  obtain ⟨C₀, hC₀, h0⟩ := norm_angerAc_self_le
  obtain ⟨C₁, R₁, h1⟩ := dlmf_10_19_8_J (δ := π / 4) (by positivity) (by linarith [Real.pi_pos]) 0 1
  set q := ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * airyAiD 0 * tlEval (transQq 0) 0 with hq
  refine ⟨C₁ + ‖q‖ + C₀, max R₁ 1, lt_max_of_lt_right one_pos, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  have h00 : 0 < ν := by linarith
  have hn : ‖(ν : ℂ)‖ = ν := by rw [norm_real, Real.norm_of_nonneg h00.le]
  have h2 := h1 ν (by rw [arg_ofReal_of_nonneg h00.le, abs_zero]; linarith [Real.pi_pos]) (by rw [hn]; exact (le_max_left _ _).trans hν)
  rw [hn, rpow_neg_three_thirds, Finset.sum_range_one, Finset.sum_range_one, transPq_vals.1] at h2
  simp only [zero_mul, add_zero, mul_zero, neg_zero, Nat.cast_zero, zero_div, cpow_zero, div_one, tlEval_cons, tlEval_nil, Rat.cast_one, mul_one] at h2
  have h3 := h0 ν hν1
  have hs : ‖sin ((π : ℂ) * ν)‖ ≤ 1 := by rw [← ofReal_mul, ← ofReal_sin, norm_real]; exact Real.abs_sin_le_one _
  have hc : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airyAi 0 = ((2 ^ (1 / 3 : ℝ) / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
    rw [dlmf_9_2_3, ← ofReal_mul, mul_one_div]
  have hsl : (ν : ℂ) ∈ slitPlane := ofReal_mem_slitPlane h00
  have e : angerJ ν ν - ((2 ^ (1 / 3 : ℝ) / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) / (ν : ℂ) ^ (1 / 3 : ℂ) =
      (besselJ ν ν - (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / (ν : ℂ) ^ (1 / 3 : ℂ) * airyAi 0 + ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) / ν * airyAiD 0 * tlEval (transQq 0) 0)) + q / ν +
        sin (π * ν) * angerAc ν ν := by
    rw [dlmf_11_10_15_slit ν hsl, ← hc, hq]; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_div, hn, add_div, add_div, div_eq_mul_inv C₁]
  refine add_le_add (add_le_add h2 le_rfl) ?_
  rw [norm_mul (sin _)]
  calc _ ≤ 1 * (C₀ / ν) := mul_le_mul hs h3 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **DLMF 11.11.19**: `𝐄_ν(ν) = 2^{1/3}/(3^{7/6}Γ(2/3)ν^{1/3}) + O(ν^{−1})`, `ν → +∞`. -/
theorem dlmf_11_11_19 : ∃ C R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν →
    ‖weberEc ν ν - ((2 ^ (1 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) / (ν : ℂ) ^ (1 / 3 : ℂ)‖ ≤ C / ν := by
  have hπ := Real.pi_pos
  obtain ⟨C₀, hC₀, h0⟩ := norm_angerAc_self_le
  obtain ⟨C₁, R₁, h1⟩ := dlmf_10_19_8_Y (δ := π / 4) (by positivity) (by linarith) 0 1
  obtain ⟨C₂, hC₂, h2'⟩ := dlmf_11_11_16 (δ := π) hπ
  set q := ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) * airyBiD 0 * tlEval (transQq 0) 0 with hq
  refine ⟨C₁ + ‖q‖ + C₀ + C₂, max R₁ 1, lt_max_of_lt_right one_pos, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  have h00 : 0 < ν := by linarith
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 h00.ne'
  have hn : ‖(ν : ℂ)‖ = ν := by rw [norm_real, Real.norm_of_nonneg h00.le]
  have h2 := h1 ν (by rw [arg_ofReal_of_nonneg h00.le, abs_zero]; linarith) (by rw [hn]; exact (le_max_left _ _).trans hν)
  rw [hn, rpow_neg_three_thirds, Finset.sum_range_one, Finset.sum_range_one, transPq_vals.1] at h2
  simp only [zero_mul, add_zero, mul_zero, neg_zero, Nat.cast_zero, zero_div, cpow_zero, div_one, tlEval_cons, tlEval_nil, Rat.cast_one, mul_one] at h2
  have h3 := h0 ν hν1
  have him : (log (ν : ℂ)).im = 0 := by rw [log_im, arg_ofReal_of_nonneg h00.le]
  have h4 := h2' (log ν) (by rw [log_re, hn]; exact Real.log_nonneg hν1) (by rw [him, abs_zero]; linarith)
  rw [angerAL_eq_angerAc _ (by rw [him, abs_zero]; exact hπ), Complex.exp_log hνc, hn] at h4
  have hc3 : cexp (log (ν : ℂ) / 3) = (ν : ℂ) ^ (1 / 3 : ℂ) := by rw [cpow_def_of_ne_zero hνc]; congr 1; ring
  rw [hc3] at h4
  have hs : ‖cos ((π : ℂ) * ν)‖ ≤ 1 := by rw [← ofReal_mul, ← ofReal_cos, norm_real]; exact Real.abs_cos_le_one _
  -- `2^{1/3}Bi(0) − 2^{4/3}/(3^{7/6}Γ(2/3)) = 2^{1/3}/(3^{7/6}Γ(2/3))`
  have hc : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * airyBi 0 - ((2 ^ (4 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) =
      ((2 ^ (1 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
    have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have a1 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) * 2 := by nth_rw 3 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos]; norm_num
    have a2 : (3 : ℝ) ^ (7 / 6 : ℝ) = 3 ^ (1 / 6 : ℝ) * 3 := by nth_rw 3 [← Real.rpow_one 3]; rw [← Real.rpow_add three_pos]; norm_num
    rw [dlmf_9_2_5, ← ofReal_mul, ← ofReal_sub, a1, a2]
    congr 1
    have : (0 : ℝ) < 3 ^ (1 / 6 : ℝ) := by positivity
    field_simp; ring
  have hsl : (ν : ℂ) ∈ slitPlane := ofReal_mem_slitPlane h00
  have e : weberEc ν ν - ((2 ^ (1 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) / (ν : ℂ) ^ (1 / 3 : ℂ) =
      -(besselY ν ν - (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / (ν : ℂ) ^ (1 / 3 : ℂ) * airyBi 0) - ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) / ν * airyBiD 0 * tlEval (transQq 0) 0)) + q / ν -
        cos (π * ν) * angerAc ν ν - (angerAc (-ν) ν - ((2 ^ (4 / 3 : ℝ) / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) / (ν : ℂ) ^ (1 / 3 : ℂ)) := by
    rw [dlmf_11_10_16_slit ν hsl, ← hc, hq]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [add_div]
  refine add_le_add ((norm_sub_le _ _).trans ?_) h4
  rw [add_div]
  refine add_le_add ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_neg, norm_div, hn, add_div, div_eq_mul_inv C₁]
    exact add_le_add h2 le_rfl
  · rw [norm_mul]
    calc _ ≤ 1 * (C₀ / ν) := mul_le_mul hs h3 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

end Azurite.DLMF
