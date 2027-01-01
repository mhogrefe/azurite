/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32K
public import Azurite.Texts.DLMF.Chapter10.Section22Mellin
public import Azurite.Texts.DLMF.Chapter10.Section17Hankel

@[expose] public section

/-!
# DLMF 10.22.48: `∫₀^∞ J_μ(x cosh φ)(cosh φ)^{1−μ}(sinh φ)^{2ν+1}dφ`

With `s = cosh φ` this is `∫₁^∞ J_μ(xs)s^{1−μ}(s² − 1)^νds`. For `K_μ` in place of `J_μ` the integral
converges absolutely and is computed by Fubini from 10.32.10 (`integral_besselK_sonine`, `ℜz > 0`).
At `z = −iζ` this is the formula for `H^{(1)}_μ(ζs)`, `ℑζ > 0`; one integration by parts on
`(2, ∞)` makes the integral absolutely convergent up to real `ζ` (`sonineValue`), so `ζ → x > 0`
gives the formula for `H^{(1)}_μ`, conjugation the one for `H^{(2)}_μ`, and `J = ½(H^{(1)} + H^{(2)})`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### The formula for `K_μ` -/

/-- `K_μ(zs)s^{1−μ}(s² − 1)^ν`. -/
noncomputable def sonineK (μ ν z : ℂ) (s : ℝ) : ℂ :=
  besselK μ (z * s) * ((s : ℂ) ^ (1 - μ) * ((s : ℂ) ^ 2 - 1) ^ ν)

theorem integral_besselK_sonine_real {ν : ℂ} (hν : -1 < ν.re) (μ : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (sonineK μ ν x) (Ioi 1) ∧
    ∫ s in Ioi (1 : ℝ), sonineK μ ν x s =
      2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * besselK (μ - ν - 1) x := by
  have hx2 : 0 < x / 2 := by positivity
  have hP : ((x / 2 : ℝ) : ℂ) ^ μ ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h (ofReal_ne_zero.2 hx2.ne')
  set h : ℝ → ℂ := fun u => (u : ℂ) ^ (μ - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u))) with hh
  have e0 : ∀ u ∈ Ioi (0 : ℝ), h u * ((u : ℂ) ^ (-(ν + 1)) * cexp (-u)) =
      (u : ℂ) ^ (μ - ν - 1 - 1) *
        cexp (-((x : ℂ) / 2 * (u / ((x / 2 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) / u))) := fun u hu => by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
    rw [← inv_exp_rewrite hx hu, show μ - ν - 1 - 1 = (μ - 1) + -(ν + 1) by ring,
      cpow_add _ _ hu0]
    simp only [hh]; ring
  have hi : IntegrableOn (fun u : ℝ => h u * ((u : ℂ) ^ (-(ν + 1)) * cexp (-u))) (Ioi 0) :=
    (integrableOn_cpow_mul_exp_add_inv hx hx2 _).congr_fun (fun u hu => (e0 u hu).symm)
      measurableSet_Ioi
  obtain ⟨f1, f2⟩ := integral_sq_sub_one_fubini hν (continuousOn_cpow_mul_exp_inv _ x) hi
  have e1 : ∀ s ∈ Ioi (1 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ ν *
      ∫ u in Ioi (0 : ℝ), h u * cexp (-(u * (s : ℂ) ^ 2)) =
        2 * ((x / 2 : ℝ) : ℂ) ^ μ * sonineK μ ν x s := fun s hs => by
    have hs0 : (0 : ℝ) < s := one_pos.trans hs
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hc : 0 < x / 2 * s⁻¹ := by positivity
    have e2 : ∀ u ∈ Ioi (0 : ℝ), h u * cexp (-(u * (s : ℂ) ^ 2)) = (u : ℂ) ^ (μ - 1) *
        cexp (-(((x * s : ℝ) : ℂ) / 2 * (u / ((x / 2 * s⁻¹ : ℝ) : ℂ) +
          ((x / 2 * s⁻¹ : ℝ) : ℂ) / u))) := fun u hu => by
      have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
      simp only [hh]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; field_simp; ring
    have e3 : ((s⁻¹ : ℝ) : ℂ) ^ μ = (s : ℂ) ^ (-μ) := by
      rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hs0.le]; exact Real.pi_pos.ne),
        ← cpow_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_cpow_mul_exp_add_inv
      (mul_pos hx hs0) hc, ofReal_mul (x / 2), ofReal_pos_mul_cpow hx2, e3, sonineK, ofReal_mul,
      show 1 - μ = 1 + -μ by ring, cpow_add _ _ hsc, cpow_one]
    ring
  have hP2 : 2 * ((x / 2 : ℝ) : ℂ) ^ μ ≠ 0 := mul_ne_zero two_ne_zero hP
  refine ⟨((f1.congr_fun e1 measurableSet_Ioi).const_mul (2 * ((x / 2 : ℝ) : ℂ) ^ μ)⁻¹).congr
    (Eventually.of_forall fun s => inv_mul_cancel_left₀ hP2 _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi e0, integral_cpow_mul_exp_add_inv hx hx2] at f2
  have hx2c : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx2.ne'
  have e4 : (2 : ℂ) ^ ν * (x : ℂ) ^ (-(ν + 1)) = 1 / 2 * ((x / 2 : ℝ) : ℂ) ^ (-(ν + 1)) := by
    rw [show (x / 2 : ℝ) = x * 2⁻¹ by ring, ofReal_mul, ofReal_pos_mul_cpow hx, ofReal_inv,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg _ (ν + 1),
      cpow_neg _ (ν + 1), inv_inv]
    push_cast
    rw [cpow_add _ _ two_ne_zero, cpow_one]; ring
  have e5 : ((x / 2 : ℝ) : ℂ) ^ (μ - ν - 1) =
      ((x / 2 : ℝ) : ℂ) ^ μ * ((x / 2 : ℝ) : ℂ) ^ (-(ν + 1)) := by
    rw [← cpow_add _ _ hx2c]; congr 1; ring
  rw [← inv_mul_cancel_left₀ hP2 (∫ s in Ioi (1 : ℝ), _), f2, e5]
  calc _ = Gamma (ν + 1) * (1 / 2 * ((x / 2 : ℝ) : ℂ) ^ (-(ν + 1))) * besselK (μ - ν - 1) x := by
        field_simp
    _ = _ := by rw [← e4]; ring

theorem mem_halfPlane_mul {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) : 0 < (z * s).re := by
  rw [re_mul_ofReal]; positivity

theorem continuousOn_sonine_weight (μ ν : ℂ) :
    ContinuousOn (fun s : ℝ => (s : ℂ) ^ (1 - μ) * ((s : ℂ) ^ 2 - 1) ^ ν) (Ioi 1) := fun _ hs =>
  ((hasDerivAt_cpow_ofReal (1 - μ) (one_pos.trans hs)).continuousAt.mul
    (continuousAt_sq_sub_one_cpow ν hs)).continuousWithinAt

/-- `∫₁^∞ K_μ(zs)s^{1−μ}(s² − 1)^νds = 2^νΓ(ν + 1)z^{−ν−1}K_{μ−ν−1}(z)`, `ℜν > −1`, `ℜz > 0`. -/
theorem integral_besselK_sonine {ν : ℂ} (hν : -1 < ν.re) (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (sonineK μ ν z) (Ioi 1) ∧
    ∫ s in Ioi (1 : ℝ), sonineK μ ν z s =
      2 ^ ν * Gamma (ν + 1) * z ^ (-(ν + 1)) * besselK (μ - ν - 1) z := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hKd := differentiableOn_besselK μ
  have hcomp : ∀ (f : ℂ → ℂ), ContinuousOn f U → ∀ z ∈ U,
      ContinuousOn (fun s : ℝ => f (z * s)) (Ioi 1) := fun f hf z hz =>
    hf.comp (by fun_prop) fun s hs => mem_halfPlane_mul hz (one_pos.trans hs)
  have hcont : ∀ z ∈ U, ContinuousOn (sonineK μ ν z) (Ioi 1) := fun z hz =>
    (hcomp _ hKd.continuousOn z hz).mul (continuousOn_sonine_weight μ ν)
  -- domination
  have hdom : ∀ ρ : ℝ, 0 < ρ → ∀ z : ℂ, ρ ≤ z.re → ∀ s ∈ Ioi (1 : ℝ),
      ‖sonineK μ ν z s‖ ≤ ‖sonineK (μ.re : ℂ) (ν.re : ℂ) ρ s‖ := fun ρ hρ z hz s hs => by
    have hs0 : (0 : ℝ) < s := one_pos.trans hs
    have h1 := norm_besselK_le μ (w := z * s) (ρ := ρ * s) (by positivity)
      (by rw [re_mul_ofReal]; gcongr)
    rw [ofReal_mul] at h1
    rw [sonineK, sonineK, norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_ofReal_pos hs0,
      norm_cpow_ofReal_pos hs0, norm_sq_sub_one_cpow ν hs, norm_sq_sub_one_cpow _ hs, ofReal_re,
      sub_re, sub_re, ofReal_re]
    have hp := sq_sub_one_pos hs
    gcongr
  have hν' : -1 < ((ν.re : ℝ) : ℂ).re := by simpa using hν
  have hint : ∀ z ∈ U, IntegrableOn (sonineK μ ν z) (Ioi 1) := fun z hz =>
    Integrable.mono' (integral_besselK_sonine_real hν' _ hz).1.norm
      ((hcont z hz).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hdom _ hz z le_rfl s hs)
  refine ⟨hint z hz, ?_⟩
  have hL : DifferentiableOn ℂ (fun z => ∫ s in Ioi (1 : ℝ), sonineK μ ν z s) U := by
    refine differentiableOn_integral_of_holo (F := fun z (s : ℝ) => sonineK μ ν z s)
      (F' := fun z (s : ℝ) => deriv (besselK μ) (z * s) * s *
        ((s : ℂ) ^ (1 - μ) * ((s : ℂ) ^ 2 - 1) ^ ν))
      (fun z hz => (hcont z hz).aestronglyMeasurable measurableSet_Ioi)
      (fun z hz => (((hcomp _ (hKd.deriv hUo).continuousOn z hz).mul (by fun_prop)).mul
        (continuousOn_sonine_weight μ ν)).aestronglyMeasurable measurableSet_Ioi) ?_
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), z₀.re / 2 ≤ z.re := fun z hz => by
      have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
      rw [mem_closedBall_iff_norm] at hz
      rw [sub_re] at h1; linarith
    refine ⟨z₀.re / 4, by positivity, fun z hz => ?_, _,
      (integral_besselK_sonine_real hν' (μ.re : ℂ) (half_pos hz₀')).1.norm, ?_, ?_⟩
    · have := hre z (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hz)
      change 0 < z.re; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
      have hzU : z * s ∈ U := mem_halfPlane_mul (by linarith [hre z hz]) (one_pos.trans hs)
      have h1 := (hKd.differentiableAt (hUo.mem_nhds hzU)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => z * (s : ℂ)) (s : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (s : ℂ)
      exact (h1.comp z h2).mul_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
      exact hdom _ (half_pos hz₀') z (hre z hz) s hs
  have hR : DifferentiableOn ℂ (fun z => 2 ^ ν * Gamma (ν + 1) * z ^ (-(ν + 1)) *
      besselK (μ - ν - 1) z) U := by
    refine DifferentiableOn.mul (fun z hz => ?_) (differentiableOn_besselK _)
    have : z ∈ slitPlane := by rw [mem_slitPlane_iff]; left; exact hz
    exact ((differentiableAt_id.cpow_const this).const_mul _).differentiableWithinAt
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hUo)
    (hR.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [hU])
    (frequently_real_near_one fun x hx => (integral_besselK_sonine_real hν μ hx).2) hz

/-! ### `H^{(1)}_μ(ζs)`, `ℑζ > 0` -/

/-- `H^{(1)}_μ(ζs)s^{1−μ}(s² − 1)^ν`. -/
noncomputable def sonineH (μ ν ζ : ℂ) (s : ℝ) : ℂ :=
  hankelH1 μ (ζ * s) * ((s : ℂ) ^ (1 - μ) * ((s : ℂ) ^ 2 - 1) ^ ν)

theorem integral_hankelH1_sonine_upper {ν : ℂ} (hν : -1 < ν.re) (μ : ℂ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    IntegrableOn (sonineH μ ν ζ) (Ioi 1) ∧
    ∫ s in Ioi (1 : ℝ), sonineH μ ν ζ s =
      2 ^ ν * Gamma (ν + 1) * ζ ^ (-(ν + 1)) * hankelH1 (μ - ν - 1) ζ := by
  set z := -I * ζ with hz
  have hzre : 0 < z.re := by rw [hz]; simpa using hζ
  have hIz : I * z = ζ := by rw [hz, ← mul_assoc, mul_neg, I_mul_I]; ring
  obtain ⟨h1, h2⟩ := integral_besselK_sonine hν μ hzre
  set P := π * I / 2 * cexp (μ * π * I / 2) with hP
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hP0 : P ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero hπ I_ne_zero) two_ne_zero)
    (Complex.exp_ne_zero _)
  have e1 : ∀ s ∈ Ioi (1 : ℝ), sonineK μ ν z s = P * sonineH μ ν ζ s := fun s hs => by
    rw [sonineK, sonineH, besselK_eq_hankelH1 μ (mem_halfPlane_mul hzre (one_pos.trans hs)),
      ← mul_assoc I z, hIz]; ring
  refine ⟨((h1.congr_fun e1 measurableSet_Ioi).const_mul P⁻¹).congr
    (Eventually.of_forall fun s => inv_mul_cancel_left₀ hP0 _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
    besselK_eq_hankelH1 _ hzre, hIz] at h2
  have e2 : ζ ^ (-(ν + 1)) = cexp (-(ν + 1) * π * I / 2) * z ^ (-(ν + 1)) := by
    have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hzre))
    rw [← hIz, mul_cpow ⟨by rw [arg_I]; linarith, by rw [arg_I]; linarith⟩, I_cpow_eq]
  have e3 : cexp ((μ - ν - 1) * π * I / 2) =
      cexp (μ * π * I / 2) * cexp (-(ν + 1) * π * I / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← inv_mul_cancel_left₀ hP0 (∫ s in Ioi (1 : ℝ), _), h2, e2, e3, hP]
  have hE := Complex.exp_ne_zero (μ * π * I / 2)
  have hI := I_ne_zero
  field_simp

/-! ### Uniform decay near the positive axis -/

/-- The ray `x(1 + iε)`. -/
noncomputable def sonineRay (x ε : ℝ) : ℂ := x * (1 + ε * I)

theorem sonineRay_re (x ε : ℝ) : (sonineRay x ε).re = x := by
  rw [sonineRay, re_ofReal_mul]; simp

theorem sonineRay_im (x ε : ℝ) : (sonineRay x ε).im = x * ε := by
  rw [sonineRay, im_ofReal_mul]; simp

theorem sonineRay_mul_mem {x ε s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    sonineRay x ε * s ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; rw [re_mul_ofReal, sonineRay_re]; positivity

theorem continuousOn_hankelH1_slitPlane (μ : ℂ) : ContinuousOn (hankelH1 μ) slitPlane :=
  fun _z hz => ((funext fun z => cylinderC_hankelH1 μ z : hankelH1 μ = cylinderC 1 I μ) ▸
    hasDerivAt_cylinderC 1 I μ hz).continuousAt.continuousWithinAt

/-- `‖H^{(1)}_μ(x(1 + iε)s)‖ ≤ Cs^{−1/2}` for `s ≥ 1`, uniformly for `0 ≤ ε ≤ 1`. -/
theorem exists_norm_hankelH1_ray_le (μ : ℂ) {x : ℝ} (hx : 0 < x) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 1 ≤ s →
      ‖hankelH1 μ (sonineRay x ε * s)‖ ≤ C * s ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_5 μ (δ := π / 2) (by positivity) le_rfl 0
  set S := max 1 (Real.exp R / x) with hS
  have hS1 : 1 ≤ S := le_max_left _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (1 : ℝ)) (b := S)) |>.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => hankelH1 μ (sonineRay x p.1 * p.2))
    ((continuousOn_hankelH1_slitPlane μ).comp (by unfold sonineRay; fun_prop)
      fun p hp => sonineRay_mul_mem hx (one_pos.trans_le hp.2.1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 1) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hS1⟩⟩)
  set K := √(2 / π) * x ^ (-(1 / 2) : ℝ) * Real.exp (π / 2 * |μ.im|) * |C| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨M * S ^ (1 / 2 : ℝ) + K, by positivity, fun ε hε s hs => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hsp : 0 < s ^ (-(1 / 2) : ℝ) := by positivity
  rcases le_or_gt s S with hsS | hsS
  · have h1 : 1 ≤ S ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      gcongr
    calc _ ≤ M := hM (ε, s) ⟨hε, ⟨hs, hsS⟩⟩
      _ ≤ M * (S ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ)) := le_mul_of_one_le_right hM0 h1
      _ ≤ _ := by nlinarith [mul_nonneg hK0 hsp.le]
  · set ζ := sonineRay x ε * s with hζ
    have hζm := sonineRay_mul_mem (ε := ε) hx hs0
    have hζ0 : ζ ≠ 0 := slitPlane_ne_zero hζm
    have hζre : ζ.re = x * s := by rw [hζ, re_mul_ofReal, sonineRay_re]
    have hζim : 0 ≤ ζ.im := by
      rw [hζ, im_mul_ofReal, sonineRay_im]; have := hε.1; positivity
    have hn : x * s ≤ ‖ζ‖ := by rw [← hζre]; exact re_le_norm ζ
    have hR : Real.exp R ≤ ‖ζ‖ := by
      have h1 : Real.exp R / x < s := (le_max_right _ _).trans_lt hsS
      rw [div_lt_iff₀ hx] at h1; linarith
    have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (by rw [hζre]; positivity : 0 ≤ ζ.re))
    obtain ⟨ρ, hρ1, hρ2⟩ := h (Complex.log ζ) (by rw [log_im]; linarith)
      (by rw [log_im]; linarith [Real.pi_pos]) (by
        rw [log_re, Real.le_log_iff_exp_le (norm_pos_iff.2 hζ0)]; exact hR)
    rw [hankelH1L_log μ hζ0, Complex.exp_log hζ0] at hρ2
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, neg_zero,
      Real.exp_zero, mul_one] at hρ1 hρ2
    have b1 : ‖cexp (-(Complex.log ζ / 2))‖ ≤ x ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) := by
      rw [norm_exp, ← Real.mul_rpow hx.le hs0.le]
      have : (-(Complex.log ζ / 2)).re = Real.log ‖ζ‖ * (-(1 / 2)) := by
        rw [show -(Complex.log ζ / 2) = ((-(1 / 2) : ℝ) : ℂ) * Complex.log ζ by push_cast; ring,
          re_ofReal_mul, log_re]; ring
      rw [this, ← Real.rpow_def_of_pos (norm_pos_iff.2 hζ0)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hn (by norm_num)
    have b2 : ‖cexp (I * hankelOmega μ ζ)‖ ≤ Real.exp (π / 2 * |μ.im|) := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 ?_
      have : (I * hankelOmega μ ζ).re = -ζ.im + μ.im * π / 2 := by
        simp [hankelOmega, mul_re]; ring
      rw [this]
      nlinarith [le_abs_self μ.im, Real.pi_pos]
    rw [hρ2, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ √(2 / π) * (x ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) * Real.exp (π / 2 * |μ.im|) *
          |C| := by gcongr; exact hρ1.trans (le_abs_self C)
      _ = K * s ^ (-(1 / 2) : ℝ) := by rw [hK]; ring
      _ ≤ _ := by
          have : 0 ≤ M * S ^ (1 / 2 : ℝ) := by positivity
          nlinarith [mul_nonneg this hsp.le]

/-! ### Integration by parts on `(2, ∞)` -/

/-- `(s^{−2μ}(s² − 1)^ν)′`. -/
noncomputable def sonineWD (μ ν : ℂ) (s : ℝ) : ℂ :=
  -(2 * μ) * (s : ℂ) ^ (-(2 * μ) - 1) * ((s : ℂ) ^ 2 - 1) ^ ν +
    (s : ℂ) ^ (-(2 * μ)) * (ν * ((s : ℂ) ^ 2 - 1) ^ (ν - 1) * (2 * s))

theorem hasDerivAt_sonineW (μ ν : ℂ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ (-(2 * μ)) * ((s : ℂ) ^ 2 - 1) ^ ν) (sonineWD μ ν s) s := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2 - 1) (2 * (s : ℂ)) (s : ℂ) := by
    simpa using (hasDerivAt_pow 2 (s : ℂ)).sub_const 1
  have hsl : (s : ℂ) ^ 2 - 1 ∈ slitPlane := by
    rw [show (s : ℂ) ^ 2 - 1 = ((s ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.2 (sq_sub_one_pos hs)
  exact (hasDerivAt_cpow_ofReal (-(2 * μ)) (one_pos.trans hs)).mul
    (h1.cpow_const (c := ν) hsl).comp_ofReal

theorem sq_sub_one_rpow_le (r : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    (s ^ 2 - 1) ^ r ≤ (1 + 2 ^ (-r)) * s ^ (2 * r) := by
  have hs0 : 0 < s := two_pos.trans_le hs
  have hp : 0 < s ^ 2 - 1 := sq_sub_one_pos (by linarith)
  have p1 : 0 < s ^ (2 * r) := by positivity
  have p2 : 0 < (2 : ℝ) ^ (-r) := by positivity
  have e : (s ^ 2) ^ r = s ^ (2 * r) := by rw [← Real.rpow_two, ← Real.rpow_mul hs0.le]
  rcases le_total 0 r with h | h
  · have := Real.rpow_le_rpow hp.le (by linarith : s ^ 2 - 1 ≤ s ^ 2) h
    rw [e] at this; nlinarith
  · have := Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith : s ^ 2 * 2⁻¹ ≤ s ^ 2 - 1) h
    rw [Real.mul_rpow (by positivity) (by norm_num), e, Real.inv_rpow two_pos.le,
      ← Real.rpow_neg two_pos.le] at this
    nlinarith

theorem exists_norm_sonineWD_le (μ ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
    ‖sonineWD μ ν s‖ ≤ C * s ^ (-(2 * μ.re) + 2 * ν.re - 1) := by
  refine ⟨‖2 * μ‖ * (1 + 2 ^ (-ν.re)) + ‖ν‖ * (1 + 2 ^ (-(ν.re - 1))) * 2, by positivity,
    fun s hs => ?_⟩
  have hs0 : 0 < s := two_pos.trans_le hs
  have hs1 : 1 < s := by linarith
  have h1 := sq_sub_one_rpow_le ν.re hs
  have h2 := sq_sub_one_rpow_le (ν.re - 1) hs
  have hp := sq_sub_one_pos hs1
  have e1 : s ^ (-(2 * μ.re) + 2 * ν.re - 1) = s ^ (-(2 * μ.re) - 1) * s ^ (2 * ν.re) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  have e2 : s ^ (-(2 * μ.re) + 2 * ν.re - 1) =
      s ^ (-(2 * μ.re)) * s ^ (2 * (ν.re - 1)) * s := by
    rw [← Real.rpow_add hs0, ← Real.rpow_add_one hs0.ne']; congr 1; ring
  have r1 : (-(2 * μ) - 1).re = -(2 * μ.re) - 1 := by simp
  have r2 : (-(2 * μ)).re = -(2 * μ.re) := by simp
  rw [sonineWD]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg]
  rw [norm_cpow_ofReal_pos hs0, norm_cpow_ofReal_pos hs0, norm_sq_sub_one_cpow ν hs1,
    norm_sq_sub_one_cpow (ν - 1) hs1, r1, r2, sub_re, one_re, norm_real, Real.norm_of_nonneg hs0.le,
    add_mul]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [n2]
  refine add_le_add ?_ ?_
  · rw [e1]
    calc _ ≤ 2 * ‖μ‖ * s ^ (-(2 * μ.re) - 1) * ((1 + 2 ^ (-ν.re)) * s ^ (2 * ν.re)) := by gcongr
      _ = _ := by ring
  · rw [e2]
    calc _ ≤ s ^ (-(2 * μ.re)) * (‖ν‖ * ((1 + 2 ^ (-(ν.re - 1))) * s ^ (2 * (ν.re - 1))) *
          (2 * s)) := by gcongr
      _ = _ := by ring

theorem continuousOn_sonineWD (μ ν : ℂ) : ContinuousOn (sonineWD μ ν) (Ioi 1) := by
  have c1 : ∀ e : ℂ, ContinuousOn (fun s : ℝ => (s : ℂ) ^ e) (Ioi 1) := fun e s hs =>
    (hasDerivAt_cpow_ofReal e (one_pos.trans hs)).continuousAt.continuousWithinAt
  have c2 : ∀ e : ℂ, ContinuousOn (fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ e) (Ioi 1) := fun e s hs =>
    (continuousAt_sq_sub_one_cpow e hs).continuousWithinAt
  exact ((continuousOn_const.mul (c1 _)).mul (c2 _)).add
    ((c1 _).mul ((continuousOn_const.mul (c2 _)).mul (by fun_prop)))

/-- The tail integrand `s^{μ+1}H^{(1)}_{μ+1}(ζs)(s^{−2μ}(s² − 1)^ν)′`. -/
noncomputable def sonineTail (μ ν ζ : ℂ) (s : ℝ) : ℂ :=
  (s : ℂ) ^ (μ + 1) * hankelH1 (μ + 1) (ζ * s) * sonineWD μ ν s

/-- The value of `∫₁^∞ H^{(1)}_μ(ζs)s^{1−μ}(s² − 1)^νds`, after one integration by parts on
`(2, ∞)`. -/
noncomputable def sonineValue (μ ν ζ : ℂ) : ℂ :=
  (∫ s in Ioc (1 : ℝ) 2, sonineH μ ν ζ s) -
    ζ⁻¹ * (2 ^ (μ + 1) * hankelH1 (μ + 1) (ζ * (2 : ℝ)) * (2 ^ (-(2 * μ)) * (2 ^ 2 - 1) ^ ν)) -
      ζ⁻¹ * ∫ s in Ioi (2 : ℝ), sonineTail μ ν ζ s

theorem continuousOn_hankelH1_ray (μ : ℂ) {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    ContinuousOn (fun s : ℝ => hankelH1 μ (sonineRay x ε * s)) (Ioi 0) :=
  (continuousOn_hankelH1_slitPlane μ).comp (by fun_prop) fun _ hs => sonineRay_mul_mem hx hs

theorem continuousOn_sonineTail (μ ν : ℂ) {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    ContinuousOn (sonineTail μ ν (sonineRay x ε)) (Ioi 1) :=
  ((show ContinuousOn (fun s : ℝ => (s : ℂ) ^ (μ + 1)) (Ioi 1) from fun _s hs =>
    (hasDerivAt_cpow_ofReal (μ + 1) (one_pos.trans hs)).continuousAt.continuousWithinAt).mul
      ((continuousOn_hankelH1_ray (μ + 1) hx ε).mono (Ioi_subset_Ioi zero_le_one))).mul
        (continuousOn_sonineWD μ ν)

theorem exists_sonineTail_dom {μ ν : ℂ} (hμ : 2 * ν.re + 1 / 2 < μ.re) {x : ℝ} (hx : 0 < x) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 2) ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioi (2 : ℝ),
      ‖sonineTail μ ν (sonineRay x ε) s‖ ≤ g s := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hankelH1_ray_le (μ + 1) hx
  obtain ⟨D, hD0, hD⟩ := exists_norm_sonineWD_le μ ν
  refine ⟨fun s => C * D * s ^ (2 * ν.re - μ.re - 1 / 2),
    (integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul _, fun ε hε s hs => ?_⟩
  have hs2 : (2 : ℝ) < s := hs
  have hs0 : 0 < s := two_pos.trans hs2
  have e : s ^ (2 * ν.re - μ.re - 1 / 2) = s ^ (μ.re + 1) * s ^ (-(1 / 2) : ℝ) *
      s ^ (-(2 * μ.re) + 2 * ν.re - 1) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
  rw [sonineTail, norm_mul, norm_mul, norm_cpow_ofReal_pos hs0, add_re, one_re]
  simp only
  rw [e]
  calc _ ≤ s ^ (μ.re + 1) * (C * s ^ (-(1 / 2) : ℝ)) *
        (D * s ^ (-(2 * μ.re) + 2 * ν.re - 1)) := by
        gcongr
        · exact hC ε hε s (by linarith)
        · exact hD s hs2.le
    _ = _ := by ring

/-- `sonineH` near `s = 1`. -/
theorem exists_sonineH_dom {ν : ℂ} (hν : -1 < ν.re) (μ : ℂ) {x : ℝ} (hx : 0 < x) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 1 2) ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (1 : ℝ) 2,
      ‖sonineH μ ν (sonineRay x ε) s‖ ≤ g s := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hankelH1_ray_le μ hx
  -- integrability of the weight, from the Gaussian integral
  have h1 := ((integrableOn_sq_sub_one_gauss hν one_pos).mono_set
    (Ioc_subset_Ioi_self : Ioc (1 : ℝ) 2 ⊆ Ioi 1)).norm
  set B := (1 + 2 ^ (-μ.re)) * Real.exp 4 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨_, h1.const_mul (C * B), fun ε hε s hs => ?_⟩
  have hs0 : 0 < s := one_pos.trans hs.1
  have hp := sq_sub_one_pos hs.1
  have h2 : ‖hankelH1 μ (sonineRay x ε * s)‖ ≤ C := by
    refine (hC ε hε s hs.1.le).trans (mul_le_of_le_one_right hC0 ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos hs.1.le (by norm_num)
  have h3 : s ^ (1 - μ.re) ≤ s * (1 + 2 ^ (-μ.re)) := by
    rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_one]
    gcongr
    have p : 0 < (2 : ℝ) ^ (-μ.re) := by positivity
    rcases le_total 0 (-μ.re) with h | h
    · linarith [Real.rpow_le_rpow hs0.le hs.2 h]
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos hs.1.le h]
  have h4 : 1 ≤ Real.exp 4 * Real.exp (-(1 * s ^ 2)) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hs.1, hs.2])
  have e1 : ‖cexp (-(((1 : ℝ) : ℂ) * (s : ℂ) ^ 2))‖ = Real.exp (-(1 * s ^ 2)) := by
    rw [norm_exp, ← ofReal_pow, ← ofReal_mul, ← ofReal_neg, ofReal_re]
  rw [sonineH, norm_mul, norm_mul, norm_mul, norm_mul, e1, norm_cpow_ofReal_pos hs0,
    norm_sq_sub_one_cpow ν hs.1, sub_re, one_re, norm_real, Real.norm_of_nonneg hs0.le]
  calc _ ≤ C * ((s * (1 + 2 ^ (-μ.re))) * (s ^ 2 - 1) ^ ν.re) * 1 := by
        rw [mul_one]; gcongr
    _ ≤ C * ((s * (1 + 2 ^ (-μ.re))) * (s ^ 2 - 1) ^ ν.re) *
          (Real.exp 4 * Real.exp (-(1 * s ^ 2))) := by gcongr
    _ = _ := by rw [hB]; ring

theorem continuousOn_sonineH_ray (μ ν : ℂ) {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    ContinuousOn (sonineH μ ν (sonineRay x ε)) (Ioi 1) :=
  ((continuousOn_hankelH1_ray μ hx ε).mono (Ioi_subset_Ioi zero_le_one)).mul
    (continuousOn_sonine_weight μ ν)

theorem sonineRay_ne_zero {x : ℝ} (hx : 0 < x) (ε : ℝ) : sonineRay x ε ≠ 0 := by
  intro e; have := congrArg re e; rw [sonineRay_re, zero_re] at this; exact hx.ne' this

/-- `∫₁^R H^{(1)}_μ(ζs)s^{1−μ}(s² − 1)^νds → sonineValue`, for `ζ = x(1 + iε)`, `0 ≤ ε ≤ 1`. -/
theorem tendsto_integral_sonineH {μ ν : ℂ} (hν : -1 < ν.re) (hμ : 2 * ν.re + 1 / 2 < μ.re) {x : ℝ}
    (hx : 0 < x) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun R : ℝ => ∫ s in (1 : ℝ)..R, sonineH μ ν (sonineRay x ε) s) atTop
      (𝓝 (sonineValue μ ν (sonineRay x ε))) := by
  set ζ := sonineRay x ε with hζ
  have hζ0 : ζ ≠ 0 := sonineRay_ne_zero hx ε
  obtain ⟨g, hg, hgb⟩ := exists_sonineTail_dom hμ hx
  obtain ⟨g1, hg1, hgb1⟩ := exists_sonineH_dom hν μ hx
  have hT : IntegrableOn (sonineTail μ ν ζ) (Ioi 2) := Integrable.mono' hg
    (((continuousOn_sonineTail μ ν hx ε).mono
      (Ioi_subset_Ioi one_le_two)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hgb ε hε s hs)
  have hH : IntegrableOn (sonineH μ ν ζ) (Ioc 1 2) := Integrable.mono' hg1
    (((continuousOn_sonineH_ray μ ν hx ε).mono
      Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hgb1 ε hε s hs)
  set G : ℝ → ℂ := fun s => (s : ℂ) ^ (μ + 1) * hankelH1 (μ + 1) (ζ * s) *
    ((s : ℂ) ^ (-(2 * μ)) * ((s : ℂ) ^ 2 - 1) ^ ν) with hG
  -- the boundary term at infinity
  have hbd : Tendsto G atTop (𝓝 0) := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_hankelH1_ray_le (μ + 1) hx
    refine squeeze_zero_norm' (a := fun s : ℝ => C * (1 + 2 ^ (-ν.re)) *
      s ^ (-(μ.re - 2 * ν.re - 1 / 2))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with s hs
      have hs0 : 0 < s := two_pos.trans_le hs
      have r2 : (-(2 * μ)).re = -(2 * μ.re) := by simp
      have e : s ^ (-(μ.re - 2 * ν.re - 1 / 2)) = s ^ (μ.re + 1) * s ^ (-(1 / 2) : ℝ) *
          (s ^ (-(2 * μ.re)) * s ^ (2 * ν.re)) := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
      simp only [hG]
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_ofReal_pos hs0, norm_cpow_ofReal_pos hs0,
        norm_sq_sub_one_cpow ν (by linarith), r2, add_re, one_re, e]
      have hp := sq_sub_one_pos (by linarith : 1 < s)
      calc _ ≤ s ^ (μ.re + 1) * (C * s ^ (-(1 / 2) : ℝ)) *
            (s ^ (-(2 * μ.re)) * ((1 + 2 ^ (-ν.re)) * s ^ (2 * ν.re))) := by
            gcongr
            · exact hC ε hε s (by linarith)
            · exact sq_sub_one_rpow_le ν.re hs
        _ = _ := by ring
    · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < μ.re - 2 * ν.re - 1 / 2)).const_mul
        (C * (1 + 2 ^ (-ν.re)))
  -- by parts on `(2, R)`
  have hparts : ∀ R : ℝ, 2 ≤ R → ∫ s in (2 : ℝ)..R, sonineH μ ν ζ s =
      ζ⁻¹ * (G R - G 2) - ζ⁻¹ * ∫ s in (2 : ℝ)..R, sonineTail μ ν ζ s := by
    intro R hR
    have hpos : ∀ s ∈ uIcc 2 R, 1 < s := fun s hs => by
      rw [uIcc_of_le hR] at hs; linarith [hs.1]
    have hd : ∀ s ∈ uIcc 2 R, HasDerivAt G (ζ * sonineH μ ν ζ s + sonineTail μ ν ζ s) s := by
      intro s hs
      have hs1 := hpos s hs
      have hs0 : 0 < s := one_pos.trans hs1
      have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
      have hm := sonineRay_mul_mem (ε := ε) hx hs0
      have h1 := (hasDerivAt_cylinderC_mul_sub 1 I (μ + 1) ζ (z := (s : ℂ)) hm).comp_ofReal
      simp only [← cylinderC_hankelH1] at h1
      refine (((hasDerivAt_cpow_ofReal (μ + 1) hs0).mul h1).mul
        (hasDerivAt_sonineW μ ν hs1)).congr_deriv ?_
      simp only [Pi.mul_apply]
      rw [sonineTail, sonineH, add_sub_cancel_right,
        show (s : ℂ) ^ (1 - μ) = (s : ℂ) ^ (μ + 1) * (s : ℂ) ^ (-(2 * μ)) by
          rw [← cpow_add _ _ hsc]; congr 1; ring, cpow_add μ 1 hsc, cpow_one]
      field_simp
      ring
    have hsub : uIcc 2 R ⊆ Ioi 1 := fun s hs => hpos s hs
    have i1 : IntervalIntegrable (fun s => ζ * sonineH μ ν ζ s) volume 2 R :=
      (((continuousOn_sonineH_ray μ ν hx ε).mono hsub).intervalIntegrable).const_mul ζ
    have i2 : IntervalIntegrable (sonineTail μ ν ζ) volume 2 R :=
      ((continuousOn_sonineTail μ ν hx ε).mono hsub).intervalIntegrable
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul] at this
    rw [← this]; field_simp; ring
  have hlim := ((((hbd.sub_const (G 2)).const_mul ζ⁻¹).sub
    ((intervalIntegral_tendsto_integral_Ioi 2 hT tendsto_id).const_mul ζ⁻¹))).const_add
      (∫ s in Ioc (1 : ℝ) 2, sonineH μ ν ζ s)
  have hval : (∫ s in Ioc (1 : ℝ) 2, sonineH μ ν ζ s) + (ζ⁻¹ * (0 - G 2) -
      ζ⁻¹ * ∫ s in Ioi (2 : ℝ), sonineTail μ ν ζ s) = sonineValue μ ν ζ := by
    rw [sonineValue]; simp only [hG]; push_cast; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  have i1 : IntervalIntegrable (sonineH μ ν ζ) volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).2 hH
  have i2 : IntervalIntegrable (sonineH μ ν ζ) volume 2 R :=
    ((continuousOn_sonineH_ray μ ν hx ε).mono fun s hs => by
      rw [uIcc_of_le hR] at hs; exact lt_of_lt_of_le one_lt_two hs.1).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_of_le one_le_two, hparts R hR]
  simp only [id]

/-! ### Boundary values -/

theorem continuous_sonineRay (x : ℝ) : Continuous (sonineRay x) := by
  unfold sonineRay; fun_prop

theorem sonineRay_zero (x : ℝ) : sonineRay x 0 = x := by simp [sonineRay]

/-- `∫₁^R H^{(1)}_μ(xs)s^{1−μ}(s² − 1)^νds → 2^νΓ(ν + 1)x^{−ν−1}H^{(1)}_{μ−ν−1}(x)`. -/
theorem tendsto_integral_hankelH1_sonine {μ ν : ℂ} (hν : -1 < ν.re)
    (hμ : 2 * ν.re + 1 / 2 < μ.re) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ s in (1 : ℝ)..R, sonineH μ ν x s) atTop
      (𝓝 (2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * hankelH1 (μ - ν - 1) x)) := by
  have h0 := tendsto_integral_sonineH hν hμ hx (ε := 0) ⟨le_rfl, zero_le_one⟩
  rw [sonineRay_zero] at h0
  suffices hv : sonineValue μ ν x =
      2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * hankelH1 (μ - ν - 1) x by rwa [hv] at h0
  -- equality for `ε > 0`
  have heq : ∀ ε ∈ Ioo (0 : ℝ) 1, sonineValue μ ν (sonineRay x ε) = 2 ^ ν * Gamma (ν + 1) *
      sonineRay x ε ^ (-(ν + 1)) * hankelH1 (μ - ν - 1) (sonineRay x ε) := fun ε hε => by
    have him : 0 < (sonineRay x ε).im := by rw [sonineRay_im]; exact mul_pos hx hε.1
    obtain ⟨g1, g2⟩ := integral_hankelH1_sonine_upper hν μ him
    rw [← g2]
    exact tendsto_nhds_unique (tendsto_integral_sonineH hν hμ hx ⟨hε.1.le, hε.2.le⟩)
      (intervalIntegral_tendsto_integral_Ioi 1 g1 tendsto_id)
  have hray : Tendsto (sonineRay x) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have := ((continuous_sonineRay x).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [sonineRay_zero] at this
  have hxs : ∀ s : ℝ, 0 < s → (x : ℂ) * s ∈ slitPlane := fun s hs => by
    have := sonineRay_mul_mem (ε := 0) hx hs; rwa [sonineRay_zero] at this
  have hxm : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have hHc : ∀ (e : ℂ) (s : ℝ), 0 < s → Tendsto (fun ε => hankelH1 e (sonineRay x ε * s)) (𝓝[>] 0)
      (𝓝 (hankelH1 e (x * s))) := fun e s hs =>
    ((continuousOn_hankelH1_slitPlane e).continuousAt
      (isOpen_slitPlane.mem_nhds (hxs s hs))).tendsto.comp (hray.mul_const _)
  have hIcc : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using ⟨hε.1.le, hε.2.le⟩
  -- the left side
  have hL : Tendsto (fun ε => sonineValue μ ν (sonineRay x ε)) (𝓝[>] 0) (𝓝 (sonineValue μ ν x)) := by
    obtain ⟨g, hg, hgb⟩ := exists_sonineTail_dom hμ hx
    obtain ⟨g1, hg1, hgb1⟩ := exists_sonineH_dom hν μ hx
    have t1 : Tendsto (fun ε => ∫ s in Ioc (1 : ℝ) 2, sonineH μ ν (sonineRay x ε) s) (𝓝[>] 0)
        (𝓝 (∫ s in Ioc (1 : ℝ) 2, sonineH μ ν x s)) := by
      refine tendsto_integral_filter_of_dominated_convergence g1
        (Eventually.of_forall fun ε => ((continuousOn_sonineH_ray μ ν hx ε).mono
          Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_ hg1 ?_
      · filter_upwards [hIcc] with ε hε
        exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hgb1 ε hε s hs
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hHc μ s (one_pos.trans hs.1)).mul_const _
    have t2 : Tendsto (fun ε => ∫ s in Ioi (2 : ℝ), sonineTail μ ν (sonineRay x ε) s) (𝓝[>] 0)
        (𝓝 (∫ s in Ioi (2 : ℝ), sonineTail μ ν x s)) := by
      refine tendsto_integral_filter_of_dominated_convergence g
        (Eventually.of_forall fun ε => ((continuousOn_sonineTail μ ν hx ε).mono
          (Ioi_subset_Ioi one_le_two)).aestronglyMeasurable measurableSet_Ioi) ?_ hg ?_
      · filter_upwards [hIcc] with ε hε
        exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hgb ε hε s hs
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact ((hHc (μ + 1) s (two_pos.trans hs)).const_mul _).mul_const _
    have t3 := hHc (μ + 1) 2 two_pos
    have t4 := hray.inv₀ (slitPlane_ne_zero hxm)
    exact (t1.sub (t4.mul ((t3.const_mul _).mul_const _))).sub (t4.mul t2)
  -- the right side
  have hR : Tendsto (fun ε => 2 ^ ν * Gamma (ν + 1) * sonineRay x ε ^ (-(ν + 1)) *
      hankelH1 (μ - ν - 1) (sonineRay x ε)) (𝓝[>] 0)
      (𝓝 (2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * hankelH1 (μ - ν - 1) x)) := by
    have t5 : ContinuousAt (fun z : ℂ => z ^ (-(ν + 1))) (x : ℂ) :=
      continuousAt_id.cpow continuousAt_const hxm
    exact ((t5.tendsto.comp hray).const_mul _).mul
      (((continuousOn_hankelH1_slitPlane _).continuousAt
        (isOpen_slitPlane.mem_nhds hxm)).tendsto.comp hray)
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using (heq ε hε).symm

theorem arg_ofReal_pos_ne_pi {x : ℝ} (hx : 0 < x) : (x : ℂ).arg ≠ π := by
  rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne

theorem conj_ofReal_cpow {x : ℝ} (hx : 0 < x) (e : ℂ) : conj ((x : ℂ) ^ conj e) = (x : ℂ) ^ e := by
  rw [cpow_conj _ _ (arg_ofReal_pos_ne_pi hx), conj_conj, conj_ofReal]

theorem conj_hankelH1_ofReal {x : ℝ} (hx : 0 < x) (e : ℂ) :
    conj (hankelH1 (conj e) (x : ℂ)) = hankelH2 e x := by
  have h := hankelH1_conj_general e (arg_ofReal_pos_ne_pi hx) (ofReal_ne_zero.2 hx.ne')
  rw [conj_ofReal] at h
  rw [h, conj_conj]

/-- `∫₁^R J_μ(xs)s^{1−μ}(s² − 1)^νds → 2^νΓ(ν + 1)x^{−ν−1}J_{μ−ν−1}(x)`. -/
theorem tendsto_integral_besselJ_sonine {μ ν : ℂ} (hν : -1 < ν.re)
    (hμ : 2 * ν.re + 1 / 2 < μ.re) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ s in (1 : ℝ)..R,
        besselJ μ (x * s) * ((s : ℂ) ^ (1 - μ) * ((s : ℂ) ^ 2 - 1) ^ ν)) atTop
      (𝓝 (2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * besselJ (μ - ν - 1) x)) := by
  have h1 := tendsto_integral_hankelH1_sonine hν hμ hx
  have h2 := (Complex.continuous_conj.tendsto _).comp
    (tendsto_integral_hankelH1_sonine (μ := conj μ) (ν := conj ν) (by simpa using hν)
      (by simpa using hμ) hx)
  have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
  have hv : (1 / 2 : ℂ) * (2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * hankelH1 (μ - ν - 1) x +
      conj (2 ^ conj ν * Gamma (conj ν + 1) * (x : ℂ) ^ (-(conj ν + 1)) *
        hankelH1 (conj μ - conj ν - 1) x)) =
      2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1)) * besselJ (μ - ν - 1) x := by
    have e1 : conj ((2 : ℂ) ^ conj ν) = 2 ^ ν := by
      have := conj_ofReal_cpow two_pos ν; simpa using this
    rw [map_mul, map_mul, map_mul, e1, show conj ν + 1 = conj (ν + 1) by simp, Gamma_conj, conj_conj,
      show -conj (ν + 1) = conj (-(ν + 1)) by simp, conj_ofReal_cpow hx,
      show conj μ - conj ν - 1 = conj (μ - ν - 1) by simp, conj_hankelH1_ofReal hx, dlmf_10_4_4_J]
    ring
  rw [hv] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  -- integrability on `[1, R]`
  have hint : ∀ μ ν : ℂ, -1 < ν.re → IntegrableOn (sonineH μ ν x) (Ioc 1 R) := fun μ ν hν => by
    obtain ⟨g1, hg1, hgb1⟩ := exists_sonineH_dom hν μ hx
    have hc := continuousOn_sonineH_ray μ ν hx 0
    rw [sonineRay_zero] at hc
    have a1 : IntegrableOn (sonineH μ ν x) (Ioc 1 2) := Integrable.mono' hg1
      ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
        have := hgb1 0 ⟨le_rfl, zero_le_one⟩ s hs; rwa [sonineRay_zero] at this)
    have a2 : IntegrableOn (sonineH μ ν x) (Icc 2 (max 2 R)) :=
      (hc.mono fun s (hs : s ∈ Icc 2 (max 2 R)) => lt_of_lt_of_le one_lt_two hs.1).integrableOn_compact isCompact_Icc
    refine (a1.union a2).mono_set fun s hs => ?_
    rcases le_total s 2 with h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨h, hs.2.trans (le_max_right _ _)⟩
  have hν' : -1 < (conj ν).re := by simpa using hν
  have hconj : IntegrableOn (fun s => conj (sonineH (conj μ) (conj ν) x s)) (Ioc 1 R) :=
    Integrable.mono (hint (conj μ) (conj ν) hν')
      (Complex.continuous_conj.comp_aestronglyMeasurable (hint (conj μ) (conj ν) hν').1)
      (Eventually.of_forall fun s => (norm_conj _).le)
  simp only [Function.comp]
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le hR, ← integral_conj,
    ← integral_add (hint μ ν hν) hconj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs0 : 0 < s := one_pos.trans hs.1
  have e2 : conj (((s : ℂ) ^ 2 - 1) ^ conj ν) = ((s : ℂ) ^ 2 - 1) ^ ν := by
    rw [show (s : ℂ) ^ 2 - 1 = ((s ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
      conj_ofReal_cpow (sq_sub_one_pos hs.1)]
  have e3 : conj (sonineH (conj μ) (conj ν) x s) =
      hankelH2 μ (x * s) * ((s : ℂ) ^ (1 - μ) * ((s : ℂ) ^ 2 - 1) ^ ν) := by
    rw [sonineH, map_mul, map_mul, e2, show 1 - conj μ = conj (1 - μ) by simp,
      conj_ofReal_cpow hs0, ← ofReal_mul, conj_hankelH1_ofReal (mul_pos hx hs0)]
  change 1 / 2 * (sonineH μ ν x s + conj (sonineH (conj μ) (conj ν) x s)) = _
  rw [e3, sonineH, dlmf_10_4_4_J]; ring

/-! ### DLMF 10.22.48 -/

theorem tendsto_real_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]

/-- **DLMF 10.22.48**: for `x > 0`, `ℜν > −1`, `ℜμ > 2ℜν + ½`,
`∫₀^∞ J_μ(x cosh φ)(cosh φ)^{1−μ}(sinh φ)^{2ν+1}dφ = 2^νΓ(ν + 1)x^{−ν−1}J_{μ−ν−1}(x)`
(the limit of `∫₀^Φ`). -/
theorem dlmf_10_22_48 {μ ν : ℂ} {x : ℝ} (hx : 0 < x) (hν : -1 < ν.re)
    (hμ : 2 * ν.re + 1 / 2 < μ.re) :
    Tendsto (fun Φ : ℝ => ∫ φ in (0 : ℝ)..Φ, besselJ μ (x * Real.cosh φ) *
        ((Real.cosh φ : ℝ) : ℂ) ^ (1 - μ) * ((Real.sinh φ : ℝ) : ℂ) ^ (2 * ν + 1)) atTop
      (𝓝 (2 ^ ν * Gamma (ν + 1) * (x : ℂ) ^ (-ν - 1) * besselJ (μ - ν - 1) x)) := by
  have h := (tendsto_integral_besselJ_sonine hν hμ hx).comp tendsto_real_cosh_atTop
  rw [show -(ν + 1) = -ν - 1 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Φ hΦ
  have hcΦ : 1 < Real.cosh Φ := Real.one_lt_cosh.2 hΦ.ne'
  have himg : Real.cosh '' Ioo 0 Φ = Ioo 1 (Real.cosh Φ) := by
    ext s
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨Real.one_lt_cosh.2 hφ.1.ne', Real.cosh_strictMonoOn (mem_Ici.2 hφ.1.le)
        (mem_Ici.2 hΦ.le) hφ.2⟩
    · intro hs
      have := intermediate_value_Ioo hΦ.le (f := Real.cosh) Real.continuous_cosh.continuousOn
      rw [Real.cosh_zero] at this
      exact this hs
  simp only [Function.comp]
  rw [intervalIntegral.integral_of_le hcΦ.le, intervalIntegral.integral_of_le hΦ.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun φ _ => (Real.hasDerivAt_cosh φ).hasDerivWithinAt)
      (Real.cosh_strictMonoOn.injOn.mono fun φ hφ => mem_Ici.2 hφ.1.le)]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hsh : 0 < Real.sinh φ := Real.sinh_pos_iff.2 hφ.1
  have hshc : ((Real.sinh φ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsh.ne'
  have e1 : ((Real.cosh φ : ℝ) : ℂ) ^ 2 - 1 = ((Real.sinh φ : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← ofReal_pow, Real.cosh_sq]; push_cast; ring
  rw [abs_of_pos hsh, real_smul, e1, sq_cpow (by rw [ofReal_re]; exact hsh), cpow_add _ _ hshc, cpow_one]
  ring

end Azurite.DLMF
