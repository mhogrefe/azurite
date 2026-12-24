/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section25K
public import Azurite.Texts.DLMF.Chapter10.Section9Sommerfeld
public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter5.Section12Holo

@[expose] public section

/-!
# Integral representations of `K_ν` (used for 10.22.46–10.22.48)

* `besselK_eq_hankelH1` (**10.27.8**): `K_ν(z) = ½πi e^{½νπi}H^{(1)}_ν(iz)`, `ℜz > 0`;
* `besselK_eq_integral` (**10.32.9**): `K_ν(z) = ½∫_ℝ e^{−z cosh t − νt}dt`, from 10.9.10;
* `integral_cpow_mul_exp_add_inv` (**10.32.10**):
  `∫₀^∞ u^{κ−1}exp(−½x(u/c + c/u))du = 2c^κK_κ(x)`;
* `besselK_half`: `K_{1/2}(x) = (π/(2x))^{1/2}e^{−x}`;
* `integral_sq_sub_one_fubini`: `∫₁^∞ s(s² − 1)^α∫₀^∞ h(u)e^{−us²}du ds
  = ½Γ(α + 1)∫₀^∞ h(u)u^{−α−1}e^{−u}du`;
* `integral_exp_mul_sq_sub_one` (**10.32.8**), `ℜz > 0`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- A property of the positive reals holds frequently near `1` in `ℂ`. -/
theorem frequently_real_near_one {P : ℂ → Prop} (h : ∀ x : ℝ, 0 < x → P x) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), P z := by
  have hseq : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at h1
      have h2 := (continuous_ofReal.tendsto 1).comp h1
      rw [ofReal_one] at h2
      exact h2
    · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 1
      rw [Ne, ← ofReal_one, ofReal_inj]; linarith
  exact hseq.frequently (Eventually.frequently (Eventually.of_forall fun n =>
    h _ (by positivity)))

/-! ### `K_ν` and `H^{(1)}_ν` -/

theorem I_cpow_eq (ν : ℂ) : I ^ ν = cexp (ν * π * I / 2) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]; congr 1; ring

theorem half_I_mul_cpow {w : ℂ} (hw : 0 < w.re) (ν : ℂ) :
    (1 / 2 * (I * w)) ^ ν = cexp (ν * π * I / 2) * (1 / 2 * w) ^ ν := by
  have h1 : 0 < (1 / 2 * w).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; positivity
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  rw [show 1 / 2 * (I * w) = I * (1 / 2 * w) by ring,
    mul_cpow ⟨by rw [arg_I]; linarith, by rw [arg_I]; linarith⟩, I_cpow_eq]

theorem besselJ_I_mul {w : ℂ} (hw : 0 < w.re) (ν : ℂ) :
    besselJ ν (I * w) = cexp (ν * π * I / 2) * besselI ν w := by
  rw [besselJ_eq_mul_besselE, half_I_mul_cpow hw, besselI_eq_mul_besselE]; ring

/-- **DLMF 10.27.8** (first form): `K_ν(z) = ½πi e^{½νπi}H^{(1)}_ν(iz)` for `ℜz > 0`. -/
theorem besselK_eq_hankelH1 (ν : ℂ) {w : ℂ} (hw : 0 < w.re) :
    besselK ν w = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * w) := by
  have key : ∀ ν : ℂ, (∀ n : ℤ, ν ≠ n) →
      π / 2 * (besselI (-ν) w - besselI ν w) / Complex.sin (ν * π) =
        π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * w) := by
    intro ν hν
    have hs := (sin_mul_pi_ne_zero_iff ν).2 hν
    rw [dlmf_10_4_7_J hν, besselJ_I_mul hw, besselJ_I_mul hw,
      show -ν * π * I / 2 = -(ν * π * I / 2) by ring,
      show -(ν * π * I) = -(ν * π * I / 2) + -(ν * π * I / 2) by ring, Complex.exp_add,
      Complex.exp_neg]
    have hE := Complex.exp_ne_zero (ν * π * I / 2)
    generalize Complex.sin (ν * π) = S at hs ⊢
    field_simp
    linear_combination (besselI (-ν) w - besselI ν w) * I_sq
  by_cases hν : ∃ n : ℤ, ν = n
  swap
  · push Not at hν; rw [dlmf_10_27_4 hν, key ν hν]
  obtain ⟨n, rfl⟩ := hν
  have hw0 : w ≠ 0 := by intro e; rw [e, zero_re] at hw; exact lt_irrefl _ hw
  have h1 := tendsto_besselK_int n hw0
  have hc : Continuous fun ν : ℂ => π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * w) :=
    (by fun_prop : Continuous fun ν : ℂ => π * I / 2 * cexp (ν * π * I / 2)).mul
      (dlmf_10_2_5_entire_nu (mul_ne_zero I_ne_zero hw0)).continuous
  refine tendsto_nhds_unique h1 (((hc.tendsto n).mono_left nhdsWithin_le_nhds).congr' ?_)
  -- near `n`, `ν ≠ n` is not an integer
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (n : ℂ) one_pos)] with ν hν hb
  refine (key ν fun m e => hν ?_).symm
  rw [mem_ball_iff_norm, e, ← Int.cast_sub, Complex.norm_intCast] at hb
  have h2 : |m - n| < 1 := by exact_mod_cast hb
  have h3 : m = n := by have := abs_lt.1 h2; omega
  rw [e, h3]; rfl

/-- `K_ν` is holomorphic on `ℜz > 0`. -/
theorem differentiableOn_besselK (ν : ℂ) : DifferentiableOn ℂ (besselK ν) {z | 0 < z.re} := by
  have h : DifferentiableOn ℂ (fun w => π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * w))
      {z | 0 < z.re} := fun w hw => by
    have hs : I * w ∈ slitPlane := by
      rw [mem_slitPlane_iff]; right; rw [I_mul_im]; exact ne_of_gt hw
    have hd : DifferentiableAt ℂ (hankelH1 ν) (I * w) :=
      ((funext fun z => cylinderC_hankelH1 ν z : hankelH1 ν = cylinderC 1 I ν) ▸
        hasDerivAt_cylinderC 1 I ν hs).differentiableAt
    exact ((hd.comp w (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => I * w) w)).const_mul
      _).differentiableWithinAt
  exact h.congr fun w hw => besselK_eq_hankelH1 ν hw

/-- `K_ν(z)` is entire in `ν` (`ℜz > 0`). -/
theorem differentiable_besselK_nu {w : ℂ} (hw : 0 < w.re) :
    Differentiable ℂ fun ν => besselK ν w := by
  have hw0 : w ≠ 0 := by intro e; rw [e, zero_re] at hw; exact lt_irrefl _ hw
  have e : (fun ν => besselK ν w) = fun ν => π * I / 2 * cexp (ν * π * I / 2) *
      hankelH1 ν (I * w) := funext fun ν => besselK_eq_hankelH1 ν hw
  rw [e]
  exact (by fun_prop : Differentiable ℂ fun ν : ℂ => π * I / 2 * cexp (ν * π * I / 2)).mul
    (dlmf_10_2_5_entire_nu (mul_ne_zero I_ne_zero hw0))

/-! ### 10.32.9 -/

theorem integrable_besselK_integrand (ν : ℂ) {w : ℂ} (hw : 0 < w.re) :
    Integrable fun t : ℝ => cexp (-(w * Real.cosh t) - ν * t) := by
  have h := integrable_hankel ν (z := I * w) (by rwa [I_mul_im])
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only
  congr 1
  rw [← mul_assoc I I w, I_mul_I]; ring

/-- **DLMF 10.32.9**: `K_ν(z) = ½∫_ℝ e^{−z cosh t − νt}dt`, `ℜz > 0`. -/
theorem besselK_eq_integral (ν : ℂ) {w : ℂ} (hw : 0 < w.re) :
    besselK ν w = 1 / 2 * ∫ t : ℝ, cexp (-(w * Real.cosh t) - ν * t) := by
  rw [besselK_eq_hankelH1 ν hw, dlmf_10_9_10 ν (z := I * w) (by rwa [I_mul_im])]
  have e : ∀ t : ℝ, cexp (I * (I * w) * Real.cosh t - ν * t) =
      cexp (-(w * Real.cosh t) - ν * t) := fun t => by
    congr 1; rw [← mul_assoc I I w, I_mul_I]; ring
  simp only [e]
  rw [Complex.exp_neg]
  have hE := Complex.exp_ne_zero (ν * π * I / 2)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  field_simp

/-- **DLMF 10.27.3**: `K_{−ν} = K_ν` (`ℜz > 0`). -/
theorem besselK_neg (ν : ℂ) {w : ℂ} (hw : 0 < w.re) : besselK (-ν) w = besselK ν w := by
  rw [besselK_eq_integral _ hw, besselK_eq_integral _ hw, ← integral_neg_eq_self]
  congr 2; funext t; rw [Real.cosh_neg]; push_cast; ring_nf

/-- `‖K_ν(z)‖ ≤ K_{ℜν}(ρ)` for `ℜz ≥ ρ > 0`. -/
theorem norm_besselK_le (ν : ℂ) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ρ ≤ w.re) :
    ‖besselK ν w‖ ≤ ‖besselK (ν.re : ℂ) (ρ : ℂ)‖ := by
  have hr : ∀ t : ℝ, cexp (-((ρ : ℂ) * Real.cosh t) - (ν.re : ℂ) * t) =
      ((Real.exp (-(ρ * Real.cosh t) - ν.re * t) : ℝ) : ℂ) := fun t => by push_cast; rfl
  have hi := integrable_besselK_integrand (ν.re : ℂ) (w := (ρ : ℂ)) (by simpa using hρ)
  simp only [hr] at hi
  have hi' : Integrable fun t : ℝ => Real.exp (-(ρ * Real.cosh t) - ν.re * t) :=
    hi.re.congr (Eventually.of_forall fun t => ofReal_re _)
  rw [besselK_eq_integral ν (hρ.trans_le hw), besselK_eq_integral (ν.re : ℂ) (by simpa using hρ)]
  simp only [hr]
  rw [integral_complex_ofReal, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
  gcongr
  refine norm_integral_le_of_norm_le hi' (Eventually.of_forall fun t => ?_)
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (-(w * (Real.cosh t : ℂ)) - ν * t).re = -(w.re * Real.cosh t) - ν.re * t := by
    rw [sub_re, neg_re, re_mul_ofReal, re_mul_ofReal]
  rw [this]
  have := mul_le_mul_of_nonneg_right hw (Real.cosh_pos t).le
  linarith

/-! ### 10.32.10 -/

theorem besselK_subst {x c : ℝ} (hc : 0 < c) (κ : ℂ) (t : ℝ) :
    (Real.exp t : ℝ) • (((c * Real.exp t : ℝ) : ℂ) ^ (κ - 1) *
      cexp (-(x / 2 * ((c * Real.exp t : ℝ) / c + c / (c * Real.exp t : ℝ))))) =
      (c : ℂ) ^ (κ - 1) * cexp (-((x : ℂ) * Real.cosh t) - -κ * t) := by
  have hE := Real.exp_pos t
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hEc : ((Real.exp t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hE.ne'
  have e1 : ((Real.exp t : ℝ) : ℂ) ^ (κ - 1) = cexp (κ * t) / (Real.exp t : ℝ) := by
    rw [cpow_def_of_ne_zero hEc, ← ofReal_log hE.le, Real.log_exp, mul_sub, mul_one, Complex.exp_sub,
      ofReal_exp, mul_comm κ]
  have e2 : (x : ℂ) / 2 * ((c * Real.exp t : ℝ) / c + c / (c * Real.exp t : ℝ)) =
      (x : ℂ) * Real.cosh t := by
    rw [Real.cosh_eq, Real.exp_neg]; push_cast
    have : cexp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  rw [real_smul, e2, ofReal_mul, ofReal_pos_mul_cpow hc, e1,
    show -((x : ℂ) * Real.cosh t) - -κ * t = κ * t + -((x : ℂ) * Real.cosh t) by ring,
    Complex.exp_add]
  field_simp

theorem integrableOn_cpow_mul_exp_add_inv {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (κ : ℂ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (κ - 1) * cexp (-(x / 2 * (u / c + c / u)))) (Ioi 0) := by
  have hi := (integrable_besselK_integrand (-κ) (w := (x : ℂ)) (by simpa using hx)).const_mul
    ((c : ℂ) ^ (κ - 1))
  have h1 : IntegrableOn (fun v : ℝ => (((c * v : ℝ) : ℂ)) ^ (κ - 1) *
      cexp (-(x / 2 * ((c * v : ℝ) / c + c / (c * v : ℝ))))) (Ioi 0) := by
    rw [← Real.range_exp, ← image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
      Real.exp_injective.injOn, integrableOn_univ]
    refine hi.congr (Eventually.of_forall fun t => ?_)
    simp only [abs_of_pos (Real.exp_pos t)]
    exact (besselK_subst hc κ t).symm
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => (u : ℂ) ^ (κ - 1) *
    cexp (-(x / 2 * (u / c + c / u)))) 0 hc).1 h1
  rwa [mul_zero] at h2

/-- **DLMF 10.32.10**: `∫₀^∞ u^{κ−1}exp(−½x(u/c + c/u))du = 2c^κK_κ(x)`, `x, c > 0`. -/
theorem integral_cpow_mul_exp_add_inv {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (κ : ℂ) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (κ - 1) * cexp (-(x / 2 * (u / c + c / u))) =
      2 * (c : ℂ) ^ κ * besselK κ x := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h1 := integral_comp_mul_left_Ioi (fun u : ℝ => (u : ℂ) ^ (κ - 1) *
    cexp (-(x / 2 * (u / c + c / u)))) 0 hc
  have h2 := integral_comp_exp (fun v : ℝ => (((c * v : ℝ) : ℂ)) ^ (κ - 1) *
      cexp (-(x / 2 * ((c * v : ℝ) / c + c / (c * v : ℝ)))))
  simp only [besselK_subst hc] at h2
  rw [integral_const_mul] at h2
  rw [mul_zero, ← h2, real_smul, ofReal_inv] at h1
  have h3 := besselK_eq_integral (-κ) hx'
  rw [besselK_neg κ hx'] at h3
  rw [h3]
  rw [cpow_sub _ _ hcc, cpow_one] at h1
  field_simp at h1 ⊢
  exact h1.symm

/-! ### `K_{1/2}` -/

theorem besselK_half {x : ℝ} (hx : 0 < x) :
    besselK (1 / 2) x = ((√(π / (2 * x)) : ℝ) : ℂ) * cexp (-x) := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hs : I * (x : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; rw [I_mul_im]; exact ne_of_gt hx'
  have h := (dlmf_10_16_2 hs).1
  rw [besselK_eq_hankelH1 _ hx', h.1.trans h.2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have e1 : (2 / (π * (I * x)) : ℂ) ^ (1 / 2 : ℂ) =
      ((√(2 / (π * x)) : ℝ) : ℂ) * cexp (-(1 / 2 * π * I / 2)) := by
    have hpos : 0 < 2 / (π * x) := by positivity
    have : (2 / (π * (I * x)) : ℂ) = ((2 / (π * x) : ℝ) : ℂ) * I⁻¹ := by
      push_cast; field_simp
    rw [this, ofReal_pos_mul_cpow hpos, inv_cpow _ _ (by
      rw [arg_I]; intro e; linarith [Real.pi_pos]), I_cpow_eq, ← Complex.exp_neg,
      Real.sqrt_eq_rpow, ofReal_cpow hpos.le]
    push_cast; ring
  have e2 : I * (I * (x : ℂ)) = -x := by rw [← mul_assoc, I_mul_I]; ring
  have e3 : √(π / (2 * x)) = π / 2 * √(2 / (π * x)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ π / 2 * √(2 / (π * x)))]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [e1, e2, e3, Complex.exp_neg]
  have hE := Complex.exp_ne_zero (1 / 2 * π * I / 2)
  push_cast
  field_simp
  linear_combination (-((√(2 / (π * x)) : ℝ) : ℂ)) * I_sq

/-- Subordination: `∫₀^∞ u^{−1/2}exp(−us² − x²/(4u))du = (√π/s)e^{−xs}`. -/
theorem integral_subordination {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (1 / 2 - 1 : ℂ) * cexp (-(x ^ 2 / (4 * u))) *
        cexp (-(u * s ^ 2)) = ((√π : ℝ) : ℂ) / s * cexp (-(x * s)) := by
  have hc : 0 < x / (2 * s) := by positivity
  have h := integral_cpow_mul_exp_add_inv (mul_pos hx hs) hc (1 / 2)
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have e : ∀ u ∈ Ioi (0 : ℝ), (u : ℂ) ^ (1 / 2 - 1 : ℂ) * cexp (-(x ^ 2 / (4 * u))) *
      cexp (-(u * s ^ 2)) = (u : ℂ) ^ (1 / 2 - 1 : ℂ) *
        cexp (-(((x * s : ℝ) : ℂ) / 2 * (u / ((x / (2 * s) : ℝ) : ℂ) + ((x / (2 * s) : ℝ) : ℂ) / u))) :=
    fun u hu => by
      have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, h, besselK_half (mul_pos hx hs)]
  have e2 : ((x / (2 * s) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(x / (2 * s)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hc.le]; push_cast; rfl
  have e3 : 2 * √(x / (2 * s)) * √(π / (2 * (x * s))) = √π / s := by
    rw [mul_assoc, ← Real.sqrt_mul hc.le, show x / (2 * s) * (π / (2 * (x * s))) =
      π / (2 * s) ^ 2 by field_simp, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity)]
    field_simp
  rw [e2, ← mul_assoc, show (2 : ℂ) * ((√(x / (2 * s)) : ℝ) : ℂ) *
    ((√(π / (2 * (x * s))) : ℝ) : ℂ) = ((2 * √(x / (2 * s)) * √(π / (2 * (x * s))) : ℝ) : ℂ) by
      push_cast; rfl, e3]
  push_cast; rfl

/-! ### Integrals over `(1, ∞)` against `(s² − 1)^α` -/

theorem image_sq_sub_one : (fun s : ℝ => s ^ 2 - 1) '' Ioi 1 = Ioi 0 := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    have : (1 : ℝ) < s := hs
    change 0 < s ^ 2 - 1; nlinarith
  · intro hv
    have hv' : 0 < v := hv
    refine ⟨√(1 + v), ?_, ?_⟩
    · change 1 < √(1 + v)
      rw [Real.lt_sqrt zero_le_one]; linarith
    · simp only; rw [Real.sq_sqrt (by linarith)]; ring

theorem injOn_sq_sub_one : InjOn (fun s : ℝ => s ^ 2 - 1) (Ioi 1) := by
  intro s hs t ht h
  have hs' : (1 : ℝ) < s := hs
  have ht' : (1 : ℝ) < t := ht
  simp only [sub_left_inj] at h
  exact (sq_eq_sq₀ (by linarith) (by linarith)).1 h

theorem hasDerivAt_sq_sub_one (s : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * s) s := by
  simpa using (hasDerivAt_pow 2 s).sub_const 1

theorem sq_sub_one_subst {α : ℂ} {c s : ℝ} (hs : 1 < s) :
    |2 * s| • (((s ^ 2 - 1 : ℝ) : ℂ) ^ α * cexp (-(c * ((s ^ 2 - 1 : ℝ) : ℂ)))) =
      2 * cexp c * (s * ((s : ℂ) ^ 2 - 1) ^ α * cexp (-(c * (s : ℂ) ^ 2))) := by
  rw [abs_of_pos (by linarith), real_smul]
  push_cast
  rw [show -((c : ℂ) * ((s : ℂ) ^ 2 - 1)) = c + -(c * (s : ℂ) ^ 2) by ring, Complex.exp_add]
  ring

theorem integrableOn_sq_sub_one_gauss {α : ℂ} (hα : -1 < α.re) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * cexp (-(c * (s : ℂ) ^ 2)))
      (Ioi 1) := by
  have h0 : IntegrableOn (fun v : ℝ => (v : ℂ) ^ α * cexp (-(c * (v : ℂ)))) (Ioi 0) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α.re) hα one_pos hc
    refine Integrable.mono' h1 (ContinuousOn.aestronglyMeasurable (fun t ht =>
      ((hasDerivAt_cpow_ofReal α ht).continuousAt.mul
        (by fun_prop : ContinuousAt (fun v : ℝ => cexp (-(c * (v : ℂ)))) t)).continuousWithinAt)
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_ofReal_pos ht, norm_exp, ← ofReal_mul, ← ofReal_neg, ofReal_re,
      Real.rpow_one, neg_mul]
  rw [← image_sq_sub_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ => (hasDerivAt_sq_sub_one s).hasDerivWithinAt) injOn_sq_sub_one] at h0
  have h2 := h0.congr_fun (fun s hs => sq_sub_one_subst hs) measurableSet_Ioi
  have hE : 2 * cexp c ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  refine (h2.const_mul (2 * cexp c)⁻¹).congr (Eventually.of_forall fun s => ?_)
  simp only
  rw [inv_mul_cancel_left₀ hE]

/-- `∫₁^∞ s(s² − 1)^αe^{−cs²}ds = ½Γ(α + 1)c^{−α−1}e^{−c}`. -/
theorem integral_sq_sub_one_gauss {α : ℂ} (hα : -1 < α.re) {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (1 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * cexp (-(c * (s : ℂ) ^ 2)) =
      1 / 2 * Gamma (α + 1) * ((c : ℂ) ^ (-(α + 1)) * cexp (-c)) := by
  have h := integral_cpow_mul_cexp_neg (a := α + 1) (z := (c : ℂ)) (by simp; linarith)
    (by simpa using hc)
  rw [add_sub_cancel_right, ← image_sq_sub_one, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun s _ => (hasDerivAt_sq_sub_one s).hasDerivWithinAt) injOn_sq_sub_one,
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => sq_sub_one_subst hs),
    integral_const_mul] at h
  rw [Complex.exp_neg]
  have hE := Complex.exp_ne_zero (c : ℂ)
  generalize (∫ s in Ioi (1 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α *
    cexp (-(c * (s : ℂ) ^ 2))) = X at h ⊢
  have hX : X = (2 * cexp c)⁻¹ * (2 * cexp c * X) := by field_simp
  rw [hX, h, mul_inv]
  ring

theorem sq_sub_one_pos {s : ℝ} (hs : 1 < s) : 0 < s ^ 2 - 1 := by nlinarith

theorem continuousAt_sq_sub_one_cpow (α : ℂ) {s : ℝ} (hs : 1 < s) :
    ContinuousAt (fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ α) s := by
  refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
  rw [show (s : ℂ) ^ 2 - 1 = ((s ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_mem_slitPlane.2 (sq_sub_one_pos hs)

theorem norm_sq_sub_one_cpow (α : ℂ) {s : ℝ} (hs : 1 < s) :
    ‖((s : ℂ) ^ 2 - 1) ^ α‖ = (s ^ 2 - 1) ^ α.re := by
  rw [show (s : ℂ) ^ 2 - 1 = ((s ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_ofReal_pos (sq_sub_one_pos hs)]

/-- Fubini for `s(s² − 1)^α∫₀^∞ h(u)e^{−us²}du`. -/
theorem integrable_sq_sub_one_prod {α : ℂ} (hα : -1 < α.re) {h : ℝ → ℂ}
    (hc : ContinuousOn h (Ioi 0))
    (hi : IntegrableOn (fun u : ℝ => h u * ((u : ℂ) ^ (-(α + 1)) * cexp (-u))) (Ioi 0)) :
    Integrable (Function.uncurry fun s u : ℝ =>
      (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * (h u * cexp (-(u * (s : ℂ) ^ 2))))
      ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun s u : ℝ =>
      (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * (h u * cexp (-(u * (s : ℂ) ^ 2))))
      ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    have c1 : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℂ) ^ 2 - 1) ^ α) (Ioi 1 ×ˢ Ioi 0) :=
      ContinuousOn.comp (g := fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ α) (t := Ioi 1)
        (fun s hs => (continuousAt_sq_sub_one_cpow α hs).continuousWithinAt) continuousOn_fst
        fun p hp => hp.1
    have c2 : ContinuousOn (fun p : ℝ × ℝ => h p.2) (Ioi 1 ×ˢ Ioi 0) :=
      hc.comp continuousOn_snd fun p hp => hp.2
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ)).continuousOn.mul c1).mul
      (c2.mul (by fun_prop))
  have hα' : -1 < ((α.re : ℝ) : ℂ).re := by simpa using hα
  have hn : ∀ u : ℝ, 0 < u → ∀ s ∈ Ioi (1 : ℝ),
      ‖(s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * (h u * cexp (-(u * (s : ℂ) ^ 2)))‖ =
        ‖h u‖ * ‖(s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ ((α.re : ℝ) : ℂ) * cexp (-(u * (s : ℂ) ^ 2))‖ :=
    fun u _ s hs => by
      simp only [norm_mul]
      rw [norm_sq_sub_one_cpow α hs, norm_sq_sub_one_cpow _ hs, ofReal_re]; ring
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    refine ((integrableOn_sq_sub_one_gauss hα hu).const_mul (h u)).congr
      (Eventually.of_forall fun s => ?_)
    simp only [Function.uncurry_apply_pair]; ring
  · have hr : IntegrableOn (fun u : ℝ => ‖1 / 2 * Gamma ((α.re : ℝ) + 1 : ℂ)‖ *
        ‖h u * ((u : ℂ) ^ (-(α + 1)) * cexp (-u))‖) (Ioi 0) := hi.norm.const_mul _
    refine hr.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have e1 : ∫ s in Ioi (1 : ℝ), ‖Function.uncurry (fun s u : ℝ =>
        (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * (h u * cexp (-(u * (s : ℂ) ^ 2)))) (s, u)‖ =
        ‖h u‖ * ∫ s in Ioi (1 : ℝ),
          ‖(s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ ((α.re : ℝ) : ℂ) * cexp (-(u * (s : ℂ) ^ 2))‖ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs => hn u hu s hs
    -- the inner integral of the (nonnegative) norm
    have e2 : ∀ s ∈ Ioi (1 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ ((α.re : ℝ) : ℂ) *
        cexp (-(u * (s : ℂ) ^ 2)) =
          ((‖(s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ ((α.re : ℝ) : ℂ) * cexp (-(u * (s : ℂ) ^ 2))‖ : ℝ) : ℂ) :=
      fun s hs => by
        have hs0 : (0 : ℝ) < s := one_pos.trans hs
        have hr1 : (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ ((α.re : ℝ) : ℂ) * cexp (-(u * (s : ℂ) ^ 2)) =
            ((s * (s ^ 2 - 1) ^ α.re * Real.exp (-(u * s ^ 2)) : ℝ) : ℂ) := by
          push_cast [ofReal_cpow (sq_sub_one_pos hs).le]; rfl
        have hp := sq_sub_one_pos hs
        rw [hr1, norm_real, Real.norm_of_nonneg (by positivity)]
    have e3 := integral_sq_sub_one_gauss hα' hu
    rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_complex_ofReal] at e3
    have e4 := congrArg norm e3
    rw [norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at e4
    rw [e1, e4]
    simp only [norm_mul]
    rw [norm_cpow_ofReal_pos hu, norm_cpow_ofReal_pos hu]
    simp only [neg_re, add_re, one_re, ofReal_re]
    ring

theorem integral_sq_sub_one_fubini {α : ℂ} (hα : -1 < α.re) {h : ℝ → ℂ}
    (hc : ContinuousOn h (Ioi 0))
    (hi : IntegrableOn (fun u : ℝ => h u * ((u : ℂ) ^ (-(α + 1)) * cexp (-u))) (Ioi 0)) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α *
        ∫ u in Ioi (0 : ℝ), h u * cexp (-(u * (s : ℂ) ^ 2))) (Ioi 1) ∧
    ∫ s in Ioi (1 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α *
        ∫ u in Ioi (0 : ℝ), h u * cexp (-(u * (s : ℂ) ^ 2)) =
      1 / 2 * Gamma (α + 1) * ∫ u in Ioi (0 : ℝ), h u * ((u : ℂ) ^ (-(α + 1)) * cexp (-u)) := by
  have hP := integrable_sq_sub_one_prod hα hc hi
  constructor
  · refine hP.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [integral_const_mul]
  · have hsw := integral_integral_swap hP
    have e1 : ∀ s : ℝ, ∫ u in Ioi (0 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α *
        (h u * cexp (-(u * (s : ℂ) ^ 2))) = (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α *
          ∫ u in Ioi (0 : ℝ), h u * cexp (-(u * (s : ℂ) ^ 2)) := fun s => integral_const_mul _ _
    simp only [e1] at hsw
    rw [hsw, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have e2 : ∀ s : ℝ, (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * (h u * cexp (-(u * (s : ℂ) ^ 2))) =
        h u * ((s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α * cexp (-(u * (s : ℂ) ^ 2))) := fun s => by ring
    simp only [e2]
    rw [integral_const_mul, integral_sq_sub_one_gauss hα hu]; ring

/-! ### 10.32.8 -/

theorem inv_exp_rewrite {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    cexp (-((x : ℂ) ^ 2 / (4 * u))) * cexp (-u) =
      cexp (-((x : ℂ) / 2 * (u / ((x / 2 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) / u))) := by
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring

theorem continuousOn_cpow_mul_exp_inv (β : ℂ) (x : ℝ) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ β * cexp (-((x : ℂ) ^ 2 / (4 * u)))) (Ioi 0) := by
  intro u hu
  have hu0 : (4 * (u : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.2 (ne_of_gt hu))
  have h2 : ContinuousAt (fun u : ℝ => cexp (-((x : ℂ) ^ 2 / (4 * u)))) u :=
    ((continuousAt_const.div (by fun_prop : ContinuousAt (fun u : ℝ => 4 * (u : ℂ)) u) hu0).neg).cexp
  exact ((hasDerivAt_cpow_ofReal β hu).continuousAt.mul h2).continuousWithinAt

/-- 10.32.8 for real argument, with integrability. -/
theorem integral_exp_mul_sq_sub_one_real {α : ℂ} (hα : -1 < α.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => cexp (-(x * s)) * ((s : ℂ) ^ 2 - 1) ^ α) (Ioi 1) ∧
    ∫ s in Ioi (1 : ℝ), cexp (-(x * s)) * ((s : ℂ) ^ 2 - 1) ^ α =
      Gamma (α + 1) / ((√π : ℝ) : ℂ) * ((x / 2 : ℝ) : ℂ) ^ (-(α + 1 / 2)) *
        besselK (α + 1 / 2) x := by
  have hx2 : 0 < x / 2 := by positivity
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  set h : ℝ → ℂ := fun u => (u : ℂ) ^ (1 / 2 - 1 : ℂ) * cexp (-((x : ℂ) ^ 2 / (4 * u))) with hh
  have e0 : ∀ u ∈ Ioi (0 : ℝ), h u * ((u : ℂ) ^ (-(α + 1)) * cexp (-u)) =
      (u : ℂ) ^ (-(α + 1 / 2) - 1) *
        cexp (-((x : ℂ) / 2 * (u / ((x / 2 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) / u))) := fun u hu => by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
    rw [← inv_exp_rewrite hx hu, show -(α + 1 / 2) - 1 = (1 / 2 - 1) + -(α + 1) by ring,
      cpow_add _ _ hu0]
    simp only [hh]; ring
  have hi : IntegrableOn (fun u : ℝ => h u * ((u : ℂ) ^ (-(α + 1)) * cexp (-u))) (Ioi 0) :=
    (integrableOn_cpow_mul_exp_add_inv hx hx2 _).congr_fun (fun u hu => (e0 u hu).symm)
      measurableSet_Ioi
  obtain ⟨f1, f2⟩ := integral_sq_sub_one_fubini hα (continuousOn_cpow_mul_exp_inv _ x) hi
  have e1 : ∀ s ∈ Ioi (1 : ℝ), (s : ℂ) * ((s : ℂ) ^ 2 - 1) ^ α *
      ∫ u in Ioi (0 : ℝ), h u * cexp (-(u * (s : ℂ) ^ 2)) =
        ((√π : ℝ) : ℂ) * (cexp (-(x * s)) * ((s : ℂ) ^ 2 - 1) ^ α) := fun s hs => by
    have hs0 : (0 : ℝ) < s := one_pos.trans hs
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    simp only [hh]
    rw [integral_subordination hx hs0]; field_simp
  refine ⟨((f1.congr_fun e1 measurableSet_Ioi).const_mul ((√π : ℝ) : ℂ)⁻¹).congr
    (Eventually.of_forall fun s => inv_mul_cancel_left₀ hsπ _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi e0, integral_cpow_mul_exp_add_inv hx hx2,
    besselK_neg _ (by simpa using hx)] at f2
  rw [← inv_mul_cancel_left₀ hsπ (∫ s in Ioi (1 : ℝ), _), f2]
  ring

/-- **DLMF 10.32.8**: `K_{α+1/2}(z) = √π(½z)^{α+1/2}/Γ(α + 1)·∫₁^∞ e^{−zs}(s² − 1)^αds`,
`ℜα > −1`, `ℜz > 0`. -/
theorem integral_exp_mul_sq_sub_one {α : ℂ} (hα : -1 < α.re) {z : ℂ} (hz : 0 < z.re) :
    ∫ s in Ioi (1 : ℝ), cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ α =
      Gamma (α + 1) / ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ (-(α + 1 / 2)) * besselK (α + 1 / 2) z := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hα' : -1 < ((α.re : ℝ) : ℂ).re := by simpa using hα
  have hcont : ∀ z : ℂ, ContinuousOn (fun s : ℝ => cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ α)
      (Ioi 1) := fun z s hs => ((by fun_prop : ContinuousAt (fun s : ℝ => cexp (-(z * s))) s).mul
        (continuousAt_sq_sub_one_cpow α hs)).continuousWithinAt
  have hL : DifferentiableOn ℂ (fun z => ∫ s in Ioi (1 : ℝ), cexp (-(z * s)) *
      ((s : ℂ) ^ 2 - 1) ^ α) U := by
    refine differentiableOn_integral_of_holo
      (F := fun z (s : ℝ) => cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ α)
      (F' := fun z (s : ℝ) => -(s : ℂ) * (cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ α))
      (fun z _ => (hcont z).aestronglyMeasurable measurableSet_Ioi)
      (fun z _ => ((by fun_prop : Continuous fun s : ℝ => -(s : ℂ)).continuousOn.mul
        (hcont z)).aestronglyMeasurable measurableSet_Ioi) ?_
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), z₀.re / 2 ≤ z.re := fun z hz => by
      have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
      rw [mem_closedBall_iff_norm] at hz
      rw [sub_re] at h1; linarith
    refine ⟨z₀.re / 4, by positivity, fun z hz => ?_, _,
      (integral_exp_mul_sq_sub_one_real hα' (half_pos hz₀')).1.norm, ?_, ?_⟩
    · have := hre z (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hz)
      change 0 < z.re; linarith
    · filter_upwards with s z _
      have h1 : HasDerivAt (fun z : ℂ => -(z * (s : ℂ))) (-(s : ℂ)) z := by
        have h2 : HasDerivAt (fun z : ℂ => z * (s : ℂ)) (s : ℂ) z := by
          simpa using (hasDerivAt_id z).mul_const (s : ℂ)
        exact h2.neg
      exact (h1.cexp.mul_const _).congr_deriv (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
      have hs0 : (0 : ℝ) < s := one_pos.trans hs
      rw [norm_mul, norm_mul, norm_sq_sub_one_cpow α hs, norm_sq_sub_one_cpow _ hs, ofReal_re,
        norm_exp, norm_exp, neg_re, neg_re, re_mul_ofReal, re_mul_ofReal, ofReal_re]
      have hp := sq_sub_one_pos hs
      gcongr
      exact hre z hz
  have hR : DifferentiableOn ℂ (fun z => Gamma (α + 1) / ((√π : ℝ) : ℂ) *
      (1 / 2 * z) ^ (-(α + 1 / 2)) * besselK (α + 1 / 2) z) U := by
    refine DifferentiableOn.mul (fun z hz => ?_) (differentiableOn_besselK _)
    have hz2 : 1 / 2 * z ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
      have : 0 < z.re := hz
      positivity
    exact (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 * z) z).cpow_const
      hz2).const_mul _).differentiableWithinAt
  have h1U : (1 : ℂ) ∈ U := by simp [hU]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hUo)
    (hR.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected h1U ?_ hz
  refine frequently_real_near_one fun x hx => ?_
  have := (integral_exp_mul_sq_sub_one_real hα hx).2
  rw [this]; congr 3; push_cast; ring

end Azurite.DLMF
