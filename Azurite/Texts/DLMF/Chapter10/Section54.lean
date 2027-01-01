/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section54Legendre
public import Azurite.Texts.DLMF.Chapter10.Section9
public import Mathlib.MeasureTheory.Integral.Asymptotics

@[expose] public section

/-!
# DLMF §10.54: Integral representations of the spherical Bessel functions

* **10.54.1** (`dlmf_10_54_1`) from 10.9.4, **10.54.2** (`dlmf_10_54_2`), both for every `z`, and **10.54.3** (`dlmf_10_54_3`),
  `ℜz > 0`, that is `|ph z| < ½π`. The last two use the primitive `e^{wt}S_n(t)` of `e^{wt}P_n(t)` (`legendreS`).
* **10.54.4** (`dlmf_10_54_4`), **10.54.5** (`dlmf_10_54_5`), `ℜz > 0`. `loopI` is the contour integral from `i∞` once around a point in
  the positive sense and back to `i∞`. In 10.54.4 the circle `|t| = R > 1` goes around both `−1` and `1`, and `Q_n` is single-valued. In
  10.54.5 the loop goes around one of the two points and crosses `[−1, 1]`: `Q_n` starts with its principal value and is continued along
  the loop (`legendreQOne`, `legendreQNegOne`). The formulas hold for every radius (`R > 1`, `δ < 2`).
* Method: integration by parts with the logarithm in `Q_n`. No limit `δ → 0` is needed (`loopI_log`). The integrals along the rays
  converge absolutely (`RayGrowth`, `loopI_log`, `integrableOn_legendreQ_ray`).
-/

open Complex Filter Topology Polynomial Set MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### Functions of at most polynomial growth on a ray -/

/-- Continuous on `[δ, ∞)` and `O((1 + r)^N)` there. -/
def RayGrowth (δ : ℝ) (f : ℝ → ℂ) : Prop :=
  ContinuousOn f (Ici δ) ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ r ∈ Ici δ, ‖f r‖ ≤ C * (1 + r) ^ N

section RayGrowth

variable {δ : ℝ} {f g : ℝ → ℂ}

theorem RayGrowth.const (δ : ℝ) (c : ℂ) : RayGrowth δ fun _ => c :=
  ⟨continuousOn_const, ‖c‖, 0, norm_nonneg _, fun r _ => by simp⟩

theorem RayGrowth.congr (hf : RayGrowth δ f) (h : ∀ r ∈ Ici δ, g r = f r) : RayGrowth δ g := by
  obtain ⟨h1, C, N, hC, h2⟩ := hf
  exact ⟨h1.congr h, C, N, hC, fun r hr => by rw [h r hr]; exact h2 r hr⟩

theorem RayGrowth.add (hδ : 0 < δ) (hf : RayGrowth δ f) (hg : RayGrowth δ g) : RayGrowth δ fun r => f r + g r := by
  obtain ⟨h1, C, N, hC, h⟩ := hf
  obtain ⟨h2, D, M, hD, k⟩ := hg
  refine ⟨h1.add h2, C + D, max N M, add_nonneg hC hD, fun r hr => ?_⟩
  have h1r : 1 ≤ 1 + r := by linarith [mem_Ici.1 hr]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add ((h r hr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1r (le_max_left _ _)) hC))
    ((k r hr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1r (le_max_right _ _)) hD))

theorem RayGrowth.mul (hδ : 0 < δ) (hf : RayGrowth δ f) (hg : RayGrowth δ g) : RayGrowth δ fun r => f r * g r := by
  obtain ⟨h1, C, N, hC, h⟩ := hf
  obtain ⟨h2, D, M, hD, k⟩ := hg
  refine ⟨h1.mul h2, C * D, N + M, mul_nonneg hC hD, fun r hr => ?_⟩
  have h1r : 0 ≤ 1 + r := by linarith [mem_Ici.1 hr]
  rw [norm_mul, pow_add]
  calc ‖f r‖ * ‖g r‖ ≤ (C * (1 + r) ^ N) * (D * (1 + r) ^ M) :=
        mul_le_mul (h r hr) (k r hr) (norm_nonneg _) (mul_nonneg hC (pow_nonneg h1r _))
    _ = _ := by ring

theorem RayGrowth.ray (hδ : 0 < δ) (a b : ℂ) : RayGrowth δ fun r => a + r * b := by
  refine ⟨by fun_prop, ‖a‖ + ‖b‖, 1, by positivity, fun r hr => ?_⟩
  have h0 : 0 < r := hδ.trans_le hr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le, pow_one]
  nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg h0.le (norm_nonneg a)]

theorem RayGrowth.poly (hδ : 0 < δ) (p : ℂ[X]) (hf : RayGrowth δ f) : RayGrowth δ fun r => p.eval (f r) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hδ hq
  | monomial n c =>
    simp only [eval_monomial]
    refine (RayGrowth.const δ c).mul hδ ?_
    induction n with
    | zero => simpa only [pow_zero] using RayGrowth.const δ 1
    | succ n ih => simpa only [pow_succ] using ih.mul hδ hf

theorem RayGrowth.log (hδ : 0 < δ) {m M : ℝ} (hm : 0 < m) (hc : ContinuousOn f (Ici δ)) (hs : ∀ r ∈ Ici δ, f r ∈ slitPlane)
    (h1 : ∀ r ∈ Ici δ, m ≤ ‖f r‖) (h2 : ∀ r ∈ Ici δ, ‖f r‖ ≤ M + r) : RayGrowth δ fun r => Complex.log (f r) := by
  refine ⟨hc.clog hs, |M| + 1 + m⁻¹ + π, 1, by positivity, fun r hr => ?_⟩
  have h0 : 0 < r := hδ.trans_le hr
  have hn : 0 < ‖f r‖ := hm.trans_le (h1 r hr)
  have a1 : Real.log ‖f r‖ ≤ |M| + r := (Real.log_le_sub_one_of_pos hn).trans (by linarith [h2 r hr, le_abs_self M])
  have a2 : -Real.log ‖f r‖ ≤ m⁻¹ := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.2 hn)).trans ?_
    linarith [inv_anti₀ hm (h1 r hr)]
  have a3 : |Real.log ‖f r‖| ≤ |M| + r + m⁻¹ :=
    abs_le.2 ⟨by linarith [abs_nonneg M], by linarith [inv_pos.2 hm]⟩
  have a4 : ‖Complex.log (f r)‖ ≤ |Real.log ‖f r‖| + |arg (f r)| := by
    have := Complex.norm_le_abs_re_add_abs_im (Complex.log (f r))
    rwa [log_re, log_im] at this
  have a5 := Complex.abs_arg_le_pi (f r)
  have a6 : 0 ≤ r * (|M| + m⁻¹ + π) := by positivity
  rw [pow_one]
  linarith

/-- `e^{−zr}f(r)` is integrable on `(δ, ∞)` and tends to `0`, `ℜz > 0`. -/
theorem RayGrowth.exp_decay (hf : RayGrowth δ f) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun r : ℝ => cexp (-(z * r)) * f r) (Ioi δ) ∧
    Tendsto (fun r : ℝ => cexp (-(z * r)) * f r) atTop (𝓝 0) := by
  obtain ⟨hc, C, N, hC, h⟩ := hf
  have hO : (fun r : ℝ => cexp (-(z * r)) * f r) =O[atTop] fun r => Real.exp (-(z.re / 2) * r) := by
    have h1 : (fun r : ℝ => cexp (-(z * r)) * f r) =O[atTop] fun r => Real.exp (-(z.re * r)) * r ^ N := by
      refine Asymptotics.IsBigO.of_bound (C * 2 ^ N) ?_
      filter_upwards [eventually_ge_atTop δ, eventually_ge_atTop 1] with r hr hr1
      have h0 : 0 ≤ r := by linarith
      rw [norm_mul, Complex.norm_exp, Real.norm_of_nonneg (by positivity)]
      have e : (-(z * r)).re = -(z.re * r) := by simp
      rw [e]
      calc Real.exp (-(z.re * r)) * ‖f r‖ ≤ Real.exp (-(z.re * r)) * (C * (2 * r) ^ N) := by
            refine mul_le_mul_of_nonneg_left ((h r hr).trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC
        _ = _ := by rw [mul_pow]; ring
    refine h1.trans ?_
    have h2 := (Asymptotics.isBigO_refl (fun r : ℝ => Real.exp (-(z.re * r))) atTop).mul
      (isLittleO_pow_exp_pos_mul_atTop N (half_pos hz)).isBigO
    refine h2.congr_right fun r => ?_
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun r : ℝ => cexp (-(z * r)) * f r) (Ici δ) := ContinuousOn.mul (by fun_prop) hc
    exact (integrableOn_Ici_iff_integrableOn_Ioi).1 (LocallyIntegrableOn.integrableOn_of_isBigO_atTop
      (hcont.locallyIntegrableOn measurableSet_Ici) hO ⟨Ioi (0 : ℝ), Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 (half_pos hz)⟩)
  · refine hO.trans_tendsto ?_
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hz))
    refine this.congr fun r => ?_
    simp [neg_mul]

end RayGrowth

/-! ### Loops from `i∞` -/

/-- `∫_{i∞}^{(a+)}`, for an integrand `f(r, θ)` at the point `t = a + re^{iθ}`: down the ray `ph(t − a) = ½π` from `i∞` to
`a + iδ`, once around the circle `|t − a| = δ` in the positive sense (`½π ≤ θ ≤ ½π + 2π`), and back to `i∞` along the ray. The
integrand may depend on `θ` itself, not only on `t`, so that it can be continuous along the loop although it is many-valued in `t`. -/
noncomputable def loopI (δ : ℝ) (f : ℝ → ℝ → ℂ) : ℂ :=
  -(∫ r in Ioi δ, f r (π / 2) * I) + (∫ θ in (π / 2)..(π / 2 + 2 * π), f δ θ * (I * δ * cexp (θ * I))) +
    ∫ r in Ioi δ, f r (π / 2 + 2 * π) * I

theorem cexp_half_pi_loop : cexp (((π / 2 : ℝ) : ℂ) * I) = I ∧ cexp (((π / 2 + 2 * π : ℝ) : ℂ) * I) = I := by
  have h : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by push_cast; exact Complex.exp_pi_div_two_mul_I
  refine ⟨h, ?_⟩
  rw [show ((π / 2 + 2 * π : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add, h,
    Complex.exp_two_pi_mul_I, mul_one]

theorem integral_circle_shift (a : ℂ) (δ : ℝ) (g : ℂ → ℂ) :
    ∫ θ in (π / 2)..(π / 2 + 2 * π), g (a + δ * cexp (θ * I)) * (I * δ * cexp (θ * I)) = ∮ t in C(a, δ), g t := by
  have hp : Function.Periodic (fun θ : ℝ => g (a + δ * cexp (θ * I)) * (I * δ * cexp (θ * I))) (2 * π) := fun θ => by
    have : cexp (((θ + 2 * π : ℝ) : ℂ) * I) = cexp (θ * I) := by
      rw [show ((θ + 2 * π : ℝ) : ℂ) * I = θ * I + 2 * π * I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,
        mul_one]
    beta_reduce
    rw [this]
  rw [hp.intervalIntegral_add_eq (π / 2) 0, zero_add, circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [deriv_circleMap, circleMap, circleMap, smul_eq_mul]
  ring

theorem cexp_ray (a z : ℂ) (r : ℝ) : cexp (I * z * (a + r * I)) = cexp (I * z * a) * cexp (-(z * r)) := by
  rw [← Complex.exp_add]; congr 1; linear_combination (z * r) * I_sq

theorem RayGrowth.exp_ray {δ : ℝ} {f : ℝ → ℂ} (hf : RayGrowth δ f) (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun r : ℝ => cexp (I * z * (a + r * I)) * f r) (Ioi δ) ∧
    Tendsto (fun r : ℝ => cexp (I * z * (a + r * I)) * f r) atTop (𝓝 0) := by
  have h := hf.exp_decay hz
  have e : (fun r : ℝ => cexp (I * z * (a + r * I)) * f r) = fun r : ℝ => cexp (I * z * a) * (cexp (-(z * r)) * f r) := by
    funext r; rw [cexp_ray, mul_assoc]
  rw [e]
  refine ⟨h.1.const_mul _, ?_⟩
  simpa only [mul_zero] using h.2.const_mul (cexp (I * z * a))

/-- `∫_{a+iδ}^{i∞} e^{izt}P_n(t)dt = −e^{iz(a+iδ)}S_n(a + iδ)`. -/
theorem integral_ray_legendre (n : ℕ) (a : ℂ) {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in Ioi δ, cexp (I * z * (a + r * I)) * (legendreC n).eval (a + r * I) * I =
      -(cexp (I * z * (a + δ * I)) * (legendreS (I * z) n).eval (a + δ * I)) := by
  have hz0 : I * z ≠ 0 := mul_ne_zero I_ne_zero fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hray := RayGrowth.ray hδ a I
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => cexp (I * z * (a + r * I)) * (legendreS (I * z) n).eval (a + r * I))
      (cexp (I * z * (a + r * I)) * (legendreC n).eval (a + r * I) * I) r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => a + r * I) I r := by
      simpa using ((hasDerivAt_id r).ofReal_comp.mul_const I).const_add a
    exact (hasDerivAt_exp_mul_legendreS hz0 n (a + r * I)).comp r h1
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) (((hray.poly hδ _).exp_ray a hz).1.mul_const I)
    ((hray.poly hδ _).exp_ray a hz).2, zero_sub]

/-- The loop `∫_{i∞}^{(a+)} e^{izt}(½σP_n(t)ln(t − a) + H(t))dt = −σπi e^{iza}S_n(a)`, `ln(t − a) = ln r + iθ` continuous along the
loop, `H` holomorphic in the disk; the integrals along the rays converge absolutely. -/
theorem loopI_log (n : ℕ) (a σ : ℂ) {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.closedBall a δ)) (hG : RayGrowth δ fun r => H (a + r * I)) {f : ℝ → ℝ → ℂ}
    (hf : ∀ r θ, f r θ = cexp (I * z * (a + r * cexp (θ * I))) *
      (σ / 2 * (legendreC n).eval (a + r * cexp (θ * I)) * ((Real.log r : ℝ) + θ * I) + H (a + r * cexp (θ * I)))) :
    (IntegrableOn (fun r => f r (π / 2) * I) (Ioi δ) ∧ IntegrableOn (fun r => f r (π / 2 + 2 * π) * I) (Ioi δ)) ∧
    loopI δ f = -(σ * π * I) * (cexp (I * z * a) * (legendreS (I * z) n).eval a) := by
  have hz0 : I * z ≠ 0 := mul_ne_zero I_ne_zero fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hray := RayGrowth.ray hδ a I
  obtain ⟨e1, e2⟩ := cexp_half_pi_loop
  have hlog : RayGrowth δ fun r => ((Real.log r : ℝ) : ℂ) :=
    (RayGrowth.log (f := fun r : ℝ => (r : ℂ)) hδ (M := 0) hδ (by fun_prop)
      (fun r hr => Complex.ofReal_mem_slitPlane.2 (hδ.trans_le hr))
      (fun r hr => by rw [norm_real, Real.norm_of_nonneg (hδ.trans_le hr).le]; exact hr)
      (fun r hr => by rw [norm_real, Real.norm_of_nonneg (hδ.trans_le hr).le, zero_add])).congr
      fun r hr => ofReal_log (hδ.trans_le hr).le
  set F : ℂ → ℂ := fun t => cexp (I * z * t) * (legendreS (I * z) n).eval t with hF
  have hFd : ∀ t, HasDerivAt F (cexp (I * z * t) * (legendreC n).eval t) t := hasDerivAt_exp_mul_legendreS hz0 n
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hFd t).continuousAt
  -- the rays
  have hleg : ∀ θ : ℝ, cexp (θ * I) = I → IntegrableOn (fun r => f r θ * I) (Ioi δ) := fun θ hθ => by
    have h := (((((RayGrowth.const δ (σ / 2)).mul hδ (hray.poly hδ (legendreC n))).mul hδ
      (hlog.add hδ (RayGrowth.const δ (θ * I)))).add hδ hG).exp_ray a hz).1.mul_const I
    refine IntegrableOn.congr_fun h (fun r _ => ?_) measurableSet_Ioi
    rw [hf, hθ]
  have i1 := hleg _ e1
  have i2 := hleg _ e2
  have hP := ((hray.poly hδ (legendreC n)).exp_ray a hz).1.mul_const I
  have hB : ∫ r in Ioi δ, f r (π / 2 + 2 * π) * I = (∫ r in Ioi δ, f r (π / 2) * I) + σ * π * I * -F (a + δ * I) := by
    rw [hF, ← integral_ray_legendre n a hz hδ, ← integral_const_mul, ← integral_add i1 (hP.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    beta_reduce
    rw [hf, hf, e1, e2]
    push_cast
    ring
  -- the circle
  set c : ℝ → ℂ := fun θ => a + δ * cexp (θ * I) with hc
  have hcd : ∀ θ : ℝ, HasDerivAt c (I * δ * cexp (θ * I)) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ := by simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
    exact ((h1.cexp.const_mul (δ : ℂ)).const_add a).congr_deriv (by ring)
  have hcc : Continuous c := by rw [hc]; fun_prop
  have hcb : ∀ θ, c θ ∈ Metric.closedBall a δ := fun θ => by
    rw [mem_closedBall_iff_norm, hc]
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hδ]
  have hΦ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => σ / 2 * F (c θ) * ((Real.log δ : ℝ) + θ * I))
      (σ / 2 * (cexp (I * z * c θ) * (legendreC n).eval (c θ) * (I * δ * cexp (θ * I))) * ((Real.log δ : ℝ) + θ * I) +
        σ / 2 * F (c θ) * I) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => ((Real.log δ : ℝ) : ℂ) + θ * I) I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add ((Real.log δ : ℝ) : ℂ)
    exact (((hFd (c θ)).comp θ (hcd θ)).const_mul (σ / 2)).mul h1
  have hEH : DifferentiableOn ℂ (fun t => cexp (I * z * t) * H t) (Metric.closedBall a δ) :=
    DifferentiableOn.mul (by fun_prop) hH
  have hEHc : Continuous fun θ => cexp (I * z * c θ) * H (c θ) * (I * δ * cexp (θ * I)) :=
    (hEH.continuousOn.comp_continuous hcc hcb).mul (by fun_prop)
  have hΦc : Continuous fun θ : ℝ =>
      σ / 2 * (cexp (I * z * c θ) * (legendreC n).eval (c θ) * (I * δ * cexp (θ * I))) * ((Real.log δ : ℝ) + θ * I) +
        σ / 2 * F (c θ) * I := by
    have := (legendreC n).continuous.comp hcc
    have := hFc.comp hcc
    fun_prop
  have hFI : Continuous fun θ => F (c θ) * I := (hFc.comp hcc).mul continuous_const
  have s1 : ∫ θ in (π / 2)..(π / 2 + 2 * π), F (c θ) * I = 2 * π * I * F a := by
    have h := integral_circle_shift a δ (fun t => (t - a)⁻¹ • F t)
    rw [DifferentiableOn.circleIntegral_sub_inv_smul (fun t _ => (hFd t).differentiableAt.differentiableWithinAt)
      (Metric.mem_ball_self hδ), smul_eq_mul] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
    have he := Complex.exp_ne_zero (θ * I)
    simp only [hc, add_sub_cancel_left, smul_eq_mul]
    field_simp
  have s2 : ∫ θ in (π / 2)..(π / 2 + 2 * π), cexp (I * z * c θ) * H (c θ) * (I * δ * cexp (θ * I)) = 0 := by
    rw [hc, integral_circle_shift a δ (fun t => cexp (I * z * t) * H t)]
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hδ.le countable_empty hEH.continuousOn fun t ht =>
      (hEH t (Metric.ball_subset_closedBall ht.1)).differentiableAt (Metric.closedBall_mem_nhds_of_mem ht.1)
  have s3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hΦ θ) (hΦc.intervalIntegrable (π / 2) (π / 2 + 2 * π))
  have hC : ∫ θ in (π / 2)..(π / 2 + 2 * π), f δ θ * (I * δ * cexp (θ * I)) =
      σ * π * I * F (a + δ * I) - σ * π * I * F a := by
    have e : ∀ θ : ℝ, f δ θ * (I * δ * cexp (θ * I)) =
        (σ / 2 * (cexp (I * z * c θ) * (legendreC n).eval (c θ) * (I * δ * cexp (θ * I))) * ((Real.log δ : ℝ) + θ * I) +
          σ / 2 * F (c θ) * I) - σ / 2 * (F (c θ) * I) + cexp (I * z * c θ) * H (c θ) * (I * δ * cexp (θ * I)) := fun θ => by
      rw [hf]; ring
    have hF2 : Continuous fun θ => σ / 2 * (F (c θ) * I) := continuous_const.mul hFI
    have hS : Continuous fun θ : ℝ =>
        (σ / 2 * (cexp (I * z * c θ) * (legendreC n).eval (c θ) * (I * δ * cexp (θ * I))) * ((Real.log δ : ℝ) + θ * I) +
          σ / 2 * F (c θ) * I) - σ / 2 * (F (c θ) * I) := hΦc.sub hF2
    simp only [e]
    rw [intervalIntegral.integral_add (hS.intervalIntegrable _ _) (hEHc.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hΦc.intervalIntegrable _ _) (hF2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, s1, s2, s3]
    simp only [hc, e1, e2]
    push_cast
    ring
  refine ⟨⟨i1, i2⟩, ?_⟩
  rw [loopI, hB, hC]
  ring

/-! ### `Q_n` along the loops -/

/-- `Q_n(t)` at `t = 1 + re^{iθ}`, continued along the loop around `t = 1`: `ln((t + 1)/(t − 1))` is replaced by
`ln(t + 1) − (ln r + iθ)`. For `θ = ½π` it is the principal value (`legendreQOne_start`). -/
noncomputable def legendreQOne (n : ℕ) (r θ : ℝ) : ℂ :=
  1 / 2 * (legendreC n).eval (1 + r * cexp (θ * I)) * (log (1 + r * cexp (θ * I) + 1) - ((Real.log r : ℝ) + θ * I)) -
    (legendreW n).eval (1 + r * cexp (θ * I))

/-- `Q_n(t)` at `t = −1 + re^{iθ}`, continued along the loop around `t = −1`: `ln((t + 1)/(t − 1))` is replaced by
`ln r + iθ − πi − ln(1 − t)`. For `θ = ½π` it is the principal value (`legendreQNegOne_start`). -/
noncomputable def legendreQNegOne (n : ℕ) (r θ : ℝ) : ℂ :=
  1 / 2 * (legendreC n).eval (-1 + r * cexp (θ * I)) *
      ((Real.log r : ℝ) + θ * I - π * I - log (1 - (-1 + r * cexp (θ * I)))) -
    (legendreW n).eval (-1 + r * cexp (θ * I))

theorem log_ofReal_mul_I_eq {r : ℝ} (hr : 0 < r) : log (r * I) = (Real.log r : ℝ) + (π / 2 : ℝ) * I := by
  rw [Complex.log_ofReal_mul hr I_ne_zero, log_I]; push_cast; ring

/-- The loop around `1` starts with the principal value of `Q_n` and ends with `Q_n − πiP_n`. -/
theorem legendreQOne_start (n : ℕ) {r : ℝ} (hr : 0 < r) : legendreQOne n r (π / 2) = legendreQ n (1 + r * I) ∧
    legendreQOne n r (π / 2 + 2 * π) = legendreQ n (1 + r * I) - π * I * (legendreC n).eval (1 + r * I) := by
  have hrI : (r : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') I_ne_zero
  have h2 : (1 + r * I + 1 : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have hl : log ((1 + r * I + 1) / (1 + r * I - 1)) = log (1 + r * I + 1) - ((Real.log r : ℝ) + (π / 2 : ℝ) * I) := by
    rw [show (1 + r * I - 1 : ℂ) = r * I by ring, ← log_ofReal_mul_I_eq hr]
    have a1 : (log (1 + r * I + 1 : ℂ)).im = arg (1 + r * I + 1) := log_im _
    have a2 : 0 ≤ arg (1 + r * I + 1 : ℂ) := arg_nonneg_iff.2 (by simp [hr.le])
    have a3 : arg (1 + r * I + 1 : ℂ) < π / 2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by norm_num)))).2
    have a4 : (log (r * I)).im = π / 2 := by rw [log_ofReal_mul_I_eq hr]; simp
    rw [← Complex.log_exp (x := log (1 + r * I + 1) - log (r * I)) (by rw [sub_im, a1, a4]; linarith [Real.pi_pos])
      (by rw [sub_im, a1, a4]; linarith [Real.pi_pos]), Complex.exp_sub, Complex.exp_log h2, Complex.exp_log hrI]
  obtain ⟨e1, e2⟩ := cexp_half_pi_loop
  rw [legendreQOne, legendreQOne, e1, e2, legendreQ, hl]
  refine ⟨rfl, ?_⟩
  push_cast
  ring

/-- The loop around `−1` starts with the principal value of `Q_n` and ends with `Q_n + πiP_n`. -/
theorem legendreQNegOne_start (n : ℕ) {r : ℝ} (hr : 0 < r) : legendreQNegOne n r (π / 2) = legendreQ n (-1 + r * I) ∧
    legendreQNegOne n r (π / 2 + 2 * π) = legendreQ n (-1 + r * I) + π * I * (legendreC n).eval (-1 + r * I) := by
  have hrI : (r : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') I_ne_zero
  have h2 : (1 - (-1 + r * I) : ℂ) ≠ 0 := fun h => by
    have := congrArg re h; norm_num at this
  have hl : log ((-1 + r * I + 1) / (-1 + r * I - 1)) =
      (Real.log r : ℝ) + (π / 2 : ℝ) * I - π * I - log (1 - (-1 + r * I)) := by
    have e : (-1 + r * I + 1) / (-1 + r * I - 1) = (r * I) / -(1 - (-1 + r * I)) := by congr 1 <;> ring
    rw [e, ← log_ofReal_mul_I_eq hr]
    have a1 : (log (1 - (-1 + r * I) : ℂ)).im = arg (1 - (-1 + r * I)) := log_im _
    have a2 : arg (1 - (-1 + r * I) : ℂ) < 0 := arg_neg_iff.2 (by simp [hr])
    have a3 : -(π / 2) < arg (1 - (-1 + r * I) : ℂ) :=
      (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by norm_num)))).1
    have a4 : (log (r * I)).im = π / 2 := by rw [log_ofReal_mul_I_eq hr]; simp
    have a5 : (log (r * I) - π * I - log (1 - (-1 + r * I))).im = π / 2 - π - arg (1 - (-1 + r * I)) := by
      rw [sub_im, sub_im, a1, a4]; simp
    rw [← Complex.log_exp (x := log (r * I) - π * I - log (1 - (-1 + r * I))) (by rw [a5]; linarith [Real.pi_pos])
      (by rw [a5]; linarith [Real.pi_pos]), Complex.exp_sub, Complex.exp_sub, Complex.exp_log h2, Complex.exp_log hrI,
      Complex.exp_pi_mul_I]
    congr 1
    field_simp
  obtain ⟨e1, e2⟩ := cexp_half_pi_loop
  rw [legendreQNegOne, legendreQNegOne, e1, e2, legendreQ, hl]
  refine ⟨rfl, ?_⟩
  push_cast
  ring

theorem re_pos_of_norm_sub_lt {t : ℂ} (h : ‖t‖ < 2) : 0 < (2 + t).re := by
  have := neg_abs_le t.re
  have := abs_re_le_norm t
  simp only [add_re, re_ofNat]; linarith

/-- Both continuations are continuous along the circles of radius `r < 2`. -/
theorem continuous_legendreQ_loops (n : ℕ) {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    Continuous (legendreQOne n r) ∧ Continuous (legendreQNegOne n r) := by
  have hn : ∀ θ : ℝ, ‖(r : ℂ) * cexp (θ * I)‖ < 2 := fun θ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]; exact hr2
  have p : ∀ (q : ℂ[X]) (a : ℂ), Continuous fun θ : ℝ => q.eval (a + r * cexp (θ * I)) := fun q a =>
    q.continuous.comp (by fun_prop)
  have l1 : Continuous fun θ : ℝ => log (1 + r * cexp (θ * I) + 1) := Continuous.clog (by fun_prop) fun θ =>
    mem_slitPlane_iff.2 (Or.inl (by
      rw [show (1 + r * cexp (θ * I) + 1 : ℂ) = 2 + r * cexp (θ * I) by ring]; exact re_pos_of_norm_sub_lt (hn θ)))
  have l2 : Continuous fun θ : ℝ => log (1 - (-1 + r * cexp (θ * I))) := Continuous.clog (by fun_prop) fun θ =>
    mem_slitPlane_iff.2 (Or.inl (by
      rw [show (1 - (-1 + r * cexp (θ * I)) : ℂ) = 2 + -(r * cexp (θ * I)) by ring]
      exact re_pos_of_norm_sub_lt (by rw [norm_neg]; exact hn θ)))
  have p1 := p (legendreC n) 1
  have p2 := p (legendreC n) (-1)
  have p3 := p (legendreW n) 1
  have p4 := p (legendreW n) (-1)
  constructor
  · unfold legendreQOne; fun_prop
  · unfold legendreQNegOne; fun_prop

/-! ### Values of the primitive -/

/-- `e^{iz}S_n(1) = iⁿ𝗁⁽¹⁾_n(z)`, `e^{−iz}S_n(−1) = −iⁿ𝗁⁽²⁾_n(z)`. -/
theorem exp_mul_legendreS_eval (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    cexp (I * z * 1) * (legendreS (I * z) n).eval 1 = I ^ n * sphH1 n z ∧
    cexp (I * z * -1) * (legendreS (I * z) n).eval (-1) = -(I ^ n * sphH2 n z) := by
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have hm : ((-I : ℂ) ^ (n + 1))⁻¹ = I ^ (n + 1) := by rw [← inv_pow, inv_neg, inv_I, neg_neg]
  have hsq : (I : ℂ) ^ n * I ^ n = (-1) ^ n := by rw [← mul_pow, I_mul_I]
  have e : (I * z)⁻¹ = -I / z := by rw [mul_inv, inv_I]; ring
  rw [(legendreS_eval _ n).1, (legendreS_eval _ n).2, sphH1_eq_sphT n hz, sphH2_eq_sphT n hz, hm, e, mul_one,
    show -(-I / z) = I / z by ring, show I * z * -1 = -(I * z) by ring, pow_succ, mul_inv, inv_I]
  constructor
  · field_simp
  · rw [← hsq]; ring

theorem intervalIntegral_exp_legendre (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∫ t in (-1 : ℝ)..1, cexp (I * z * t) * (legendreC n).eval (t : ℂ) = 2 * I ^ n * sphJ n z := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => cexp (I * z * t) * (legendreS (I * z) n).eval (t : ℂ))
      (cexp (I * z * t) * (legendreC n).eval (t : ℂ)) t := fun t _ =>
    (hasDerivAt_exp_mul_legendreS (mul_ne_zero I_ne_zero hz) n t).comp_ofReal
  have hc : Continuous fun t : ℝ => cexp (I * z * t) * (legendreC n).eval (t : ℂ) := by
    have := (legendreC n).continuous.comp continuous_ofReal
    fun_prop
  have h := exp_mul_legendreS_eval n hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  push_cast
  rw [h.1, h.2, (dlmf_10_47_10 n hz).1, (dlmf_10_47_10 n hz).2]
  ring

/-! ### The formulas -/

/-- **DLMF 10.54.1**, for every `z`. -/
theorem dlmf_10_54_1 (n : ℕ) (z : ℂ) : sphJ n z = z ^ n / (2 ^ (n + 1) * (n ! : ℂ)) *
    ∫ θ in (0 : ℝ)..π, Complex.cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * n + 1) := by
  have hc : Continuous fun z : ℂ => z ^ n / (2 ^ (n + 1) * (n ! : ℂ)) *
      ∫ θ in (0 : ℝ)..π, Complex.cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * n + 1) :=
    ((continuous_pow n).div_const _).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 π)
  refine eq_of_eq_off_zero (continuous_sphJ n) hc (fun z hz => ?_) z
  have hs := sqrt_pi_ne_zero_complex
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h := dlmf_10_9_4_theta (ν := (n : ℂ) + 1 / 2) (by simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) z
  have e : ∀ θ : ℝ, ((Real.sin θ : ℝ) : ℂ) ^ (2 * ((n : ℂ) + 1 / 2)) = ((Real.sin θ : ℝ) : ℂ) ^ (2 * n + 1) := fun θ => by
    rw [show 2 * ((n : ℂ) + 1 / 2) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  simp only [e] at h
  rw [(dlmf_10_47_3 n hz).1, h, show (n : ℂ) + 1 / 2 + 1 / 2 = n + 1 by ring, Complex.Gamma_nat_eq_factorial]
  have h2 := sphPre_mul hz (n : ℤ)
  rw [Int.cast_natCast, zpow_natCast] at h2
  generalize (∫ θ in (0 : ℝ)..π, Complex.cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * n + 1)) = J
  rw [show sphPre z * ((1 / 2 * z) ^ ((n : ℂ) + 1 / 2) / (((√π : ℝ) : ℂ) * (n ! : ℂ)) * J) =
    sphPre z * (1 / 2 * z) ^ ((n : ℂ) + 1 / 2) / (((√π : ℝ) : ℂ) * (n ! : ℂ)) * J by ring, h2, mul_pow, pow_succ, one_div_pow]
  field_simp

/-- **DLMF 10.54.2**, for every `z`. -/
theorem dlmf_10_54_2 (n : ℕ) (z : ℂ) : sphJ n z = (-I) ^ n / 2 *
    ∫ θ in (0 : ℝ)..π, cexp (I * z * Real.cos θ) * ((legendrePoly n).eval (Real.cos θ) : ℝ) * Real.sin θ := by
  have hsub : ∀ z : ℂ, ∫ θ in (0 : ℝ)..π, cexp (I * z * Real.cos θ) * ((legendrePoly n).eval (Real.cos θ) : ℝ) * Real.sin θ =
      ∫ t in (-1 : ℝ)..1, cexp (I * z * t) * (legendreC n).eval (t : ℂ) := fun z => by
    have hg : Continuous fun t : ℝ => cexp (I * z * t) * (legendreC n).eval (t : ℂ) := by
      have := (legendreC n).continuous.comp continuous_ofReal
      fun_prop
    have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := π) (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (fun θ _ => Real.hasDerivAt_cos θ) (by fun_prop) hg.continuousOn
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at h
    rw [← neg_neg (∫ t in (-1 : ℝ)..1, cexp (I * z * t) * (legendreC n).eval (t : ℂ)), ← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Function.comp, legendreC_eval_ofReal, real_smul, ofReal_neg]
    ring
  simp only [hsub]
  have hP := (legendreC n).continuous
  have hc : Continuous fun z : ℂ => (-I) ^ n / 2 * ∫ t in (-1 : ℝ)..1, cexp (I * z * t) * (legendreC n).eval (t : ℂ) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) (-1) 1)
  refine eq_of_eq_off_zero (continuous_sphJ n) hc (fun z hz => ?_) z
  have hI : (-I : ℂ) ^ n * I ^ n = 1 := by rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [intervalIntegral_exp_legendre n hz]
  linear_combination (-sphJ n z) * hI

/-- **DLMF 10.54.3**, `|ph z| < ½π`; the integral converges absolutely. -/
theorem dlmf_10_54_3 (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => cexp (-(z * t)) * ((legendrePoly n).eval t : ℝ)) (Ioi 1) ∧
    sphK n z = π / 2 * ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * ((legendrePoly n).eval t : ℝ) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hid : RayGrowth 1 fun r => (r : ℂ) := (RayGrowth.ray one_pos 0 1).congr fun r _ => by ring
  have hP := (hid.poly one_pos (legendreC n)).exp_decay hz
  have hS := (hid.poly one_pos (legendreS (-z) n)).exp_decay hz
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(z * t)) * (legendreS (-z) n).eval (t : ℂ))
      (cexp (-(z * t)) * (legendreC n).eval (t : ℂ)) t := fun t => by
    simpa only [neg_mul] using (hasDerivAt_exp_mul_legendreS (neg_ne_zero.2 hz0) n t).comp_ofReal
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hP.1 hS.2
  simp only [← legendreC_eval_ofReal]
  refine ⟨hP.1, ?_⟩
  rw [h, ofReal_one, (legendreS_eval _ n).1, sphK_eq_sphT n hz0, inv_neg, neg_neg, mul_one, one_div]
  ring

/-- `(t + 1)/(t − 1)` on and outside a circle `|t| = R > 1`. -/
theorem not_mem_cut_of_one_lt_norm {t : ℂ} (h : 1 < ‖t‖) : ¬(t.im = 0 ∧ -1 ≤ t.re ∧ t.re ≤ 1) := fun ⟨h1, h2, h3⟩ => by
  have : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [h1])
  rw [this, norm_real, Real.norm_eq_abs] at h
  linarith [abs_le.2 ⟨h2, h3⟩]

/-- The integrand of 10.54.4 is integrable along the rays. -/
theorem integrableOn_legendreQ_ray (n : ℕ) {z : ℂ} (hz : 0 < z.re) {R : ℝ} (hR : 1 < R) :
    IntegrableOn (fun r : ℝ => cexp (I * z * (r * I)) * legendreQ n (r * I)) (Ioi R) := by
  have hR0 : 0 < R := one_pos.trans hR
  have hray : RayGrowth R fun r => (r : ℂ) * I := (RayGrowth.ray hR0 0 I).congr fun r _ => by ring
  have hq : ∀ r ∈ Ici R, 1 < ‖(r : ℂ) * I‖ := fun r hr => by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (hR0.trans_le hr).le]; exact hR.trans_le hr
  have hn : ∀ r : ℝ, ‖((r : ℂ) * I + 1) / (r * I - 1)‖ = 1 := fun r => by
    have h1 : ‖(r : ℂ) * I + 1‖ = ‖(r : ℂ) * I - 1‖ := by
      rw [← norm_conj ((r : ℂ) * I + 1), ← norm_neg (conj _)]
      congr 1; simp; ring
    have h2 : (r : ℂ) * I - 1 ≠ 0 := fun h => by simpa using congrArg re h
    rw [norm_div, h1, div_self (norm_ne_zero_iff.2 h2)]
  have h2 : ∀ r : ℝ, (r : ℂ) * I - 1 ≠ 0 := fun r h => by simpa using congrArg re h
  have hl : RayGrowth R fun r => log (((r : ℂ) * I + 1) / (r * I - 1)) :=
    RayGrowth.log hR0 one_pos (M := 1) (by fun_prop (disch := exact fun r _ => h2 r))
      (fun r hr => add_one_div_sub_one_mem_slitPlane (not_mem_cut_of_one_lt_norm (hq r hr)))
      (fun r _ => (hn r).ge) (fun r hr => by rw [hn]; linarith [mem_Ici.1 hr])
  have h := ((((RayGrowth.const R (1 / 2)).mul hR0 (hray.poly hR0 (legendreC n))).mul hR0 hl).add hR0
    ((RayGrowth.const R (-1)).mul hR0 (hray.poly hR0 (legendreW n)))).exp_ray 0 hz
  refine IntegrableOn.congr_fun h.1 (fun r _ => ?_) measurableSet_Ioi
  rw [zero_add, legendreQ]; ring

/-- **DLMF 10.54.4**, `|ph z| < ½π`. The contour `(−1+, 1+)` from `i∞` is the loop with the circle `|t| = R`, `R > 1`, around both
points; there `Q_n` is single-valued, with its principal value. -/
theorem dlmf_10_54_4 (n : ℕ) {z : ℂ} (hz : 0 < z.re) {R : ℝ} (hR : 1 < R) :
    sphJ n z = (-I) ^ (n + 1) / (2 * π) *
      loopI R fun r θ => cexp (I * z * (r * cexp (θ * I))) * legendreQ n (r * cexp (θ * I)) := by
  have hR0 : 0 < R := one_pos.trans hR
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨e1, e2⟩ := cexp_half_pi_loop
  set F : ℂ → ℂ := fun t => cexp (I * z * t) * (legendreS (I * z) n).eval t with hF
  have hFd : ∀ t, HasDerivAt F (cexp (I * z * t) * (legendreC n).eval t) t :=
    hasDerivAt_exp_mul_legendreS (mul_ne_zero I_ne_zero hz0) n
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hFd t).continuousAt
  have hs : ∀ t ∈ Metric.sphere (0 : ℂ) R, 1 < ‖t‖ := fun t ht => by rw [mem_sphere_zero_iff_norm.1 ht]; exact hR
  have hne : ∀ a : ℂ, ‖a‖ = 1 → ∀ t ∈ Metric.sphere (0 : ℂ) R, t - a ≠ 0 := fun a ha t ht h => by
    have := hs t ht; rw [sub_eq_zero.1 h, ha] at this; exact lt_irrefl _ this
  -- the simple poles
  have hpole : ∀ a : ℂ, ‖a‖ = 1 → CircleIntegrable (fun t => (t - a)⁻¹ • F t) 0 R ∧
      (∮ t in C(0, R), (t - a)⁻¹ • F t) = 2 * π * I * F a := fun a ha => by
    refine ⟨ContinuousOn.circleIntegrable hR0.le (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) (hne a ha))
      hFc.continuousOn), ?_⟩
    rw [DifferentiableOn.circleIntegral_sub_inv_smul (fun t _ => (hFd t).differentiableAt.differentiableWithinAt)
      (by rw [mem_ball_zero_iff, ha]; exact hR), smul_eq_mul]
  -- the exact part
  set G : ℂ → ℂ := fun t => 1 / 2 * F t * log ((t + 1) / (t - 1)) with hG
  have hGd : ∀ t ∈ Metric.sphere (0 : ℂ) R, HasDerivAt G (1 / 2 * (cexp (I * z * t) * (legendreC n).eval t) *
      log ((t + 1) / (t - 1)) + 1 / 2 * ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t)) t := fun t ht => by
    have h1 : t - 1 ≠ 0 := hne 1 norm_one t ht
    have h2 : t + 1 ≠ 0 := by simpa using hne (-1) (by simp) t ht
    have hm := add_one_div_sub_one_mem_slitPlane (not_mem_cut_of_one_lt_norm (hs t ht))
    have hq : HasDerivAt (fun t : ℂ => (t + 1) / (t - 1)) ((1 * (t - 1) - (t + 1) * 1) / (t - 1) ^ 2) t :=
      ((hasDerivAt_id t).add_const 1).fun_div ((hasDerivAt_id t).sub_const 1) h1
    refine (((hFd t).const_mul (1 / 2)).mul (hq.clog hm)).congr_deriv ?_
    rw [sub_neg_eq_add, smul_eq_mul, smul_eq_mul]
    field_simp
  have hW : (∮ t in C(0, R), cexp (I * z * t) * (legendreW n).eval t) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR0.le countable_empty
      (Continuous.continuousOn (by have := (legendreW n).continuous; fun_prop)) fun t _ =>
        DifferentiableAt.mul (by fun_prop) (legendreW n).differentiableAt
  have hWi : CircleIntegrable (fun t => cexp (I * z * t) * (legendreW n).eval t) 0 R :=
    (Continuous.continuousOn (by have := (legendreW n).continuous; fun_prop)).circleIntegrable hR0.le
  have hp1 := hpole 1 norm_one
  have hp2 := hpole (-1) (by simp)
  have hE := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR0.le fun t ht => (hGd t ht).hasDerivWithinAt
  have hEi : CircleIntegrable (fun t => 1 / 2 * (cexp (I * z * t) * (legendreC n).eval t) *
      log ((t + 1) / (t - 1)) + 1 / 2 * ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t)) 0 R := by
    refine ContinuousOn.circleIntegrable hR0.le ?_
    have c1 : ContinuousOn (fun t : ℂ => log ((t + 1) / (t - 1))) (Metric.sphere 0 R) :=
      ContinuousOn.clog (ContinuousOn.div (by fun_prop) (by fun_prop) (hne 1 norm_one))
        fun t ht => add_one_div_sub_one_mem_slitPlane (not_mem_cut_of_one_lt_norm (hs t ht))
    have c2 := ((ContinuousOn.inv₀ (by fun_prop) (hne (-1) (by simp))).smul hFc.continuousOn).sub
      ((ContinuousOn.inv₀ (f := fun t : ℂ => t - 1) (by fun_prop) (hne 1 norm_one)).smul hFc.continuousOn)
    have c3 := (legendreC n).continuous
    exact (ContinuousOn.mul (by fun_prop) c1).add (continuousOn_const.mul c2)
  have hdi : CircleIntegrable (fun t => (t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t) 0 R := hp2.1.sub hp1.1
  have hC : (∮ t in C(0, R), cexp (I * z * t) * legendreQ n t) = π * I * (F 1 - F (-1)) := by
    have e : ∀ t, cexp (I * z * t) * legendreQ n t =
        (1 / 2 * (cexp (I * z * t) * (legendreC n).eval t) * log ((t + 1) / (t - 1)) +
          1 / 2 * ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t)) -
        (1 / 2 : ℂ) • ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t) - cexp (I * z * t) * (legendreW n).eval t := fun t => by
      rw [legendreQ, smul_eq_mul (1 / 2 : ℂ)]; ring
    have hdi2 : CircleIntegrable (fun t => (1 / 2 : ℂ) • ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t)) 0 R :=
      show CircleIntegrable ((1 / 2 : ℂ) • fun t => (t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t) 0 R from hdi.const_smul
    have hA : CircleIntegrable (fun t => (1 / 2 * (cexp (I * z * t) * (legendreC n).eval t) * log ((t + 1) / (t - 1)) +
        1 / 2 * ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t)) - (1 / 2 : ℂ) • ((t - -1)⁻¹ • F t - (t - 1)⁻¹ • F t)) 0 R :=
      hEi.sub hdi2
    simp only [e]
    rw [circleIntegral.integral_sub hA hWi, circleIntegral.integral_sub hEi hdi2, hE, hW,
      circleIntegral.integral_smul, circleIntegral.integral_sub hp2.1 hp1.1, hp1.2, hp2.2, smul_eq_mul]
    ring
  have hS := integral_circle_shift 0 R (fun t => cexp (I * z * t) * legendreQ n t)
  simp only [zero_add] at hS
  have hv := exp_mul_legendreS_eval n hz0
  have hF1 : F 1 = I ^ n * sphH1 n z := hv.1
  have hF2 : F (-1) = -(I ^ n * sphH2 n z) := hv.2
  have hI : (-I : ℂ) ^ (n + 1) * I ^ (n + 1) = 1 := by rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [loopI]
  simp only [e1, e2]
  rw [hS, hC, hF1, hF2, (dlmf_10_47_10 n hz0).1, (dlmf_10_47_10 n hz0).2]
  rw [pow_succ I] at hI
  field_simp
  linear_combination (-(2 * π * sphJ n z)) * hI

/-- **DLMF 10.54.5**, `|ph z| < ½π`: loops from `i∞` around `t = 1` and around `t = −1`, of any radius `δ < 2`. `Q_n` starts with its
principal value and is continued along the loop (`legendreQOne_start`, `legendreQNegOne_start`, `continuous_legendreQ_loops`). -/
theorem dlmf_10_54_5 (n : ℕ) {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2) :
    sphH1 n z = (-I) ^ (n + 1) / π *
      loopI δ (fun r θ => cexp (I * z * (1 + r * cexp (θ * I))) * legendreQOne n r θ) ∧
    sphH2 n z = (-I) ^ (n + 1) / π *
      loopI δ (fun r θ => cexp (I * z * (-1 + r * cexp (θ * I))) * legendreQNegOne n r θ) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hv := exp_mul_legendreS_eval n hz0
  have hI : (-I : ℂ) ^ (n + 1) * I ^ (n + 1) = 1 := by rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [pow_succ I] at hI
  constructor
  · have hH : DifferentiableOn ℂ (fun t => 1 / 2 * (legendreC n).eval t * log (t + 1) - (legendreW n).eval t)
        (Metric.closedBall 1 δ) := fun t ht => by
      have hm : t + 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
        rw [show t + 1 = 2 + (t - 1) by ring]
        exact re_pos_of_norm_sub_lt ((mem_closedBall_iff_norm.1 ht).trans_lt hδ2)))
      have hd : DifferentiableAt ℂ (fun t : ℂ => log (t + 1)) t := DifferentiableAt.clog (by fun_prop) hm
      exact ((((legendreC n).differentiableAt.const_mul _).mul hd).sub
        (legendreW n).differentiableAt).differentiableWithinAt
    have hray := RayGrowth.ray hδ 1 I
    have hl : RayGrowth δ fun r : ℝ => log ((1 + r * I : ℂ) + 1) := by
      refine RayGrowth.log hδ one_pos (M := 2) (by fun_prop) (fun r _ => mem_slitPlane_iff.2 (Or.inl (by norm_num)))
        (fun r _ => ?_) fun r hr => ?_
      · refine le_trans ?_ (abs_re_le_norm _); norm_num
      · rw [show (1 + r * I + 1 : ℂ) = 2 + r * I by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (hδ.trans_le hr).le]; norm_num
    have hG := ((((RayGrowth.const δ (1 / 2)).mul hδ (hray.poly hδ (legendreC n))).mul hδ hl).add hδ
      ((RayGrowth.const δ (-1)).mul hδ (hray.poly hδ (legendreW n)))).congr
        (g := fun r : ℝ => 1 / 2 * (legendreC n).eval (1 + r * I) * log ((1 + r * I : ℂ) + 1) -
          (legendreW n).eval (1 + r * I)) fun r _ => by ring
    have h := (loopI_log n 1 (-1) hz hδ hH hG
      (f := fun r θ => cexp (I * z * (1 + r * cexp (θ * I))) * legendreQOne n r θ)
      fun r θ => by rw [legendreQOne]; ring).2
    rw [h, hv.1]
    field_simp
    linear_combination (-sphH1 n z) * hI
  · have hH : DifferentiableOn ℂ (fun t => 1 / 2 * (legendreC n).eval t * (-(π * I) - log (1 - t)) - (legendreW n).eval t)
        (Metric.closedBall (-1) δ) := fun t ht => by
      have hm : 1 - t ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
        rw [show 1 - t = 2 + -(t - -1) by ring]
        exact re_pos_of_norm_sub_lt (by rw [norm_neg]; exact (mem_closedBall_iff_norm.1 ht).trans_lt hδ2)))
      have hd : DifferentiableAt ℂ (fun t : ℂ => log (1 - t)) t := DifferentiableAt.clog (by fun_prop) hm
      exact ((((legendreC n).differentiableAt.const_mul _).mul ((differentiableAt_const _).sub hd)).sub (legendreW n).differentiableAt).differentiableWithinAt
    have hray := RayGrowth.ray hδ (-1) I
    have hl : RayGrowth δ fun r : ℝ => log (1 - (-1 + r * I : ℂ)) := by
      refine RayGrowth.log hδ one_pos (M := 2) (by fun_prop) (fun r _ => mem_slitPlane_iff.2 (Or.inl (by norm_num)))
        (fun r _ => ?_) fun r hr => ?_
      · refine le_trans ?_ (abs_re_le_norm _); norm_num
      · rw [show (1 - (-1 + r * I) : ℂ) = 2 - r * I by ring]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (hδ.trans_le hr).le]; norm_num
    have hG := ((((RayGrowth.const δ (1 / 2)).mul hδ (hray.poly hδ (legendreC n))).mul hδ
      ((RayGrowth.const δ (-(π * I))).add hδ ((RayGrowth.const δ (-1)).mul hδ hl))).add hδ
      ((RayGrowth.const δ (-1)).mul hδ (hray.poly hδ (legendreW n)))).congr
        (g := fun r : ℝ => 1 / 2 * (legendreC n).eval (-1 + r * I) * (-(π * I) - log (1 - (-1 + r * I : ℂ))) -
          (legendreW n).eval (-1 + r * I)) fun r _ => by ring
    have h := (loopI_log n (-1) 1 hz hδ hH hG
      (f := fun r θ => cexp (I * z * (-1 + r * cexp (θ * I))) * legendreQNegOne n r θ)
      fun r θ => by rw [legendreQNegOne]; ring).2
    rw [h, hv.2]
    field_simp
    linear_combination (-sphH2 n z) * hI

end Azurite.DLMF
