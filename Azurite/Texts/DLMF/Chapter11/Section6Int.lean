/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section2
public import Azurite.Texts.DLMF.Chapter6.Section14
public import Azurite.Texts.DLMF.Chapter10.Section15
public import Azurite.Texts.DLMF.Chapter11.Section6

@[expose] public section

/-!
# DLMF §11.6(i): the integrals of `𝐊₀` and `𝐌₀`

* **11.6.3** (`dlmf_11_6_3`), `|ph z| ≤ π − δ`. The derivative of the difference of the two sides is the remainder of 11.6.1 for `ν = 0`, so the
  difference is `O(z^{−2m−2})` as soon as it tends to `0` on the positive axis (`isBigO_of_deriv_sector`: along the axis, then along an arc).
* The constant: `∫₀ˣ𝐊₀(t)dt = (2/π)∫₀^∞ (1 − e^{−xu})/(u(1 + u²)^½)du` by Fubini; subtracting `Ein(x) = ∫₀¹(1 − e^{−xu})/u du = ln x + γ + E₁(x)`
  leaves `ln 2` in the limit (`tendsto_struveKF`).
* **11.6.4** (`dlmf_11_6_4`), `|ph z| ≤ ½π − δ`: `∫₀ᶻ𝐌₀ = −½(∫₀^{−iz}𝐊₀ + ∫₀^{iz}𝐊₀)`.

The integrals `∫₀ᶻ` are along the segment, `struveKF z = ∫₀¹ z𝐊₀(zt)dt`; `𝐊₀` has a logarithmic singularity at `0`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### `∫₀ᶻ 𝐊₀(t)dt` -/

/-- `∫₀ᶻ 𝐊₀(t)dt` along the segment. -/
noncomputable def struveKF (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * struveK 0 (z * t)

/-- `∫₀ᶻ 𝐌₀(t)dt` along the segment. -/
noncomputable def struveMF (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * struveM 0 (z * t)

theorem exists_primitive_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) : ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z, HasDerivAt F (f z) z := by
  obtain ⟨F, hF⟩ := hf.isExactOn_univ
  exact ⟨fun z => F z - F 0, sub_self _, fun z => (hF z (mem_univ z)).sub_const _⟩

theorem hasDerivAt_log_mul {c w : ℂ} (hc : c ≠ 0) (h : c * w ∈ slitPlane) : HasDerivAt (fun w : ℂ => log (c * w)) (1 / w) w := by
  have hw : w ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero h)
  refine (((hasDerivAt_id w).const_mul c).clog h).congr_deriv ?_
  simp only [id]; field_simp

theorem ofReal_mul_mem_slitPlane' {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ slitPlane) : (t : ℂ) * w ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  rw [re_ofReal_mul, im_ofReal_mul]
  exact hw.imp (fun h => by positivity) fun h => mul_ne_zero ht.ne' h

/-- `𝐊₀(z) = A(z) − (2/π)ln(½z)J₀(z)`, `A` entire. -/
theorem struveK_zero_log : ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ z : ℂ, z ≠ 0 → struveK 0 z = A z - 2 / π * (log (1 / 2 * z) * besselJ 0 z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hB : Differentiable ℂ (qser (besselCD 0)) := fun z => ((besselCD_entire 0).hasDerivAt_qser z).differentiableAt
  have hH := (differentiable_struve_nat 0).1
  rw [Nat.cast_zero] at hH
  refine ⟨fun z => struveH 0 z - 2 / π * qser (besselCD 0) z, hH.sub (hB.const_mul _), fun z hz => ?_⟩
  have h1 := (dlmf_10_15_5 hz).1
  rw [(hasDerivAt_besselJ_nu 0 hz).deriv, cpow_zero, one_mul] at h1
  have h2 : besselY 0 z = 2 / π * (log (1 / 2 * z) * besselJ 0 z + qser (besselCD 0) z) := by
    have h3 : log (1 / 2 * z) * besselJ 0 z + qser (besselCD 0) z = π / 2 * besselY 0 z := by rw [← h1]
    rw [h3]; field_simp
  rw [struveK, h2]; ring

theorem log_half_mul_mul_ofReal {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) : log (1 / 2 * (z * t)) = Real.log t + log (1 / 2 * z) := by
  rw [show 1 / 2 * (z * t) = (t : ℂ) * (1 / 2 * z) by ring, log_ofReal_mul ht (half_mul_ne_zero hz)]

theorem differentiable_besselJ_zero : Differentiable ℂ (besselJ 0) := by
  have h := dlmf_10_2_2_entire_int 0
  rwa [Int.cast_zero] at h

theorem intervalIntegrable_struveK_zero {z : ℂ} (hz : z ≠ 0) : IntervalIntegrable (fun t : ℝ => struveK 0 (z * t)) volume 0 1 := by
  obtain ⟨A, hA, h⟩ := struveK_zero_log
  have hJ := differentiable_besselJ_zero.continuous
  have hAc := hA.continuous
  have h0 : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  have h1 : IntervalIntegrable (fun t : ℝ => (Real.log t : ℂ)) volume 0 1 := ⟨h0.1.ofReal, h0.2.ofReal⟩
  have h2 : IntervalIntegrable (fun t : ℝ => A (z * t) - 2 / π * (((Real.log t : ℂ) * besselJ 0 (z * t)) + log (1 / 2 * z) * besselJ 0 (z * t))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _).sub (((h1.mul_continuousOn (by fun_prop)).add (Continuous.intervalIntegrable (by fun_prop) _ _)).const_mul _)
  refine h2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_))
  rw [uIoc_of_le zero_le_one] at ht
  have h3 := h (z * t) (mul_ne_zero hz (ofReal_ne_zero.2 ht.1.ne'))
  rw [log_half_mul_mul_ofReal hz ht.1] at h3
  simp only
  rw [h3]; ring

/-- `d/dz ∫₀ᶻ𝐊₀ = 𝐊₀(z)`, `|ph z| < π`. -/
theorem hasDerivAt_struveKF {z : ℂ} (hz : z ∈ slitPlane) : HasDerivAt struveKF (struveK 0 z) z := by
  obtain ⟨A, hA, h⟩ := struveK_zero_log
  obtain ⟨Ap, hA0, hAp⟩ := exists_primitive_zero hA
  obtain ⟨Jp, hJ0, hJp⟩ := exists_primitive_zero differentiable_besselJ_zero
  have hJd : Differentiable ℂ Jp := fun w => (hJp w).differentiableAt
  have hD : Differentiable ℂ (dslope Jp 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]; exact hJd.differentiableOn
  obtain ⟨Q, hQ0, hQ⟩ := exists_primitive_zero hD
  have hJD : ∀ w, Jp w = w * dslope Jp 0 w := fun w => by
    have h1 := sub_smul_dslope Jp 0 w
    rw [hJ0, sub_zero, sub_zero, smul_eq_mul] at h1; exact h1.symm
  set P : ℂ → ℂ := fun w => Ap w - 2 / π * (log (1 / 2 * w) * Jp w - Q w) with hP
  have hPd : ∀ w ∈ slitPlane, HasDerivAt P (struveK 0 w) w := fun w hw => by
    have hw0 := slitPlane_ne_zero hw
    have hl : HasDerivAt (fun w : ℂ => log (1 / 2 * w)) (1 / w) w := hasDerivAt_log_mul (by norm_num) (by
      have h1 := ofReal_mul_mem_slitPlane' (t := 1 / 2) (by norm_num) hw
      push_cast at h1; exact h1)
    refine ((hAp w).sub (((hl.mul (hJp w)).sub (hQ w)).const_mul (2 / π : ℂ))).congr_deriv ?_
    rw [h w hw0, hJD w]; field_simp; ring
  have hF : ∀ w ∈ slitPlane, struveKF w = P w := fun w hw => by
    have hw0 := slitPlane_ne_zero hw
    have hray : ∀ t : ℝ, 0 < t → w * t ∈ slitPlane := fun t ht => by
      rw [mem_slitPlane_iff] at hw ⊢
      rw [mul_comm, re_ofReal_mul, im_ofReal_mul]
      exact hw.imp (fun h => by positivity) fun h => mul_ne_zero ht.ne' h
    have hin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => w * (t : ℂ)) w t := fun t => by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul w
    have hlim0 : Tendsto (fun t : ℝ => P (w * t)) (𝓝[>] 0) (𝓝 0) := by
      have c1 : Tendsto (fun t : ℝ => w * (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => w * (t : ℂ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have cA : Tendsto (fun t : ℝ => Ap (w * t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (hAp 0).continuousAt.tendsto.comp c1; rwa [hA0] at h1
      have cQ : Tendsto (fun t : ℝ => Q (w * t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (hQ 0).continuousAt.tendsto.comp c1; rwa [hQ0] at h1
      have cJ : Tendsto (fun t : ℝ => Jp (w * t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := (hJp 0).continuousAt.tendsto.comp c1; rwa [hJ0] at h1
      have cD := (hD.continuous.tendsto 0).comp c1
      have cl : Tendsto (fun t : ℝ => ((Real.log t * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := tendsto_log_mul_rpow_nhdsGT_zero one_pos
        simp only [Real.rpow_one] at h1
        have h2 := (continuous_ofReal.tendsto 0).comp h1
        simpa [Function.comp_def] using h2
      have h1 := cA.sub (((((cl.mul (cD.const_mul w)).add (cJ.const_mul (log (1 / 2 * w)))).sub cQ)).const_mul (2 / π : ℂ))
      simp only [zero_mul, mul_zero, add_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      simp only [hP, Function.comp]
      rw [log_half_mul_mul_ofReal hw0 ht0]
      have h9 := hJD (w * t)
      push_cast
      linear_combination (2 / π * (Real.log t : ℂ)) * h9
    have hlim1 : Tendsto (fun t : ℝ => P (w * t)) (𝓝[<] 1) (𝓝 (P w)) := by
      have h1 : ContinuousAt (fun t : ℝ => P (w * t)) 1 := ContinuousAt.comp (g := P) (f := fun t : ℝ => w * (t : ℂ))
        (by simpa using (hPd w hw).continuousAt) (by fun_prop)
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := fun t : ℝ => P (w * t)) (f' := fun t => w * struveK 0 (w * t)) zero_lt_one
      (fun t ht => (HasDerivAt.comp t (hPd _ (hray t ht.1)) (hin t)).congr_deriv (mul_comm _ _)) ((intervalIntegrable_struveK_zero hw0).const_mul w) hlim0 hlim1
    rw [struveKF, h1, sub_zero]
  exact (hPd z hz).congr_of_eventuallyEq (by filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw; exact hF w hw)

/-! ### The constant -/

theorem one_sub_exp_bounds {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) : 0 ≤ 1 - Real.exp (-(x * u)) ∧ 1 - Real.exp (-(x * u)) ≤ 1 ∧ 1 - Real.exp (-(x * u)) ≤ x * u :=
  ⟨by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hx hu))], by linarith [Real.exp_pos (-(x * u))],
    by linarith [Real.add_one_le_exp (-(x * u))]⟩

theorem sqrt_one_add_sq_bounds (u : ℝ) : 1 ≤ √(1 + u ^ 2) ∧ |u| ≤ √(1 + u ^ 2) :=
  ⟨Real.one_le_sqrt.2 (by nlinarith [sq_nonneg u]), Real.abs_le_sqrt (by linarith)⟩

/-- `(1 − e^{−xu})/(u(1 + u²)^½) ≤ 2(1 + x)/(1 + u²)`. -/
theorem struveKF_kernel_le {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    0 ≤ (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹ ∧ (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹ ≤ 2 * (1 + x) * (1 + u ^ 2)⁻¹ := by
  obtain ⟨b1, b2, b3⟩ := one_sub_exp_bounds hx.le hu.le
  obtain ⟨s1, s2⟩ := sqrt_one_add_sq_bounds u
  rw [abs_of_pos hu] at s2
  refine ⟨mul_nonneg (div_nonneg b1 hu.le) (by positivity), ?_⟩
  rcases le_total u 1 with h | h
  · have h1 : (1 - Real.exp (-(x * u))) / u ≤ x := (div_le_iff₀ hu).2 b3
    have h2 : (√(1 + u ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s1
    have h3 : (2 : ℝ)⁻¹ ≤ (1 + u ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    calc _ ≤ x * 1 := mul_le_mul h1 h2 (by positivity) hx.le
      _ ≤ 2 * (1 + x) * 2⁻¹ := by linarith
      _ ≤ _ := by gcongr
  · have h1 : (1 - Real.exp (-(x * u))) / u ≤ u⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) b2
    have h2 : (√(1 + u ^ 2))⁻¹ ≤ u⁻¹ := inv_anti₀ hu s2
    have h3 : u⁻¹ * u⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc _ ≤ u⁻¹ * u⁻¹ := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 2 * 1 * (1 + u ^ 2)⁻¹ := by linarith
      _ ≤ _ := by gcongr; linarith

theorem continuous_inv_sqrt_one_add_sq : Continuous fun u : ℝ => (√(1 + u ^ 2))⁻¹ :=
  (by fun_prop : Continuous fun u : ℝ => √(1 + u ^ 2)).inv₀ fun u => by positivity

/-- `𝐊₀(t) = (2/π)∫₀^∞ e^{−tu}(1 + u²)^{−½}du`, `t > 0`. -/
theorem struveK_zero_ofReal {t : ℝ} (ht : 0 < t) :
    struveK 0 t = ((2 / π * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * (√(1 + u ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [dlmf_11_5_2 0 (by simpa using ht), struve_factor_zero, ofReal_mul, ← integral_complex_ofReal]
  push_cast
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have h : (0 : ℝ) ≤ 1 + u ^ 2 := by positivity
  have h1 : (((1 + u ^ 2 : ℝ) : ℂ) ^ (0 - 1 / 2 : ℂ)) = (((√(1 + u ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [show (0 - 1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h, Real.rpow_neg h, ← Real.sqrt_eq_rpow]
  push_cast at h1 ⊢
  rw [h1]

/-- `∫₀ˣ𝐊₀(t)dt = (2/π)∫₀^∞ (1 − e^{−xu})/(u(1 + u²)^½)du`. -/
theorem struveKF_ofReal {x : ℝ} (hx : 0 < x) :
    struveKF x = ((2 / π * ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹ : ℝ) : ℂ) := by
  have e1 : struveKF x = ∫ t in (0 : ℝ)..x, struveK 0 (t : ℂ) := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t : ℝ => struveK 0 (t : ℂ)) x
    rw [mul_zero, mul_one, real_smul] at h
    rw [← h, struveKF, intervalIntegral.integral_const_mul]
    push_cast; rfl
  set f : ℝ → ℝ → ℝ := fun t u => Real.exp (-(t * u)) * (√(1 + u ^ 2))⁻¹ with hf
  have hfc : Continuous (Function.uncurry f) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2))).mul (continuous_inv_sqrt_one_add_sq.comp continuous_snd)
  have hin : ∀ u : ℝ, 0 < u → ∫ t in Ioc 0 x, f t u = (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹ := fun u hu => by
    rw [← intervalIntegral.integral_of_le hx.le]
    simp only [hf]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t : ℝ => -(Real.exp (-(t * u)) / u)) (Real.exp (-(t * u))) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(t * u)) (-u) t := by
        have h := ((hasDerivAt_id t).mul_const u).neg
        rw [one_mul] at h; exact h
      refine ((h1.exp.div_const u).neg).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _), zero_mul, neg_zero, Real.exp_zero]
    ring
  have hpos : ∀ t u : ℝ, 0 ≤ f t u := fun t u => by simp only [hf]; positivity
  have hprod : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hfc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u => ?_, ?_⟩
    · exact ((by simp only [hf]; fun_prop : Continuous fun t : ℝ => f t u).integrableOn_Icc (a := 0) (b := x)).mono_set Ioc_subset_Icc_self
    · have h1 : IntegrableOn (fun u : ℝ => (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹) (Ioi 0) := by
        refine ((integrable_inv_one_add_sq.const_mul (2 * (1 + x))).integrableOn).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun u hu => ?_))
        · exact (by fun_prop : Measurable fun u : ℝ => (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹).aestronglyMeasurable
        · obtain ⟨b1, b2⟩ := struveKF_kernel_le hx hu
          rw [Real.norm_of_nonneg b1]; exact b2
      refine h1.congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
      simp only [Function.uncurry, Real.norm_of_nonneg (hpos _ _)]
      exact (hin u hu).symm
  have hswap := integral_integral_swap hprod
  rw [e1, intervalIntegral.integral_of_le hx.le, setIntegral_congr_fun measurableSet_Ioc fun t ht => struveK_zero_ofReal ht.1, integral_complex_ofReal,
    integral_const_mul]
  congr 2
  rw [hswap]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => hin u hu

/-- `((1 + u²)^{−½} − 1_{u ≤ 1})/u`. -/
noncomputable def struveKFg (u : ℝ) : ℝ := ((√(1 + u ^ 2))⁻¹ - if u ≤ 1 then 1 else 0) / u

theorem abs_struveKFg_le {u : ℝ} (hu : 0 < u) : |struveKFg u| ≤ 2 * (1 + u ^ 2)⁻¹ := by
  obtain ⟨s1, s2⟩ := sqrt_one_add_sq_bounds u
  rw [abs_of_pos hu] at s2
  rw [struveKFg]
  split_ifs with h
  · have h3 : (2 : ℝ)⁻¹ ≤ (1 + u ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    have h2 : (√(1 + u ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s1
    have h4 : 1 - u ≤ (√(1 + u ^ 2))⁻¹ := by
      have h5 : √(1 + u ^ 2) ≤ 1 + u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      calc 1 - u ≤ (1 + u)⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
        _ ≤ _ := inv_anti₀ (by positivity) h5
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, abs_le]
    constructor <;> nlinarith
  · push Not at h
    have h2 : (√(1 + u ^ 2))⁻¹ ≤ u⁻¹ := inv_anti₀ hu s2
    rw [sub_zero, abs_of_nonneg (by positivity), div_eq_mul_inv]
    calc _ ≤ u⁻¹ * u⁻¹ := by gcongr
      _ ≤ _ := by rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem integrableOn_struveKFg : IntegrableOn struveKFg (Ioi 0) := by
  refine ((integrable_inv_one_add_sq.const_mul 2).integrableOn).mono' (Measurable.aestronglyMeasurable ?_) ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun u hu => abs_struveKFg_le hu))
  unfold struveKFg
  exact ((by fun_prop : Measurable fun u : ℝ => (√(1 + u ^ 2))⁻¹).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).div measurable_id

theorem hasDerivAt_log_one_add_sqrt (u : ℝ) : HasDerivAt (fun u : ℝ => -Real.log (1 + √(1 + u ^ 2))) (-(u / (√(1 + u ^ 2) * (1 + √(1 + u ^ 2))))) u := by
  have hp : 0 < 1 + u ^ 2 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * u) u := by simpa using (hasDerivAt_pow 2 u).const_add 1
  have h2 := ((h1.sqrt hp.ne').const_add 1).log (by positivity)
  refine h2.neg.congr_deriv ?_
  field_simp

theorem inv_sqrt_sub_one_div {u : ℝ} (hu : u ≠ 0) : ((√(1 + u ^ 2))⁻¹ - 1) / u = -(u / (√(1 + u ^ 2) * (1 + √(1 + u ^ 2)))) := by
  have hp : 0 < √(1 + u ^ 2) := by positivity
  have h1 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : (1 + √(1 + u ^ 2)) ≠ 0 := by positivity
  field_simp
  linear_combination -h1

/-- `∫₀^∞ ((1 + u²)^{−½} − 1_{u ≤ 1})/u du = ln 2`. -/
theorem integral_struveKFg : ∫ u in Ioi (0 : ℝ), struveKFg u = Real.log 2 := by
  have hs2 : √(1 + (1 : ℝ) ^ 2) = √2 := by norm_num
  have h1 : ∫ u in Ioc (0 : ℝ) 1, struveKFg u = Real.log 2 - Real.log (1 + √2) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun u => -(u / (√(1 + u ^ 2) * (1 + √(1 + u ^ 2))))) fun u hu => by
      simp only [struveKFg]; rw [ite_eq_left hu.2, inv_sqrt_sub_one_div hu.1.ne'], ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_log_one_add_sqrt u)]
    · rw [hs2]; norm_num; ring
    · refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous fun u : ℝ => √(1 + u ^ 2) := by fun_prop
      exact (continuous_id.div (hc.mul (continuous_const.add hc)) fun u => (by positivity : (0 : ℝ) < √(1 + u ^ 2) * (1 + √(1 + u ^ 2))).ne').neg
  have hd : ∀ u ∈ Ici (1 : ℝ), HasDerivAt (fun u : ℝ => Real.log u + -Real.log (1 + √(1 + u ^ 2))) ((√(1 + u ^ 2))⁻¹ / u) u := fun u hu => by
    have hu0 : u ≠ 0 := by have : (1 : ℝ) ≤ u := hu; linarith
    refine ((Real.hasDerivAt_log hu0).add (hasDerivAt_log_one_add_sqrt u)).congr_deriv ?_
    rw [← inv_sqrt_sub_one_div hu0]; field_simp; ring
  have ht : Tendsto (fun u : ℝ => Real.log u + -Real.log (1 + √(1 + u ^ 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => (u⁻¹ + √(u⁻¹ ^ 2 + 1))) atTop (𝓝 1) := by
      have h3 : Continuous fun v : ℝ => v + √(v ^ 2 + 1) := by fun_prop
      have h4 := (h3.tendsto 0).comp tendsto_inv_atTop_zero
      simpa [Function.comp_def] using h4
    have h5 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).neg
    rw [Real.log_one, neg_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have h6 : √(1 + u ^ 2) = u * √(u⁻¹ ^ 2 + 1) := by
      rw [show 1 + u ^ 2 = u ^ 2 * (u⁻¹ ^ 2 + 1) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le]
    have h7 : 1 + √(1 + u ^ 2) = u * (u⁻¹ + √(u⁻¹ ^ 2 + 1)) := by rw [h6]; field_simp
    simp only [Function.comp]
    rw [h7, Real.log_mul hu.ne' (by positivity)]; ring
  have h2 : ∫ u in Ioi (1 : ℝ), struveKFg u = Real.log (1 + √2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u => (√(1 + u ^ 2))⁻¹ / u) fun u hu => by
      simp only [struveKFg]; rw [ite_eq_right (not_le.2 hu), sub_zero] ]
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun u hu => by have : (0 : ℝ) < u := lt_trans one_pos hu; positivity) ht, hs2]
    simp
  have h3 := setIntegral_union (μ := volume) (f := struveKFg) (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrableOn_struveKFg.mono_set Ioc_subset_Ioi_self) (integrableOn_struveKFg.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at h3
  rw [h3, h1, h2]; ring

/-- `∫₀ˣ𝐊₀(t)dt − (2/π)(ln(2x) + γ) → 0` as `x → ∞`. -/
theorem tendsto_struveKF : Tendsto (fun x : ℝ => struveKF x - 2 / π * (Real.log (2 * x) + Real.eulerMascheroniConstant)) atTop (𝓝 0) := by
  -- the part without the logarithm
  have h1 : Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(x * u))) * struveKFg u) atTop (𝓝 (Real.log 2)) := by
    rw [← integral_struveKFg]
    have hgm : AEStronglyMeasurable struveKFg (volume.restrict (Ioi 0)) := integrableOn_struveKFg.aestronglyMeasurable
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |struveKFg u|)
      (Eventually.of_forall fun x => ((by fun_prop : Continuous fun u : ℝ => 1 - Real.exp (-(x * u))).aestronglyMeasurable (μ := volume.restrict (Ioi 0))).mul hgm) ?_
      integrableOn_struveKFg.abs ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
    · filter_upwards [eventually_ge_atTop 0] with x hx
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      obtain ⟨b1, b2, -⟩ := one_sub_exp_bounds hx (le_of_lt hu)
      rw [norm_mul, Real.norm_of_nonneg b1]
      exact mul_le_of_le_one_left (abs_nonneg _) b2
    · have hu0 : 0 < u := hu
      have h2 : Tendsto (fun x : ℝ => Real.exp (-(x * u))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hu0)
      simpa using (h2.const_sub 1).mul_const (struveKFg u)
  have h2 := tendsto_expIntE₁R_atTop
  have hsplit : ∀ x : ℝ, 0 < x → ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(x * u))) / u * (√(1 + u ^ 2))⁻¹ =
      (∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(x * u))) * struveKFg u) + ∫ u in (0 : ℝ)..1, (1 - Real.exp (-(x * u))) / u := fun x hx => by
    have hi1 : IntegrableOn (fun u : ℝ => (1 - Real.exp (-(x * u))) * struveKFg u) (Ioi 0) := by
      refine integrableOn_struveKFg.abs.mono' (((by fun_prop : Continuous fun u : ℝ => 1 - Real.exp (-(x * u))).aestronglyMeasurable (μ := volume.restrict (Ioi 0))).mul
        integrableOn_struveKFg.aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
      obtain ⟨b1, b2, -⟩ := one_sub_exp_bounds hx.le (le_of_lt hu)
      rw [norm_mul, Real.norm_of_nonneg b1]
      exact mul_le_of_le_one_left (abs_nonneg _) b2
    have hi2 : IntegrableOn (fun u : ℝ => (1 - Real.exp (-(x * u))) / u) (Ioc 0 1) := by
      refine Measure.integrableOn_of_bounded (M := x) (by simp)
        (by fun_prop : Measurable fun u : ℝ => (1 - Real.exp (-(x * u))) / u).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_))
      obtain ⟨b1, -, b3⟩ := one_sub_exp_bounds hx.le hu.1.le
      rw [Real.norm_of_nonneg (div_nonneg b1 hu.1.le)]; exact (div_le_iff₀ hu.1).2 b3
    have hi3 : IntegrableOn ((Iic (1 : ℝ)).indicator fun u : ℝ => (1 - Real.exp (-(x * u))) / u) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
      exact hi2
    have e3 : ∫ u in Ioi (0 : ℝ), (Iic (1 : ℝ)).indicator (fun u : ℝ => (1 - Real.exp (-(x * u))) / u) u = ∫ u in (0 : ℝ)..1, (1 - Real.exp (-(x * u))) / u := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le zero_le_one]
    rw [← e3, ← integral_add hi1 hi3]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : u ≠ 0 := ne_of_gt hu
    by_cases h : u ≤ 1
    · simp only [struveKFg, indicator_of_mem (show u ∈ Iic (1 : ℝ) from h), ite_eq_left h]; field_simp; ring
    · simp only [struveKFg, indicator_of_notMem (show u ∉ Iic (1 : ℝ) from h), ite_eq_right h]; field_simp; ring
  have hEin : ∀ x : ℝ, 0 < x → ((∫ u in (0 : ℝ)..1, (1 - Real.exp (-(x * u))) / u : ℝ) : ℂ) = ein x := fun x hx => by
    rw [ein, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    push_cast
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
      field_simp
  have h3 : Tendsto (fun x : ℝ => ein x - Real.log x - Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    have h4 := tendsto_expIntE₁_mul_atTop (c := 1) (by simp)
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [one_mul, dlmf_6_2_4 (ofReal_mem_slitPlane hx), ← ofReal_log hx.le]
  have h5 := (((continuous_ofReal.tendsto _).comp h1).add h3).const_mul (2 / π : ℂ)
  have h6 := h5.sub_const (2 / π * (Real.log 2 : ℂ))
  rw [add_zero, sub_self] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [struveKF_ofReal hx, hsplit x hx, Real.log_mul two_ne_zero hx.ne']
  have h7 := hEin x hx
  simp only [Function.comp]
  push_cast at h7 ⊢
  rw [h7]; ring

/-! ### From the derivative to the function -/

/-- `‖f(b) − f(a)‖ ≤ G(b) − G(a)` if `‖f′‖ ≤ G′`. -/
theorem norm_image_sub_le_of_deriv_le {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) {G g : ℝ → ℝ}
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) (hb : ∀ t ∈ Icc a b, ‖f' t‖ ≤ g t) : ‖f b - f a‖ ≤ G b - G a :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t => f t - f a) (f' := f') (a := a) (b := b)
    (B := fun t => G t - G a) (B' := g) (fun t ht => ((hf t ht).continuousAt.continuousWithinAt).sub continuousWithinAt_const)
    (fun t ht => ((hf t ⟨ht.1, ht.2.le⟩).sub_const _).hasDerivWithinAt) (by simp)
    (fun t ht => ((hG t ht).continuousAt.continuousWithinAt).sub continuousWithinAt_const)
    (fun t ht => ((hG t ⟨ht.1, ht.2.le⟩).sub_const _).hasDerivWithinAt)
    (fun t ht => hb t ⟨ht.1, ht.2.le⟩) (right_mem_Icc.2 hab)

/-- If `E′ = O(z^{−n−1})`, `n ≥ 1`, in `|ph z| ≤ π − δ` and `E(x) → 0` as `x → +∞`, then `E = O(z^{−n})` in the sector. -/
theorem isBigO_of_deriv_sector {E k : ℂ → ℂ} {δ C R : ℝ} {n : ℕ} (hδ : 0 < δ) (hδ' : δ < π) (hn : 1 ≤ n) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hE : ∀ z ∈ slitPlane, HasDerivAt E (k z) z) (hk : ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ → ‖k z‖ ≤ C * (‖z‖ ^ (n + 1))⁻¹)
    (hlim : Tendsto (fun x : ℝ => E x) atTop (𝓝 0)) {z : ℂ} (hz : |arg z| ≤ π - δ) (h1 : R ≤ ‖z‖) : ‖E z‖ ≤ C * (1 + π) * (‖z‖ ^ n)⁻¹ := by
  have hπ := Real.pi_pos
  set r := ‖z‖ with hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  -- the positive axis
  have hax : ‖E r‖ ≤ C * (r ^ n)⁻¹ := by
    have hstep : ∀ y : ℝ, r ≤ y → ‖E y - E r‖ ≤ C * (r ^ n)⁻¹ := fun y hy => by
      have hpos : ∀ t ∈ Icc r y, 0 < t := fun t ht => by linarith [ht.1]
      have hd : ∀ t ∈ Icc r y, HasDerivAt (fun t : ℝ => -(C * (r ^ (n - 1))⁻¹ * t⁻¹)) (C * (r ^ (n - 1))⁻¹ * (t ^ 2)⁻¹) t := fun t ht => by
        refine (((hasDerivAt_inv (hpos t ht).ne').const_mul (C * (r ^ (n - 1))⁻¹)).neg).congr_deriv ?_
        ring
      have h3 := norm_image_sub_le_of_deriv_le (f := fun t : ℝ => E t) (f' := fun t : ℝ => k t) hy
        (fun t ht => (hE t (ofReal_mem_slitPlane (hpos t ht))).comp_ofReal) hd (fun t ht => by
          have ht0 := hpos t ht
          have hn0 : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht0.le]
          have h4 := hk t (by rw [arg_ofReal_of_nonneg ht0.le, abs_zero]; linarith) (by rw [hn0]; linarith [ht.1])
          rw [hn0] at h4
          refine h4.trans ?_
          rw [mul_assoc, ← mul_inv]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC
          rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le ht.1 _) (by positivity))
      refine h3.trans ?_
      have h5 : C * (r ^ (n - 1))⁻¹ * r⁻¹ = C * (r ^ n)⁻¹ := by
        rw [mul_assoc, ← mul_inv, ← pow_succ, Nat.sub_add_cancel hn]
      have h6 : 0 ≤ C * (r ^ (n - 1))⁻¹ * y⁻¹ := by have : 0 < y := by linarith
                                                    positivity
      linarith
    have h7 : Tendsto (fun y : ℝ => ‖E y - E r‖) atTop (𝓝 ‖E r‖) := by
      have := (hlim.sub_const (E r)).norm
      rwa [zero_sub, norm_neg] at this
    exact le_of_tendsto h7 ((eventually_ge_atTop r).mono hstep)
  -- the arc
  have harc : ‖E z - E r‖ ≤ C * (r ^ n)⁻¹ * |arg z| := by
    set γ : ℝ → ℂ := fun θ => r * cexp (θ * I) with hγ
    have hγ0 : γ 0 = r := by simp [hγ]
    have hγ1 : γ (arg z) = z := by simp only [hγ, hr]; exact norm_mul_exp_arg_mul_I z
    have hθ : ∀ θ ∈ uIcc 0 (arg z), |θ| ≤ |arg z| := fun θ h2 => by
      have := abs_sub_left_of_mem_uIcc h2
      simpa using this
    have harg : ∀ θ ∈ uIcc 0 (arg z), arg (γ θ) = θ := fun θ h2 => by
      have h3 := abs_le.1 ((hθ θ h2).trans hz)
      simp only [hγ]
      rw [Complex.arg_ofReal_mul hr0, Complex.exp_mul_I, arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
    have hnorm : ∀ θ, ‖γ θ‖ = r := fun θ => by simp only [hγ]; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    have hsl : ∀ θ ∈ uIcc 0 (arg z), γ θ ∈ slitPlane := fun θ h2 => mem_slitPlane_iff_arg.2 ⟨by
      rw [harg θ h2]; have := abs_le.1 ((hθ θ h2).trans hz); linarith, norm_pos_iff.1 (by rw [hnorm]; exact hr0)⟩
    have hder : ∀ θ : ℝ, HasDerivAt γ (γ θ * I) θ := fun θ => by
      have h2 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ := by simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const I
      refine (h2.cexp.const_mul (r : ℂ)).congr_deriv ?_
      simp only [hγ]; ring
    have h2 := (convex_uIcc 0 (arg z)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun θ => E (γ θ)) (f' := fun θ => k (γ θ) * (γ θ * I))
      (C := C * (r ^ n)⁻¹) (fun θ h3 => ((hE _ (hsl θ h3)).comp θ (hder θ)).hasDerivWithinAt) (fun θ h3 => by
        have h4 := hk (γ θ) (by rw [harg θ h3]; exact (hθ θ h3).trans hz) (by rw [hnorm]; exact h1)
        rw [hnorm] at h4
        rw [norm_mul, norm_mul, norm_I, mul_one, hnorm]
        calc _ ≤ C * (r ^ (n + 1))⁻¹ * r := by gcongr
          _ = _ := by rw [pow_succ]; field_simp) left_mem_uIcc right_mem_uIcc
    simpa [hγ0, hγ1] using h2
  calc ‖E z‖ = ‖(E z - E r) + E r‖ := by rw [sub_add_cancel]
    _ ≤ C * (r ^ n)⁻¹ * |arg z| + C * (r ^ n)⁻¹ := (norm_add_le _ _).trans (add_le_add harc hax)
    _ ≤ C * (r ^ n)⁻¹ * π + C * (r ^ n)⁻¹ := by gcongr; exact abs_arg_le_pi z
    _ = _ := by ring

/-! ### 11.6.3 and 11.6.4 -/

/-- `(2/π)(2k)!(2k−1)!/((k!)²(2z)^{2k})`, `k ≥ 1`. -/
noncomputable def struveIntTerm (k : ℕ) (z : ℂ) : ℂ := 2 / π * (((2 * k)! : ℂ) * ((2 * k - 1)! : ℂ) / ((k ! : ℂ) ^ 2 * (2 * z) ^ (2 * k)))

theorem hasDerivAt_struveIntTerm (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun z => (-1) ^ (k + 1 + 1) * struveIntTerm (k + 1) z) (struveKTerm 0 (k + 1) z) z := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hs0 : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hk : (((k + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  -- the term of 11.6.1
  have hG := Gamma_nat_add_half_mul_factorial (k + 1)
  have hG' : Gamma (((k + 1 : ℕ) : ℂ) + 1 / 2) = ((2 * (k + 1))! : ℂ) / 4 ^ (k + 1) * ((√π : ℝ) : ℂ) / ((k + 1)! : ℂ) := by rw [← hG]; field_simp
  have hT : struveKTerm 0 (k + 1) z = 2 / π * (-1) ^ (k + 1) * ((2 * (k + 1))! : ℂ) ^ 2 / (((k + 1)! : ℂ) ^ 2 * 4 ^ (k + 1)) * (z ^ (2 * (k + 1) + 1))⁻¹ := by
    have hp : (1 / 2 * z) ^ ((0 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) - 1) = 2 * 4 ^ (k + 1) * (z ^ (2 * (k + 1) + 1))⁻¹ := by
      rw [show (0 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) - 1 = -((2 * (k + 1) + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast, mul_pow, mul_inv,
        show ((1 / 2 : ℂ) ^ (2 * (k + 1) + 1))⁻¹ = 2 * 4 ^ (k + 1) by
          rw [pow_succ, pow_mul, show (1 / 2 : ℂ) ^ 2 = (4 : ℂ)⁻¹ by norm_num, inv_pow, mul_inv, inv_inv]; norm_num; ring]
    rw [struveKTerm, hp, hG', div_eq_mul_inv _ (Gamma _), zero_add, inv_Gamma_half_sub_nat, ← hππ]
    generalize (z ^ (2 * (k + 1) + 1))⁻¹ = Z
    generalize (((k + 1)! : ℕ) : ℂ) = f at *
    generalize (((2 * (k + 1))! : ℕ) : ℂ) = g
    field_simp
  have hd : HasDerivAt (fun z : ℂ => (z ^ (2 * (k + 1)))⁻¹) (-(2 * (k + 1) : ℂ) * (z ^ (2 * (k + 1) + 1))⁻¹) z := by
    refine ((hasDerivAt_pow (2 * (k + 1)) z).inv (pow_ne_zero _ hz)).congr_deriv ?_
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    push_cast; field_simp; ring
  have hf : ((2 * (k + 1))! : ℂ) = (2 * (k + 1)) * ((2 * (k + 1) - 1)! : ℂ) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have h := hd.const_mul ((-1) ^ (k + 1 + 1) * (2 / π * (((2 * (k + 1))! : ℂ) * ((2 * (k + 1) - 1)! : ℂ) / (((k + 1)! : ℂ) ^ 2 * 4 ^ (k + 1)))))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_deriv ?_
  · simp only [struveIntTerm]
    rw [mul_pow, show (2 : ℂ) ^ (2 * (k + 1)) = 4 ^ (k + 1) by rw [pow_mul]; norm_num]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [hT, sq ((2 * (k + 1))! : ℂ)]
    nth_rewrite 3 [hf]
    rw [pow_succ (-1 : ℂ) (k + 1)]
    generalize (z ^ (2 * (k + 1) + 1))⁻¹ = Z
    generalize (((k + 1)! : ℕ) : ℂ) = f at *
    generalize (((2 * (k + 1) - 1)! : ℕ) : ℂ) = g
    generalize (((2 * (k + 1))! : ℕ) : ℂ) = g'
    field_simp

theorem tendsto_struveIntTerm (k : ℕ) : Tendsto (fun x : ℝ => (-1 : ℂ) ^ (k + 1 + 1) * struveIntTerm (k + 1) x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ) ^ (2 * (k + 1)))⁻¹) atTop (𝓝 0) := by
    have h2 := (tendsto_pow_atTop (α := ℝ) (n := 2 * (k + 1)) (by omega)).inv_tendsto_atTop
    have h3 := (continuous_ofReal.tendsto 0).comp h2
    rw [ofReal_zero] at h3
    refine h3.congr fun x => ?_
    simp only [Function.comp, Pi.inv_apply]; push_cast; rfl
  have h4 := h1.const_mul ((-1 : ℂ) ^ (k + 1 + 1) * (2 / π * (((2 * (k + 1))! : ℂ) * ((2 * (k + 1) - 1)! : ℂ) / (((k + 1)! : ℂ) ^ 2 * 2 ^ (2 * (k + 1))))))
  rw [mul_zero] at h4
  refine h4.congr fun x => ?_
  simp only [struveIntTerm, mul_pow, div_eq_mul_inv, mul_inv]; ring

theorem dlmf_11_6_3_aux {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) (m : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
    ‖struveKF z - 2 / π * (log (2 * z) + Real.eulerMascheroniConstant) - ∑ k ∈ Finset.range m, (-1) ^ (k + 1 + 1) * struveIntTerm (k + 1) z‖ ≤
      C * (‖z‖ ^ (2 * m + 2))⁻¹ := by
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  obtain ⟨C, R, hC, hR, h⟩ := dlmf_11_6_1 0 hδ (m + 1)
  refine ⟨C * (1 + π), R, by positivity, hR, fun z hz h1 => isBigO_of_deriv_sector (n := 2 * m + 2)
    (E := fun z => struveKF z - 2 / π * (log (2 * z) + Real.eulerMascheroniConstant) - ∑ k ∈ Finset.range m, (-1) ^ (k + 1 + 1) * struveIntTerm (k + 1) z)
    (k := fun z => struveK 0 z - ∑ k ∈ Finset.range (m + 1), struveKTerm 0 k z) hδ hδ' (by omega) hC hR (fun w hw => ?_) (fun w hw h2 => ?_) ?_ hz h1⟩
  · have hw0 := slitPlane_ne_zero hw
    have hl : HasDerivAt (fun w : ℂ => log (2 * w)) (1 / w) w := hasDerivAt_log_mul two_ne_zero (by
      have h1 := ofReal_mul_mem_slitPlane' (t := 2) (by norm_num) hw
      push_cast at h1; exact h1)
    have h0 : struveKTerm 0 0 w = 2 / π * (1 / w) := by
      have hG : Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
      rw [struveKTerm]
      simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero, zero_sub]
      rw [cpow_neg_one, mul_div_assoc, mul_comm (Gamma _), div_mul_cancel₀ _ hG]
      field_simp
    have h3 : HasDerivAt (fun w => ∑ k ∈ Finset.range m, (-1) ^ (k + 1 + 1) * struveIntTerm (k + 1) w) (∑ k ∈ Finset.range m, struveKTerm 0 (k + 1) w) w :=
      HasDerivAt.fun_sum fun k _ => hasDerivAt_struveIntTerm k hw0
    refine (((hasDerivAt_struveKF hw).sub ((hl.add_const _).const_mul (2 / π : ℂ))).sub h3).congr_deriv ?_
    rw [Finset.sum_range_succ', h0]; ring
  · have h3 := h w hw h2
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    rwa [show (0 : ℂ) - 2 * ((m + 1 : ℕ) : ℂ) - 1 = -((2 * m + 2 + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast, norm_inv, norm_pow] at h3
  · have h2 := tendsto_struveKF.sub (tendsto_finsetSum (Finset.range m) fun k _ => tendsto_struveIntTerm k)
    rw [Finset.sum_const_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [ofReal_log (by positivity)]; push_cast; rfl

/-- **DLMF 11.6.3**: `∫₀ᶻ𝐊₀(t)dt − (2/π)(ln(2z) + γ) ∼ (2/π)∑_{k≥1} (−1)^{k+1}(2k)!(2k−1)!/((k!)²(2z)^{2k})`, `|ph z| ≤ π − δ`: the remainder after
`m` terms is `O(z^{−2m−2})`. -/
theorem dlmf_11_6_3 {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, |arg z| ≤ π - δ → R ≤ ‖z‖ →
    ‖struveKF z - 2 / π * (log (2 * z) + Real.eulerMascheroniConstant) - ∑ k ∈ Finset.range m, (-1) ^ (k + 1 + 1) * struveIntTerm (k + 1) z‖ ≤
      C * (‖z‖ ^ (2 * m + 2))⁻¹ := by
  have hπ := Real.pi_pos
  by_cases hδ' : π ≤ δ
  · -- only the positive axis, or nothing: use `½π`
    obtain ⟨C, R, hC, hR, h⟩ := dlmf_11_6_3_aux (δ := π / 2) (by positivity) (by linarith) m
    exact ⟨C, R, hC, hR, fun z hz => h z (by linarith)⟩
  · exact dlmf_11_6_3_aux hδ (not_le.1 hδ') m

/-- `∫₀ᶻ𝐌₀ = −½(∫₀^{−iz}𝐊₀ + ∫₀^{iz}𝐊₀)`, `|ph z| < ½π`. -/
theorem struveMF_eq {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 2) : struveMF z = -(1 / 2) * (struveKF (-I * z) + struveKF (I * z)) := by
  have i1 := intervalIntegrable_struveK_zero (neg_I_mul_ne hz)
  have i2 := intervalIntegrable_struveK_zero (mul_ne_zero I_ne_zero hz)
  have e : struveMF z = ∫ t in (0 : ℝ)..1, (-(2 * I)⁻¹ * z * struveK 0 (-I * z * t) - -(2 * I)⁻¹ * z * struveK 0 (I * z * t)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have ha : arg (z * t) = arg z := by rw [mul_comm, arg_ofReal_mul ht.1]
    rw [struveM_eq_struveK 0 (mul_ne_zero hz ht0) (by rw [ha]; exact h)]
    simp only [zero_mul, Complex.sin_zero, zero_div, neg_zero, Complex.exp_zero, one_mul, mul_zero, zero_sub]
    rw [← mul_assoc (-I), ← mul_assoc I]; ring
  rw [e, intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    struveKF, struveKF, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_inv, Complex.inv_I]
  ring

/-- **DLMF 11.6.4**: `∫₀ᶻ𝐌₀(t)dt + (2/π)(ln(2z) + γ) ∼ (2/π)∑_{k≥1} (2k)!(2k−1)!/((k!)²(2z)^{2k})`, `|ph z| ≤ ½π − δ`: the remainder after `m` terms
is `O(z^{−2m−2})`. -/
theorem dlmf_11_6_4 {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ →
    ‖struveMF z + 2 / π * (log (2 * z) + Real.eulerMascheroniConstant) - ∑ k ∈ Finset.range m, struveIntTerm (k + 1) z‖ ≤ C * (‖z‖ ^ (2 * m + 2))⁻¹ := by
  obtain ⟨C, R, hC, hR, h⟩ := dlmf_11_6_3 hδ m
  refine ⟨C, R, hC, hR, fun z hz h1 => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha : |arg z| < π / 2 := by linarith
  obtain ⟨r1, r2⟩ := arg_rot_I hz0 ha
  have n1 : ‖I * z‖ = ‖z‖ := by simp
  have n2 : ‖-I * z‖ = ‖z‖ := by simp
  have hz' := abs_le.1 hz
  have k1 := h (I * z) (by rw [r1, abs_le]; constructor <;> linarith [hz'.1, hz'.2]) (by rw [n1]; exact h1)
  have k2 := h (-I * z) (by rw [r2, abs_le]; constructor <;> linarith [hz'.1, hz'.2]) (by rw [n2]; exact h1)
  rw [n1] at k1
  rw [n2] at k2
  have ha' := abs_lt.1 ha
  have l0 : ∀ w : ℂ, w ≠ 0 → log (2 * w) = Real.log 2 + log w := fun w hw => by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring, log_ofReal_mul (by norm_num) hw]
  have l1 : log (2 * (I * z)) = log (2 * z) + π / 2 * I := by
    rw [l0 _ (mul_ne_zero I_ne_zero hz0), l0 _ hz0, log_I_mul_of_arg hz0 ha'.2.le]; ring
  have l2 : log (2 * (-I * z)) = log (2 * z) - π / 2 * I := by
    rw [l0 _ (neg_I_mul_ne hz0), l0 _ hz0, log_neg_I_mul_of_arg hz0 ha'.1]; ring
  have s1 : ∀ w : ℂ, w ^ 2 = -z ^ 2 → ∀ k : ℕ, (-1) ^ (k + 1 + 1) * struveIntTerm (k + 1) w = -struveIntTerm (k + 1) z := fun w hw k => by
    have h2 : (2 * w) ^ (2 * (k + 1)) = (-1) ^ (k + 1) * (2 * z) ^ (2 * (k + 1)) := by
      rw [pow_mul, pow_mul, ← mul_pow]; congr 1; rw [mul_pow, hw]; ring
    have h3 : ((-1 : ℂ) ^ (k + 1))⁻¹ = (-1) ^ (k + 1) := by rw [← inv_pow]; norm_num
    have h4 : (-1 : ℂ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    simp only [struveIntTerm]
    rw [h2, pow_succ (-1 : ℂ) (k + 1)]
    simp only [div_eq_mul_inv, mul_inv, h3]
    linear_combination (-(2 * (π : ℂ)⁻¹ * ((2 * (k + 1))! : ℂ) * ((2 * (k + 1) - 1)! : ℂ) * (((k + 1)! : ℂ) ^ 2)⁻¹ * ((2 * z) ^ (2 * (k + 1)))⁻¹)) * h4
  have q1 : (I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, I_sq]; ring
  have q2 : (-I * z) ^ 2 = -z ^ 2 := by rw [mul_pow, neg_sq, I_sq]; ring
  rw [l1, Finset.sum_congr rfl fun k _ => s1 _ q1 k, Finset.sum_neg_distrib] at k1
  rw [l2, Finset.sum_congr rfl fun k _ => s1 _ q2 k, Finset.sum_neg_distrib] at k2
  rw [struveMF_eq hz0 ha]
  generalize ∑ k ∈ Finset.range m, struveIntTerm (k + 1) z = S' at *
  generalize struveKF (I * z) = F1 at *
  generalize struveKF (-I * z) = F2 at *
  generalize log (2 * z) = L at *
  have e : -(1 / 2) * (F2 + F1) + 2 / π * (L + Real.eulerMascheroniConstant) - S' =
      -(1 / 2) * ((F1 - 2 / π * (L + π / 2 * I + Real.eulerMascheroniConstant) - -S') + (F2 - 2 / π * (L - π / 2 * I + Real.eulerMascheroniConstant) - -S')) := by ring
  rw [e, norm_mul]
  have h5 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  rw [h5]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add k1 k2)) (by norm_num)).trans (le_of_eq (by ring))

end Azurite.DLMF
