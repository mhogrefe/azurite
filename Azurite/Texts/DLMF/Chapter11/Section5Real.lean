/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section27
public import Azurite.Texts.DLMF.Chapter11.Section2Surface
public import Azurite.Texts.DLMF.Chapter11.Section4
public import Azurite.Texts.DLMF.Chapter11.Section5

@[expose] public section

/-!
# DLMF §11.5(i) Integrals along the real line: the other forms

Continues `Section5.lean` (11.5.1 with `t`, 11.5.2, 11.5.4).

* **11.5.1** (second form), **11.5.5**, **11.5.6**: `t = cos θ` (`integral_poisson_cos_subst`). **11.5.3**: `t = sinh u` in 11.5.2.
* **11.5.7**: for `ℜν < ½` the integral 11.5.2 converges, as an improper integral, on the imaginary axis too (`tendsto_struveK_boundary`): integrated by
  parts it is `(1 + ∫₀^∞ e^{−zt}((1 + t²)^{ν−½})′dt)/z`, continuous for `ℜz ≥ 0`, `z ≠ 0`. Then
  `I_{−ν}(x) − 𝐋_ν(x) = (e^{iπν/2}𝐊_ν(−ix) − e^{−iπν/2}𝐊_ν(ix))/(2i)` (`besselI_neg_sub_struveL_surface`). The integral 11.5.7 converges absolutely only
  for `ℜν < 0`, so it is stated as `lim_{T→∞} ∫₀^T`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### `t = cos θ` -/

/-- `∫₀¹ (1 − t²)^{ν−½}g(t)dt = ∫₀^{π/2} g(cos θ)(sin θ)^{2ν}dθ`. -/
theorem integral_poisson_cos_subst (ν : ℂ) (g : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * g t =
      ∫ θ in (0 : ℝ)..(π / 2), g (Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) := by
  have hπ := Real.pi_pos
  have himg : Real.cos '' Ioo 0 (π / 2) = Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩, by
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0⟩
    · rintro ⟨h0, h1⟩
      exact ⟨Real.arccos s, ⟨Real.arccos_pos.2 h1, Real.arccos_lt_pi_div_two.2 h0⟩, Real.cos_arccos (by linarith) h1.le⟩
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) (π / 2)) (f := Real.cos) (f' := fun θ => -Real.sin θ) measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) (Real.injOn_cos.mono fun x hx => mem_Icc.2 ⟨hx.1.le, by linarith [hx.2]⟩)
    fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * g t
  rw [himg] at hcv
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hcv, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  simp only [abs_neg, abs_of_pos hs, real_smul]
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by rw [Real.sin_sq], ← sq_cpow_mul_self hs ν]
  ring

/-- **DLMF 11.5.1** (second form): `𝐇_ν(z) = 2(½z)^ν/(√πΓ(ν+½)) ∫₀^{π/2} sin(z cos θ)(sin θ)^{2ν}dθ`, `ℜν > −½`. -/
theorem dlmf_11_5_1_theta {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) : struveH ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ θ in (0 : ℝ)..(π / 2), sin (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) := by
  rw [dlmf_11_5_1 hν hz, integral_poisson_cos_subst ν fun t => sin (z * t)]

/-- **DLMF 11.5.6**: `𝐋_ν(z) = 2(½z)^ν/(√πΓ(ν+½)) ∫₀^{π/2} sinh(z cos θ)(sin θ)^{2ν}dθ`, `ℜν > −½`. -/
theorem dlmf_11_5_6 {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) : struveL ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ θ in (0 : ℝ)..(π / 2), sinh (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) := by
  rw [struveL_poisson hν hz, integral_poisson_cos_subst ν fun t => sinh (z * t)]

/-- The factor `2(½z)^ν/(√πΓ(ν+½))` at `ν = 0` is `2/π`. -/
theorem struve_factor_zero (z : ℂ) : 2 * (1 / 2 * z) ^ (0 : ℂ) / (((√π : ℝ) : ℂ) * Gamma (0 + 1 / 2)) = 2 / π := by
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  rw [cpow_zero, zero_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq, hππ, mul_one]

/-- **DLMF 11.5.5**, every `z ∈ ℂ`: `𝐌₀(z) = −(2/π)∫₀^{π/2} e^{−z cos θ}dθ`. -/
theorem dlmf_11_5_5 (z : ℂ) : struveM 0 z = -(2 / π * ∫ θ in (0 : ℝ)..(π / 2), cexp (-(z * Real.cos θ))) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h := (struveM_nat_zero 0).2
    rw [Nat.cast_zero, ite_eq_left rfl] at h
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [h]
    simp only [zero_mul, neg_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
    push_cast; field_simp
  · rw [dlmf_11_5_4 (by norm_num) hz, struve_factor_zero]
    have h := integral_poisson_cos_subst 0 fun t => cexp (-(z * t))
    simp only [mul_zero, cpow_zero, mul_one] at h
    rw [← h]
    simp only [mul_comm]

/-- **DLMF 11.5.3**: `𝐊₀(z) = (2/π)∫₀^∞ e^{−z sinh t}dt`, `ℜz > 0`. -/
theorem dlmf_11_5_3 {z : ℂ} (hz : 0 < z.re) : struveK 0 z = 2 / π * ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t)) := by
  have himg : Real.sinh '' Ioi 0 = Ioi 0 := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact Real.sinh_pos_iff.2 ht
    · intro hs; exact ⟨Real.arsinh s, Real.arsinh_pos_iff.2 hs, Real.sinh_arsinh s⟩
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := Real.sinh) (f' := Real.cosh) measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt) Real.sinh_injective.injOn
    fun t : ℝ => cexp (-(z * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (0 - 1 / 2 : ℂ)
  rw [himg] at hcv
  rw [dlmf_11_5_2 0 hz, struve_factor_zero, hcv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hc := Real.cosh_pos t
  have hc' : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h := sq_cpow_mul_self hc 0
  rw [mul_zero, cpow_zero] at h
  simp only [abs_of_pos hc, real_smul]
  rw [show 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 by rw [Real.cosh_sq]; ring]
  linear_combination cexp (-(z * Real.sinh t)) * h

/-! ### 11.5.2 on the imaginary axis -/

/-- `((1 + t²)^{ν−½})′`. -/
noncomputable def struveKDer (ν : ℂ) (t : ℝ) : ℂ := (ν - 1 / 2) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2 - 1) * (2 * t)

theorem hasDerivAt_one_add_sq_cpow (ν : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) (struveKDer ν t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((1 + t ^ 2 : ℝ) : ℂ)) (2 * t) t := by
    have h := ((hasDerivAt_pow 2 t).const_add 1).ofReal_comp
    refine h.congr_deriv ?_
    push_cast; ring
  have hs : ((1 + t ^ 2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane (show (0 : ℝ) < 1 + t ^ 2 by positivity)
  have h := ((hasDerivAt_id ((1 + t ^ 2 : ℝ) : ℂ)).cpow_const (c := ν - 1 / 2) hs).comp t h1
  refine h.congr_deriv ?_
  simp only [id, struveKDer]; ring

theorem continuous_struveKDer (ν : ℂ) : Continuous (struveKDer ν) := by
  unfold struveKDer
  refine (continuous_const.mul ?_).mul (by fun_prop)
  exact Continuous.cpow (by fun_prop) continuous_const fun t => ofReal_mem_slitPlane (show (0 : ℝ) < 1 + t ^ 2 by positivity)

theorem tendsto_one_add_sq_rpow {r : ℝ} (hr : r < 0) : Tendsto (fun t : ℝ => (1 + t ^ 2) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 := (tendsto_rpow_neg_atTop (y := -r) (by linarith)).comp h1
  simpa [Function.comp_def] using h2

theorem integrableOn_struveKDer {ν : ℂ} (hν : ν.re < 1 / 2) : IntegrableOn (struveKDer ν) (Ioi 0) := by
  set r := ν.re - 1 / 2 with hr
  have hr0 : r < 0 := by linarith
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ r) (2 * t * r * (1 + t ^ 2) ^ (r - 1)) t := fun t => by
    have h := ((hasDerivAt_pow 2 t).const_add 1).rpow_const (p := r) (Or.inl (by positivity))
    refine h.congr_deriv ?_
    push_cast; ring
  have hi := integrableOn_Ioi_deriv_of_nonpos' (a := 0) (fun t _ => hd t) (fun t ht => by
    have ht0 : 0 < t := ht
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr0.le) (by positivity))
    (tendsto_one_add_sq_rpow hr0)
  refine (hi.const_mul (‖ν - 1 / 2‖ / r)).mono' (continuous_struveKDer ν).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => le_of_eq ?_))
  have ht0 : 0 < t := ht
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hre : (ν - 1 / 2 - 1).re = r - 1 := by simp [hr]
  rw [struveKDer, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, hre, norm_mul, norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_ofNat]
  have := hr0.ne
  field_simp

/-- 11.5.2 integrated by parts, `(1 + ∫₀^∞ e^{−zt}((1 + t²)^{ν−½})′dt)/z`. -/
noncomputable def struveKParts (ν z : ℂ) : ℂ := (1 + ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * struveKDer ν t) / z

theorem norm_struveKInt_exp_le_one {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) : ‖cexp (-(z * t))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]; simp; positivity

theorem integrableOn_exp_mul_struveKDer {ν : ℂ} (hν : ν.re < 1 / 2) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ => cexp (-(z * t)) * struveKDer ν t) (Ioi 0) := by
  refine (integrableOn_struveKDer hν).norm.mono' ((by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).mul
    (continuous_struveKDer ν)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_struveKInt_exp_le_one hz (le_of_lt ht))

/-- `∫₀^T e^{−zt}(1 + t²)^{ν−½}dt` converges as `T → ∞` for `ℜz ≥ 0`, `z ≠ 0`, `ℜν < ½`. -/
theorem tendsto_struveKParts {ν : ℂ} (hν : ν.re < 1 / 2) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, struveKInt ν z t) atTop (𝓝 (struveKParts ν z)) := by
  have hc1 : Continuous fun t : ℝ => cexp (-(z * t)) * struveKDer ν t := (by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).mul (continuous_struveKDer ν)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(struveKInt ν z t) / z) (struveKInt ν z t - cexp (-(z * t)) * struveKDer ν t / z) t := fun t => by
    have h0 : HasDerivAt (fun t : ℝ => -(z * (t : ℂ))) (-z) t := by
      have h := (((hasDerivAt_id t).ofReal_comp).const_mul z).neg
      rw [ofReal_one, mul_one] at h
      exact h
    have h := ((h0.cexp.mul (hasDerivAt_one_add_sq_cpow ν t)).neg).div_const z
    refine h.congr_deriv ?_
    simp only [struveKInt]; field_simp; ring
  have hFTC : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, struveKInt ν z t =
      -(struveKInt ν z T) / z + 1 / z + (∫ t in (0 : ℝ)..T, cexp (-(z * t)) * struveKDer ν t) / z := fun T => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hd t)
      (((continuous_struveKInt ν z).sub (hc1.div_const z)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((continuous_struveKInt ν z).intervalIntegrable _ _) ((hc1.div_const z).intervalIntegrable _ _),
      intervalIntegral.integral_div] at h
    have h1 : struveKInt ν z 0 = 1 := by simp [struveKInt]
    rw [h1] at h
    linear_combination h
  have hT : Tendsto (fun T : ℝ => struveKInt ν z T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_add_sq_rpow (r := ν.re - 1 / 2) (by linarith))
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [norm_struveKInt]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz hT)))
  have hI := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_mul_struveKDer hν hz) tendsto_id
  have h := ((hT.neg.div_const z).add_const (1 / z)).add (hI.div_const z)
  rw [neg_zero, zero_div, zero_add, ← add_div] at h
  exact h.congr fun T => (hFTC T).symm

/-- 11.5.2 by parts, `ℜz > 0`. -/
theorem struveK_eq_parts {ν : ℂ} (hν : ν.re < 1 / 2) {z : ℂ} (hz : 0 < z.re) :
    struveK ν z = 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * struveKParts ν z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  rw [dlmf_11_5_2 ν hz]
  congr 1
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_struveKInt ν hz) tendsto_id) (tendsto_struveKParts hν hz.le hz0)

theorem continuousAt_struveK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt (struveK ν) z := by
  have hY : ContinuousAt (besselY ν) z := by
    have h : ContinuousAt (fun z => besselYL ν (log z)) z := (differentiable_besselYL ν).continuous.continuousAt.comp (continuousAt_clog hz)
    refine h.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (slitPlane_ne_zero hz)] with w hw
    exact besselYL_log ν hw
  exact (hasDerivAt_struveH_sub ν hz).continuousAt.sub hY

/-- 11.5.2 by parts holds for `ℜz ≥ 0`, `z ≠ 0`. -/
theorem struveK_eq_parts_boundary {ν : ℂ} (hν : ν.re < 1 / 2) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    struveK ν z = 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * struveKParts ν z := by
  have hs : z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun h2 => hz0 (Complex.ext h.symm h2)
  have hs2 : 1 / 2 * z ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hs ⊢
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, im_ofReal_mul]
    exact hs.imp (fun h => by positivity) fun h => mul_ne_zero (by norm_num) h
  have hp : Tendsto (fun ε : ℝ => z + ε) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun ε : ℝ => z + ε := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := (continuousAt_struveK ν hs).tendsto.comp hp
  have hpow : Tendsto (fun ε : ℝ => (1 / 2 * (z + ε)) ^ ν) (𝓝[>] 0) (𝓝 ((1 / 2 * z) ^ ν)) :=
    ((continuousAt_cpow_const (b := ν) hs2).tendsto).comp (hp.const_mul (1 / 2))
  have hint : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), cexp (-((z + ε) * t)) * struveKDer ν t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * struveKDer ν t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖struveKDer ν t‖) (Eventually.of_forall fun ε =>
      ((by fun_prop : Continuous fun t : ℝ => cexp (-((z + ε) * t))).mul (continuous_struveKDer ν)).aestronglyMeasurable) ?_
      (integrableOn_struveKDer hν).norm (Eventually.of_forall fun t => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have hε0 : 0 < ε := hε
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_struveKInt_exp_le_one (by simp; positivity) (le_of_lt ht))
    · have h : Continuous fun w : ℂ => cexp (-(w * t)) * struveKDer ν t := by fun_prop
      exact (h.tendsto z).comp hp
  have h2 := ((hpow.const_mul 2).div_const (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))).mul ((hint.const_add 1).div hp hz0)
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  exact struveK_eq_parts hν (by simp; positivity)

/-- **DLMF 11.5.2** as an improper integral, for `ℜz ≥ 0`, `z ≠ 0`, `ℜν < ½`. -/
theorem tendsto_struveK_boundary {ν : ℂ} (hν : ν.re < 1 / 2) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    Tendsto (fun T : ℝ => 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ t in (0 : ℝ)..T, cexp (-(z * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) atTop (𝓝 (struveK ν z)) := by
  rw [struveK_eq_parts_boundary hν hz hz0]
  exact (tendsto_struveKParts hν hz hz0).const_mul _

/-! ### 11.5.7 -/

/-- `2i(I_{−ν}(z) − 𝐋_ν(z)) = e^{iπν/2}𝐊_ν(ze^{−πi/2}) − e^{−iπν/2}𝐊_ν(ze^{πi/2})`, `z = e^w`. -/
theorem besselI_neg_sub_struveL_surface (ν w : ℂ) : 2 * I * (besselIL (-ν) w - struveLL ν w) =
    cexp (ν * π * I / 2) * struveKL ν (w - π / 2 * I) - cexp (-(ν * π * I / 2)) * struveKL ν (w + π / 2 * I) := by
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the Struve functions
  have s1 := struveLL_eq_HL ν w
  have s2 := (dlmf_11_4_16 ν (w + π / 2 * I) (-1)).1
  rw [show w + π / 2 * I + ((-1 : ℤ) : ℂ) * π * I = w - π / 2 * I by push_cast; ring,
    show ((-1 : ℤ) : ℂ) * π * I * (ν + 1) = -(ν * π * I / 2) + -(ν * π * I / 2) + -(π * I) by push_cast; ring, Complex.exp_add, Complex.exp_add,
    Complex.exp_neg (π * I), Complex.exp_pi_mul_I] at s2
  rw [show -(1 / 2 * π * I * ν) = -(ν * π * I / 2) by ring] at s1
  -- the Bessel functions
  have j1 := (dlmf_10_27_6_L ν w).1
  have j2 := (dlmf_10_27_6_L ν w).2
  have k1 := (besselKL_half_shift ν (w + π / 2 * I)).1
  have k2 := (besselKL_half_shift ν (w - π / 2 * I)).2
  rw [add_sub_cancel_right, hankelH1L] at k1
  rw [sub_add_cancel, hankelH2L] at k2
  have hs : sin (ν * π) = (cexp (-(ν * π * I / 2)) ^ 2 - cexp (ν * π * I / 2) ^ 2) * I / 2 := by
    rw [Complex.sin, sq, sq, ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> congr 1 <;> ring
  rw [dlmf_10_27_2_L, struveKL, struveKL, hs, s1, s2]
  clear s1 s2 hs
  generalize cexp (ν * π * I / 2) = e at *
  generalize cexp (-(ν * π * I / 2)) = e' at *
  generalize besselJL ν (w + π / 2 * I) = J1 at *
  generalize besselJL ν (w - π / 2 * I) = J2 at *
  generalize besselYL ν (w + π / 2 * I) = Y1 at *
  generalize besselYL ν (w - π / 2 * I) = Y2 at *
  generalize besselIL ν w = Iv at *
  generalize besselKL ν w = K at *
  generalize struveHL ν (w + π / 2 * I) = H1 at *
  have k1' : 2 / π * (e' * K) = I * (J1 + I * Y1) := by rw [k1]; field_simp
  have k2' : 2 / π * (e * K) = -(I * (J2 - I * Y2)) := by rw [k2]; field_simp
  have hA : e' * Y1 = I * Iv - 2 / π * (e' * K) * e' := by
    rw [k1']; linear_combination (-I) * j1 + (e' * Y1) * I_sq
  have hB : e * Y2 = -(I * Iv) - 2 / π * (e * K) * e := by
    rw [k2']; linear_combination I * j2 + (e * Y2) * I_sq
  linear_combination hB - hA + (2 / π * (e' ^ 2 - e ^ 2) * K + 2 * e' * H1) * I_sq + e' * H1 * hE

/-- `I_{−ν}(x) − 𝐋_ν(x) = (e^{iπν/2}𝐊_ν(−ix) − e^{−iπν/2}𝐊_ν(ix))/(2i)`, `x > 0`. -/
theorem besselI_neg_sub_struveL (ν : ℂ) {x : ℝ} (hx : 0 < x) : 2 * I * (besselI (-ν) x - struveL ν x) =
    cexp (ν * π * I / 2) * struveK ν (-I * x) - cexp (-(ν * π * I / 2)) * struveK ν (I * x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := besselI_neg_sub_struveL_surface ν (log x)
  have a : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
  rw [besselIL_log _ hx0, (struveL_log ν hx0).2.1, ← log_neg_I_mul_of_arg hx0 (by rw [a]; linarith [Real.pi_pos]),
    ← log_I_mul_of_arg hx0 (by rw [a]; linarith [Real.pi_pos]), (struveL_log ν (neg_I_mul_ne hx0)).2.2.1,
    (struveL_log ν (mul_ne_zero I_ne_zero hx0)).2.2.1] at h
  exact h

/-- **DLMF 11.5.7**: `I_{−ν}(x) − 𝐋_ν(x) = 2(½x)^ν/(√πΓ(ν+½)) ∫₀^∞ (1 + t²)^{ν−½} sin(xt)dt`, `x > 0`, `ℜν < ½`, as an improper integral
(absolutely convergent only for `ℜν < 0`). -/
theorem dlmf_11_5_7 {ν : ℂ} (hν : ν.re < 1 / 2) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun T : ℝ => 2 * (1 / 2 * (x : ℂ)) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ t in (0 : ℝ)..T, ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin (x * t)) atTop (𝓝 (besselI (-ν) x - struveL ν x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have a : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
  have p1 : (1 / 2 * (I * x)) ^ ν = cexp (ν * π * I / 2) * (1 / 2 * (x : ℂ)) ^ ν := by
    rw [half_cpow_eq_exp ν (mul_ne_zero I_ne_zero hx0), half_cpow_eq_exp ν hx0, log_I_mul_of_arg hx0 (by rw [a]; linarith [Real.pi_pos]),
      ← Complex.exp_add]
    congr 1; ring
  have p2 : (1 / 2 * (-I * x)) ^ ν = cexp (-(ν * π * I / 2)) * (1 / 2 * (x : ℂ)) ^ ν := by
    rw [half_cpow_eq_exp ν (neg_I_mul_ne hx0), half_cpow_eq_exp ν hx0, log_neg_I_mul_of_arg hx0 (by rw [a]; linarith [Real.pi_pos]),
      ← Complex.exp_add]
    congr 1; ring
  have h1 := (tendsto_struveK_boundary hν (z := I * x) (by simp) (mul_ne_zero I_ne_zero hx0)).const_mul (cexp (-(ν * π * I / 2)))
  have h2 := (tendsto_struveK_boundary hν (z := -I * x) (by simp) (neg_I_mul_ne hx0)).const_mul (cexp (ν * π * I / 2))
  have h := (h2.sub h1).const_mul ((2 * I)⁻¹)
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [← besselI_neg_sub_struveL ν hx, inv_mul_cancel_left₀ h2I] at h
  refine h.congr fun T => ?_
  have e : ∫ t in (0 : ℝ)..T, ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin (x * t) =
      (2 * I)⁻¹ * ((∫ t in (0 : ℝ)..T, cexp (-(-I * x * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) -
        ∫ t in (0 : ℝ)..T, cexp (-(I * x * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
    change _ = (2 * I)⁻¹ * ((∫ t in (0 : ℝ)..T, struveKInt ν (-I * x) t) - ∫ t in (0 : ℝ)..T, struveKInt ν (I * x) t)
    rw [← intervalIntegral.integral_sub ((continuous_struveKInt ν _).intervalIntegrable _ _) ((continuous_struveKInt ν _).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [struveKInt, Complex.sin, mul_inv, Complex.inv_I]
    rw [show -(-I * x * t) = x * t * I by ring, show -(I * x * t) = -(x * t) * I by ring]
    ring
  rw [e, p1, p2]
  generalize (∫ t in (0 : ℝ)..T, cexp (-(-I * x * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) = A1
  generalize (∫ t in (0 : ℝ)..T, cexp (-(I * x * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) = A2
  generalize Gamma (ν + 1 / 2) = G
  generalize (1 / 2 * (x : ℂ)) ^ ν = p
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hE
  linear_combination ((2 * I)⁻¹ * (2 * p * (((√π : ℝ) : ℂ) * G)⁻¹) * (A1 - A2)) * hE

end Azurite.DLMF
