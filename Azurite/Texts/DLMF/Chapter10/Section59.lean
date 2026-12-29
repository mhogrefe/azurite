/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14Inversion
public import Azurite.Texts.DLMF.Chapter10.Section54

@[expose] public section

/-!
# DLMF §10.59: Integrals of spherical Bessel functions

**10.59.1**, `∫_{−∞}^∞ e^{ibt}𝗃_n(t)dt`, real `b`. The integral does not converge absolutely.

* `dlmf_10_59_1`: for `b ≠ ±1` it converges as an improper integral, with independent limits at `−∞` and `∞`, to the printed value.
* `dlmf_10_59_1_pv`: for every `b` the Cauchy principal value `lim_{R → ∞}∫_{−R}^R` is the printed value.
* `dlmf_10_59_1_diverges`: for `b = ±1` the integral over `(0, ∞)` diverges (like `ln R`), so that there the printed values
  `½π(±i)ⁿ` are principal values only. DLMF does not say so.

Method: by 10.54.2, `2iⁿ𝗃_n` is the Fourier transform of `P_n` on `[−1, 1]`, so that the principal value is Fourier's inversion formula
1.14.3; the convergence and the divergence are from `𝗃_n(t) = t^{−1}sin(t − ½nπ) + O(t^{−2})` (10.52.3). (DLMF: 10.22.64 and 10.22.43.)
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The Fourier transform of `P_n` on `[−1, 1]` -/

/-- `P_n` on `[−1, 1]`, `0` elsewhere. -/
noncomputable def legendreBox (n : ℕ) (s : ℝ) : ℝ := if |s| ≤ 1 then (legendrePoly n).eval s else 0

theorem legendreBox_eq_indicator (n : ℕ) :
    (fun s => (legendreBox n s : ℂ)) = (Icc (-1 : ℝ) 1).indicator fun s => (legendreC n).eval (s : ℂ) := by
  funext s
  by_cases h : |s| ≤ 1
  · rw [indicator_of_mem (abs_le.1 h), legendreBox, ite_eq_left h, legendreC_eval_ofReal]
  · rw [indicator_of_notMem (fun h' => h (abs_le.2 h')), legendreBox, ite_eq_right h, ofReal_zero]

theorem integrable_legendreBox (n : ℕ) : Integrable fun s => (legendreBox n s : ℂ) := by
  rw [legendreBox_eq_indicator, integrable_indicator_iff measurableSet_Icc]
  exact ((legendreC n).continuous.comp continuous_ofReal).continuousOn.integrableOn_Icc

theorem intervalIntegral_exp_legendre' (n : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, cexp (I * z * t) * (legendreC n).eval (t : ℂ) = 2 * I ^ n * sphJ n z := by
  have hP := (legendreC n).continuous
  exact eq_of_eq_off_zero (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) (-1) 1)
    (continuous_const.mul (continuous_sphJ n)) (fun z hz => intervalIntegral_exp_legendre n hz) z

theorem dlmfFourier_legendreBox (n : ℕ) (x : ℝ) :
    dlmfFourier (fun s => (legendreBox n s : ℂ)) x = ((√(2 * π) : ℝ) : ℂ)⁻¹ * (2 * I ^ n * sphJ n x) := by
  rw [dlmfFourier, ← intervalIntegral_exp_legendre', intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have h := congrFun (legendreBox_eq_indicator n) s
  beta_reduce at h ⊢
  rw [h]
  by_cases hs : s ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hs, indicator_of_mem hs, mul_comm]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]

/-! ### One-sided limits and bounded variation -/

theorem boundedVariation_poly (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    BoundedVariationOn (fun s => (legendrePoly n).eval s) (Icc a b) := by
  have hC : ContDiff ℝ 1 fun s => (legendrePoly n).eval s := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (legendrePoly n).contDiff_aeval (R := ℝ) (𝕜 := ℝ) 1
  obtain ⟨K, hK⟩ := hC.contDiffOn.exists_lipschitzOnWith (s := Icc a b) one_ne_zero (convex_Icc _ _)
    isCompact_Icc
  have := hK.locallyBoundedVariationOn a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [inter_self] at this

theorem legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  have h := (legendreC_eval_one n).1
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, legendreC_eval_ofReal] at h
  exact_mod_cast h

/-- The inversion formula at `u` with `½(f(u+) + f(u−))`. -/
theorem tendsto_pv_of_limits (n : ℕ) {u δ : ℝ} (hδ : 0 < δ) (hbv : BoundedVariationOn (legendreBox n) (Icc (u - δ) (u + δ)))
    {p m : ℝ} (hp : Tendsto (legendreBox n) (𝓝[>] u) (𝓝 p)) (hm : Tendsto (legendreBox n) (𝓝[<] u) (𝓝 m)) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (-(I * u * t)) * sphJ n t) atTop (𝓝 (π * (-I) ^ n * (((p + m) / 2 : ℝ) : ℂ))) := by
  have hbv' : BoundedVariationOn (fun s => (legendreBox n s : ℂ)) (Icc (u - δ) (u + δ)) :=
    isometry_ofReal.lipschitzWith.comp_boundedVariationOn hbv
  have h := (dlmf_1_14_3 (integrable_legendreBox n) hδ hbv' ((continuous_ofReal.tendsto p).comp hp)
    ((continuous_ofReal.tendsto m).comp hm)).const_mul (π * (-I) ^ n)
  have hI : (-I : ℂ) ^ n * I ^ n = 1 := by rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  have hs : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := sqrt_two_pi_ne_zero
  have hs2 : ((√(2 * π) : ℝ) : ℂ) * ((√(2 * π) : ℝ) : ℂ) = 2 * π := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have e : (((p + m) / 2 : ℝ) : ℂ) = ((p : ℂ) + m) / 2 := by push_cast; ring
  rw [e]
  refine h.congr fun R => ?_
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [dlmfFourier_legendreBox, show I * (t : ℂ) * u = I * u * t by ring]
  have hπ : (2 * π : ℂ) ≠ 0 := by rw [← hs2]; exact mul_ne_zero hs hs
  have e2 : ((√(2 * π) : ℝ) : ℂ)⁻¹ * ((√(2 * π) : ℝ) : ℂ)⁻¹ * (2 * π) = 1 := by rw [← hs2]; field_simp
  linear_combination (cexp (-(I * u * t)) * sphJ n t * (-I) ^ n * I ^ n) * e2 + (cexp (-(I * u * t)) * sphJ n t) * hI

theorem pv_inside (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (-(I * u * t)) * sphJ n t) atTop
      (𝓝 (π * (-I) ^ n * ((legendrePoly n).eval u : ℝ))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have hδ : 0 < min (1 - u) (1 + u) := lt_min (by linarith) (by linarith)
  have hE : EqOn (legendreBox n) (fun s => (legendrePoly n).eval s) (Icc (u - min (1 - u) (1 + u)) (u + min (1 - u) (1 + u))) :=
    fun s hs => ite_eq_left (abs_le.2 ⟨by linarith [hs.1, min_le_right (1 - u) (1 + u)], by linarith [hs.2, min_le_left (1 - u) (1 + u)]⟩)
  have hev : legendreBox n =ᶠ[𝓝 u] fun s => (legendrePoly n).eval s :=
    Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hE
  have ht : Tendsto (legendreBox n) (𝓝 u) (𝓝 ((legendrePoly n).eval u)) := ((legendrePoly n).continuous.tendsto u).congr' hev.symm
  have h := tendsto_pv_of_limits n hδ (by
    unfold BoundedVariationOn; rw [eVariationOn.congr hE]; exact boundedVariation_poly n (by linarith))
    (ht.mono_left nhdsWithin_le_nhds) (ht.mono_left nhdsWithin_le_nhds)
  rwa [add_self_div_two] at h

theorem pv_outside (n : ℕ) {u : ℝ} (hu : 1 < |u|) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (-(I * u * t)) * sphJ n t) atTop (𝓝 0) := by
  have hδ : 0 < (|u| - 1) / 2 := by linarith
  have hE : EqOn (legendreBox n) (fun _ => 0) (Icc (u - (|u| - 1) / 2) (u + (|u| - 1) / 2)) := fun s hs => ite_eq_right fun h => by
    have h1 : |u| ≤ |s| + |u - s| := by have := abs_add_le s (u - s); rwa [add_sub_cancel] at this
    have h2 : |u - s| ≤ (|u| - 1) / 2 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    linarith
  have hev : legendreBox n =ᶠ[𝓝 u] fun _ => 0 := Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hE
  have ht : Tendsto (legendreBox n) (𝓝 u) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
  have h := tendsto_pv_of_limits n hδ (by
    unfold BoundedVariationOn; rw [eVariationOn.congr hE]
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (eVariationOn.constant_on (by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩; rfl)).le)
    (ht.mono_left nhdsWithin_le_nhds) (ht.mono_left nhdsWithin_le_nhds)
  simpa using h

theorem pv_one (n : ℕ) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (-(I * (1 : ℝ) * t)) * sphJ n t) atTop (𝓝 (π / 2 * (-I) ^ n)) := by
  have h1 : EqOn (legendreBox n) (fun s => (legendrePoly n).eval s) (Icc 0 1) := fun s hs =>
    ite_eq_left (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
  have h2 : AntitoneOn (legendreBox n) (Icc 1 2) := fun s hs t ht hst => by
    rcases hs.1.eq_or_lt with rfl | hs1
    · rw [legendreBox, legendreBox, ite_eq_left (by simp : |(1 : ℝ)| ≤ 1), legendrePoly_eval_one]
      split_ifs with h
      · rw [le_antisymm (abs_le.1 h).2 hst, legendrePoly_eval_one]
      · exact zero_le_one
    · have a : ∀ x : ℝ, 1 < x → ¬|x| ≤ 1 := fun x hx h => by linarith [(abs_le.1 h).2]
      rw [legendreBox, legendreBox, ite_eq_right (a s hs1), ite_eq_right (a t (hs1.trans_le hst))]
  have hbv : BoundedVariationOn (legendreBox n) (Icc ((1 : ℝ) - 1) (1 + 1)) := by
    have e := eVariationOn.Icc_add_Icc (legendreBox n) (a := 0) (b := 1) (c := 2) (s := univ) zero_le_one one_le_two (mem_univ _)
    simp only [univ_inter] at e
    unfold BoundedVariationOn
    rw [sub_self, one_add_one_eq_two, ← e]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · rw [eVariationOn.congr h1]; exact boundedVariation_poly n zero_le_one
    · have := (IsometryEquiv.neg ℝ).isometry.lipschitzWith.comp_boundedVariationOn
        (h2.neg.locallyBoundedVariationOn 1 2 ⟨le_rfl, one_le_two⟩ ⟨one_le_two, le_rfl⟩)
      rw [inter_self] at this
      exact ne_top_of_le_ne_top this (eVariationOn.eq_of_eqOn fun s _ => by simp).le
  have hp : Tendsto (legendreBox n) (𝓝[>] 1) (𝓝 0) := tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 1 < x) =>
    (ite_eq_right fun h => by linarith [(abs_le.1 h).2]).symm)
  have hm : Tendsto (legendreBox n) (𝓝[<] 1) (𝓝 1) := by
    have h3 := ((legendrePoly n).continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [legendrePoly_eval_one] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with x hx hx0
    exact (h1 ⟨le_of_lt hx0, le_of_lt hx⟩).symm
  have h := tendsto_pv_of_limits n one_pos hbv hp hm
  have e : (π : ℂ) * (-I) ^ n * (((0 + 1) / 2 : ℝ) : ℂ) = π / 2 * (-I) ^ n := by push_cast; ring
  rwa [e] at h

/-! ### The printed value -/

/-- The right side of 10.59.1. -/
noncomputable def sphFourier (n : ℕ) (b : ℝ) : ℂ :=
  if |b| < 1 then π * I ^ n * ((legendrePoly n).eval b : ℝ)
  else if b = 1 then 1 / 2 * π * I ^ n else if b = -1 then 1 / 2 * π * (-I) ^ n else 0

theorem continuous_sphIntegrand (n : ℕ) (b : ℝ) : Continuous fun t : ℝ => cexp (I * b * t) * sphJ n t :=
  (by fun_prop : Continuous fun t : ℝ => cexp (I * b * t)).mul ((continuous_sphJ n).comp continuous_ofReal)

/-- `t ↦ −t`. -/
theorem integral_sph_reflect (n : ℕ) (b x y : ℝ) : ∫ t in x..y, cexp (I * b * t) * sphJ n t =
    (-1) ^ n * ∫ t in (-y)..(-x), cexp (I * ((-b : ℝ) : ℂ) * t) * sphJ n t := by
  rw [← intervalIntegral.integral_comp_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [ofReal_neg, ofReal_neg, (dlmf_10_47_14 n t).1, show I * -(b : ℂ) * -t = I * b * t by ring]
  linear_combination (-(cexp (I * b * t) * sphJ n t)) * neg_one_pow_sq n

/-- **DLMF 10.59.1** as a Cauchy principal value, for every real `b`. -/
theorem dlmf_10_59_1_pv (n : ℕ) (b : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (I * b * t) * sphJ n t) atTop (𝓝 (sphFourier n b)) := by
  have hc : ∀ R : ℝ, ∫ t in (-R)..R, cexp (-(I * ((-b : ℝ) : ℂ) * t)) * sphJ n t = ∫ t in (-R)..R, cexp (I * b * t) * sphJ n t :=
    fun R => intervalIntegral.integral_congr fun t _ => by
      congr 2; push_cast; ring
  unfold sphFourier
  split_ifs with h1 h2 h3
  · have h := pv_inside n (u := -b) (by rwa [abs_neg])
    simp only [hc] at h
    rw [eval_neg_legendreP] at h
    refine h.trans_eq ?_
    have e : (-I : ℂ) ^ n * (-1) ^ n = I ^ n := by rw [← mul_pow]; congr 1; ring
    push_cast
    rw [← e]; ring_nf
  · subst h2
    have h := (pv_one n).const_mul ((-1) ^ n)
    have e : (-1 : ℂ) ^ n * (π / 2 * (-I) ^ n) = 1 / 2 * π * I ^ n := by
      rw [show (I : ℂ) ^ n = (-1) ^ n * (-I) ^ n by rw [← mul_pow]; congr 1; ring]; ring
    rw [e] at h
    refine h.congr fun R => ?_
    rw [integral_sph_reflect n 1, neg_neg]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2; push_cast; ring
  · subst h3
    have h := pv_one n
    rw [show (π / 2 * (-I) ^ n : ℂ) = 1 / 2 * π * (-I) ^ n by ring] at h
    refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
    congr 2; push_cast; ring
  · have hb : 1 < |-b| := by
      rw [abs_neg]
      refine lt_of_le_of_ne (not_lt.1 h1) fun h => ?_
      rcases eq_or_eq_neg_of_abs_eq h.symm with h | h
      · exact h2 h
      · exact h3 h
    simpa only [hc] using pv_outside n hb

/-! ### Convergence on a half-line -/

/-- `∫_1^R e^{ict}/t dt` converges for `c ≠ 0`. -/
theorem exists_tendsto_exp_div {c : ℝ} (hc : c ≠ 0) :
    ∃ L : ℂ, Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, cexp (I * c * t) / t) atTop (𝓝 L) := by
  have hIc : I * (c : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hc)
  have hn : ∀ t : ℝ, ‖cexp (I * c * t)‖ = 1 := fun t => by
    rw [show I * (c : ℂ) * t = ((c * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hint : IntegrableOn (fun t : ℝ => cexp (I * c * t) / (I * c * (t : ℂ) ^ 2)) (Ioi 1) := by
    have h2 : IntegrableOn (fun t : ℝ => |c|⁻¹ * t ^ (-2 : ℝ)) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine Integrable.mono' h2 ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 1 < t) => ?_))
    · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : 1 < t) => ?_) measurableSet_Ioi
      exact mul_ne_zero hIc (pow_ne_zero _ (ofReal_ne_zero.2 (by linarith)))
    · rw [norm_div, hn, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_pow, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        Real.rpow_neg (by linarith), one_div, mul_inv]
      norm_cast
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
  have h0 : Tendsto (fun R : ℝ => cexp (I * c * R) / (I * c * R)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun R : ℝ => |c|⁻¹ * R⁻¹) atTop (𝓝 (|c|⁻¹ * 0)) := tendsto_inv_atTop_zero.const_mul _
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [norm_div, hn, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR.le, one_div, mul_inv]
  refine ⟨_, ((h0.sub_const (cexp (I * c * (1 : ℝ)) / (I * c * (1 : ℝ)))).add hlim).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hpos : ∀ t ∈ uIcc 1 R, (t : ℂ) ≠ 0 := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact ofReal_ne_zero.2 (by linarith [ht.1])
  have hd : ∀ t ∈ uIcc 1 R, HasDerivAt (fun t : ℝ => cexp (I * c * t) / (I * c * t))
      (cexp (I * c * t) / t - cexp (I * c * t) / (I * c * (t : ℂ) ^ 2)) t := fun t ht => by
    have ht0 := hpos t ht
    have h1 : HasDerivAt (fun t : ℂ => I * c * t) (I * c) (t : ℂ) := by simpa using (hasDerivAt_id (t : ℂ)).const_mul (I * c)
    refine ((h1.cexp.fun_div h1 (mul_ne_zero hIc ht0)).comp_ofReal).congr_deriv ?_
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
    field_simp
  have i1 : IntervalIntegrable (fun t : ℝ => cexp (I * c * t) / t) volume 1 R :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hpos).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => cexp (I * c * t) / (I * c * (t : ℂ) ^ 2)) volume 1 R :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => mul_ne_zero hIc (pow_ne_zero _ (hpos t ht))).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2] at h
  simp only [id]
  linear_combination -h

/-- `∫_0^R e^{ibt}𝗃_n(t)dt = ½i(iⁿE(b − 1) − i^{−n}E(b + 1)) +` a convergent term, `E(c) = ∫_1^R e^{ict}/t dt`. -/
theorem exists_sph_half_line (n : ℕ) (b : ℝ) : ∃ g : ℝ → ℂ, (∃ L, Tendsto g atTop (𝓝 L)) ∧
    ∀ R : ℝ, 1 ≤ R → ∫ t in (0 : ℝ)..R, cexp (I * b * t) * sphJ n t =
      I / 2 * (I ^ n * (∫ t in (1 : ℝ)..R, cexp (I * ((b - 1 : ℝ) : ℂ) * t) / t) -
        (I ^ n)⁻¹ * ∫ t in (1 : ℝ)..R, cexp (I * ((b + 1 : ℝ) : ℂ) * t) / t) + g R := by
  obtain ⟨C, hC, hb⟩ := dlmf_10_52_3_bound n
  set r : ℝ → ℂ := fun t => cexp (I * b * t) * (sphJ n t - (t : ℂ)⁻¹ * Complex.sin (t - 1 / 2 * n * π)) with hr
  have hrc : ContinuousOn r (Ici 1) := by
    refine ContinuousOn.mul (by fun_prop) (((continuous_sphJ n).comp continuous_ofReal).continuousOn.sub
      (ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun t (ht : 1 ≤ t) => ofReal_ne_zero.2 (by linarith)) (by fun_prop)))
  have hn : ∀ t : ℝ, ‖cexp (I * b * t)‖ = 1 := fun t => by
    rw [show I * (b : ℂ) * t = ((b * t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hint : IntegrableOn r (Ioi 1) := by
    have h2 : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine Integrable.mono' h2 ((hrc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 1 < t) => ?_))
    have ht0 : 0 < t := by linarith
    have h := (hb t (by rw [norm_real, Real.norm_of_nonneg ht0.le]; exact ht.le)).1
    rw [ofReal_im, abs_zero, Real.exp_zero, norm_real, Real.norm_of_nonneg ht0.le] at h
    rw [hr, norm_mul, hn, one_mul]
    refine h.trans_eq ?_
    rw [Real.rpow_neg ht0.le, one_div]; norm_cast
  refine ⟨fun R => (∫ t in (0 : ℝ)..1, cexp (I * b * t) * sphJ n t) + ∫ t in (1 : ℝ)..R, r t,
    ⟨_, (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).const_add _⟩, fun R hR => ?_⟩
  have hc := continuous_sphIntegrand n b
  have hpos : ∀ t ∈ uIcc 1 R, (t : ℂ) ≠ 0 := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact ofReal_ne_zero.2 (by linarith [ht.1])
  have iE : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => cexp (I * (c : ℂ) * t) / t) volume 1 R := fun c =>
    (ContinuousOn.div (by fun_prop) (by fun_prop) hpos).intervalIntegrable
  have ir : IntervalIntegrable r volume 1 R := (hrc.mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 R)]
  have e : ∫ t in (1 : ℝ)..R, cexp (I * b * t) * sphJ n t =
      ∫ t in (1 : ℝ)..R, (I / 2 * (I ^ n * (cexp (I * ((b - 1 : ℝ) : ℂ) * t) / t) -
        (I ^ n)⁻¹ * (cexp (I * ((b + 1 : ℝ) : ℂ) * t) / t)) + r t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 := hpos t ht
    have h1 := cexp_sub_half_pi n (t : ℂ)
    have h2 : cexp (-(t - 1 / 2 * n * π : ℂ) * I) = I ^ n * cexp (-(I * t)) := by
      rw [neg_mul, Complex.exp_neg, h1, mul_inv, inv_inv, ← Complex.exp_neg]
    have h3 : cexp (I * ((b - 1 : ℝ) : ℂ) * t) = cexp (I * b * t) * cexp (-(I * t)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h4 : cexp (I * ((b + 1 : ℝ) : ℂ) * t) = cexp (I * b * t) * cexp (I * t) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [hr]
    rw [Complex.sin, h1, h2, h3, h4]
    ring
  rw [e, intervalIntegral.integral_add ((((iE (b - 1)).const_mul _).sub ((iE (b + 1)).const_mul _)).const_mul _) ir,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((iE (b - 1)).const_mul _) ((iE (b + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- For `b ≠ ±1` the integral over `(0, ∞)` converges. -/
theorem exists_tendsto_sph_half_line (n : ℕ) {b : ℝ} (hb : |b| ≠ 1) :
    ∃ L : ℂ, Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, cexp (I * b * t) * sphJ n t) atTop (𝓝 L) := by
  obtain ⟨g, ⟨L, hL⟩, h⟩ := exists_sph_half_line n b
  obtain ⟨L₁, h1⟩ := exists_tendsto_exp_div (c := b - 1) fun h => hb (by rw [sub_eq_zero.1 h, abs_one])
  obtain ⟨L₂, h2⟩ := exists_tendsto_exp_div (c := b + 1) fun h => hb (by rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_one])
  exact ⟨_, ((((h1.const_mul (I ^ n)).sub (h2.const_mul (I ^ n)⁻¹)).const_mul (I / 2)).add hL).congr'
    ((eventually_ge_atTop 1).mono fun R hR => (h R hR).symm)⟩

/-- **DLMF 10.59.1** for `b ≠ ±1`: an improper integral, with independent limits at both ends. -/
theorem dlmf_10_59_1 (n : ℕ) {b : ℝ} (hb : |b| ≠ 1) :
    Tendsto (fun p : ℝ × ℝ => ∫ t in (-p.1)..p.2, cexp (I * b * t) * sphJ n t) (atTop ×ˢ atTop) (𝓝 (sphFourier n b)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_sph_half_line n hb
  obtain ⟨M, hM⟩ := exists_tendsto_sph_half_line n (b := -b) (by rwa [abs_neg])
  have hc := continuous_sphIntegrand n b
  have e : ∀ S R : ℝ, ∫ t in (-S)..R, cexp (I * b * t) * sphJ n t =
      (-1) ^ n * (∫ t in (0 : ℝ)..S, cexp (I * ((-b : ℝ) : ℂ) * t) * sphJ n t) + ∫ t in (0 : ℝ)..R, cexp (I * b * t) * sphJ n t :=
    fun S R => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-S) 0) (hc.intervalIntegrable 0 R),
        integral_sph_reflect n b (-S) 0, neg_neg, neg_zero]
  have h : Tendsto (fun p : ℝ × ℝ => ∫ t in (-p.1)..p.2, cexp (I * b * t) * sphJ n t) (atTop ×ˢ atTop) (𝓝 ((-1) ^ n * M + L)) := by
    simp only [e]
    exact ((hM.comp tendsto_fst).const_mul _).add (hL.comp tendsto_snd)
  have h2 := h.comp (tendsto_id.prodMk tendsto_id : Tendsto (fun R : ℝ => (R, R)) atTop (atTop ×ˢ atTop))
  rwa [tendsto_nhds_unique h2 (dlmf_10_59_1_pv n b)] at h

/-- For `b = ±1` the integral over `(0, ∞)` diverges: 10.59.1 is then a principal value only. -/
theorem dlmf_10_59_1_diverges (n : ℕ) {b : ℝ} (hb : |b| = 1) :
    ¬∃ L : ℂ, Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, cexp (I * b * t) * sphJ n t) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨g, ⟨G, hG⟩, h⟩ := exists_sph_half_line n b
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have hI2 : I / 2 ≠ 0 := div_ne_zero I_ne_zero two_ne_zero
  have hlog : ∀ R : ℝ, 1 ≤ R → ∫ t in (1 : ℝ)..R, cexp (I * ((0 : ℝ) : ℂ) * t) / t = (Real.log R : ℂ) := fun R hR => by
    have e : ∀ t : ℝ, cexp (I * ((0 : ℝ) : ℂ) * t) / t = ((t⁻¹ : ℝ) : ℂ) := fun t => by simp
    simp only [e]
    rw [intervalIntegral.integral_ofReal, integral_inv_of_pos one_pos (by linarith), div_one]
  have key : ∀ M : ℂ, ¬Tendsto (fun R : ℝ => (Real.log R : ℂ)) atTop (𝓝 M) := fun M hM =>
    not_tendsto_nhds_of_tendsto_atTop Real.tendsto_log_atTop _ ((continuous_re.tendsto _).comp hM)
  rcases eq_or_eq_neg_of_abs_eq hb with rfl | rfl
  · obtain ⟨M, hM⟩ := exists_tendsto_exp_div (c := 1 + 1) (by norm_num)
    refine key _ ((((((hL.sub hG).const_mul (I / 2)⁻¹).add (hM.const_mul (I ^ n)⁻¹))).const_mul (I ^ n)⁻¹).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [h R hR, sub_self, hlog R hR, add_sub_cancel_right, inv_mul_cancel_left₀ hI2, sub_add_cancel, inv_mul_cancel_left₀ hI]
  · obtain ⟨M, hM⟩ := exists_tendsto_exp_div (c := -1 - 1) (by norm_num)
    refine key _ (((((hM.const_mul (I ^ n)).sub ((hL.sub hG).const_mul (I / 2)⁻¹))).const_mul (I ^ n)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [h R hR, neg_add_cancel, hlog R hR, add_sub_cancel_right, inv_mul_cancel_left₀ hI2, sub_sub_cancel, mul_inv_cancel_left₀ hI]

end Azurite.DLMF
