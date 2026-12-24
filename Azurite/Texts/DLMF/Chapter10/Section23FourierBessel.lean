/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23FBArc
public import Azurite.Texts.DLMF.Chapter1.Section14LaplaceInversion

@[expose] public section

/-!
# DLMF §10.23(iii): Fourier–Bessel expansions, 10.23.18–10.23.21

By `fb_contour` the `n`-th partial sum is Hankel's truncated inversion integral of order `ν` for
`t^{1/2}f(t)` on `(0, 1)`, up to `R` between `j_{ν,n}` and `j_{ν,n+1}`, plus the arc term. The first tends to
`½(f(x+) + f(x−))x^{1/2}` as in 10.22.77, the second to `0` (`tendsto_fbK`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 10.23.19**: `a_m = 2/J_{ν+1}(j_{ν,m})²·∫₀¹ tf(t)J_ν(j_{ν,m}t)dt`. -/
noncomputable def fbCoeff (ν : ℝ) (f : ℝ → ℂ) (j : ℝ) : ℂ :=
  2 / besselJ ((ν + 1 : ℝ) : ℂ) j ^ 2 * ∫ t in (0 : ℝ)..1, t * f t * besselJ ν (j * t)

/-- `t^{1/2}f(t)` on `(0, 1)`. -/
noncomputable def fbExt (f : ℝ → ℂ) : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator fun t => ((√t : ℝ) : ℂ) * f t

theorem jr_sq {ν j : ℝ} (hj : 0 < j) : ((jr ν j : ℂ)) ^ 2 = j * besselJ ν j ^ 2 := by
  rw [← sJ_ofReal ν hj, sJ, ofReal_cpow_half_sqrt hj.le, mul_pow, ← ofReal_pow, Real.sq_sqrt hj.le]

theorem fbCoeff_term {ν x j : ℝ} (hx : 0 < x) (hj : 0 < j) (f : ℝ → ℂ) :
    ((√x : ℝ) : ℂ) * (fbCoeff ν f j * besselJ ν (j * x)) =
      ∫ t in Ioc (0 : ℝ) 1, fbExt f t * (fbRho ν x t j : ℂ) := by
  rw [fbCoeff, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, mul_right_comm, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  beta_reduce
  rw [fbExt, indicator_of_mem ht, fbRho]
  have hjc : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 hj.ne'
  have h1 : ((√j : ℝ) : ℂ) * ((√j : ℝ) : ℂ) = j := by rw [← ofReal_mul, Real.mul_self_sqrt hj.le]
  have h2 : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by rw [← ofReal_mul, Real.mul_self_sqrt ht.1.le]
  push_cast
  rw [jr_mul_ofReal ν hx hj, jr_mul_ofReal ν ht.1 hj, jr_sq hj, Real.sqrt_mul hx.le,
    Real.sqrt_mul ht.1.le, mul_comm (j : ℂ) x, mul_comm (j : ℂ) t]
  push_cast
  rw [show ((√t : ℝ) : ℂ) * f t * (2 * (besselJ ν (x * j) * (((√x : ℝ) : ℂ) * ((√j : ℝ) : ℂ)) *
      (besselJ ν (t * j) * (((√t : ℝ) : ℂ) * ((√j : ℝ) : ℂ)))) / (j * besselJ ((ν : ℂ) + 1) j ^ 2)) =
    (((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ)) * (((√j : ℝ) : ℂ) * ((√j : ℝ) : ℂ)) * f t * (2 * (besselJ ν (x * j) *
      ((√x : ℝ) : ℂ) * besselJ ν (t * j)) / (j * besselJ ((ν : ℂ) + 1) j ^ 2)) by ring, h1, h2,
    show (2 : ℂ) * (besselJ ν (x * j) * ((√x : ℝ) : ℂ) * besselJ ν (t * j)) /
      (j * besselJ ((ν : ℂ) + 1) j ^ 2) = (j : ℂ)⁻¹ * (2 * (besselJ ν (x * j) * ((√x : ℝ) : ℂ) *
        besselJ ν (t * j)) / besselJ ((ν : ℂ) + 1) j ^ 2) by
      rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ (j : ℂ), mul_comm]]
  have h3 : (j : ℂ) * (j : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hjc
  linear_combination (-(t * f t * (2 * (besselJ ν (x * j) * ((√x : ℝ) : ℂ) *
        besselJ ν (t * j)) / besselJ ((ν : ℂ) + 1) j ^ 2))) * h3

theorem integrable_fbRho {ν x j : ℝ} (hν : -(1 / 2) ≤ ν) (hj : 0 < j) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Ioc 0 1)) :
    IntegrableOn (fun t => F t * (fbRho ν x t j : ℂ)) (Ioc 0 1) := by
  obtain ⟨A, hA0, hA⟩ := exists_sJ_exp_bound hν
  have h1 : ContinuousOn (fun t : ℝ => (fbRho ν x t j : ℂ)) (Ioc 0 1) := by
    refine continuous_ofReal.comp_continuousOn (ContinuousOn.div_const (continuousOn_const.mul
      (continuousOn_const.mul ?_)) _)
    exact (continuousOn_jr ν).comp (by fun_prop) fun t ht => mul_pos ht.1 hj
  refine hF.mul_bdd (c := |2 / jr (ν + 1) j ^ 2 * jr ν (x * j)| * A)
    (h1.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htj := mul_pos ht.1 hj
  have h2 := hA _ (ofReal_mem_quad htj)
  rw [ofReal_im, Real.exp_zero, mul_one, sJ_ofReal ν htj, norm_real, Real.norm_eq_abs] at h2
  rw [norm_real, Real.norm_eq_abs, fbRho, show 2 * (jr ν (x * j) * jr ν (t * j)) / jr (ν + 1) j ^ 2 =
    2 / jr (ν + 1) j ^ 2 * jr ν (x * j) * jr ν (t * j) by ring, abs_mul]
  gcongr

theorem boundedVariationOn_ofReal_mono {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : MonotoneOn g (Icc a b)) : BoundedVariationOn (fun t => (g t : ℂ)) (Icc a b) := by
  have h1 : BoundedVariationOn g (Icc a b) := by
    have h2 := hg.eVariationOn_le (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    rw [inter_self] at h2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  exact Complex.isometry_ofReal.lipschitz.comp_boundedVariationOn h1

/-- **DLMF 10.23.20** (Fourier–Bessel series), `ν ≥ −½`: if `∫₀¹ t^{1/2}|f(t)|dt < ∞` (**10.23.18**) and `f`
has bounded variation near `x`, `0 < x < 1`, then
`½f(x−) + ½f(x+) = ∑_{m≥1} a_mJ_ν(j_{ν,m}x)` (`lim` of the partial sums), `a_m` from 10.23.19 and `j` the
increasing enumeration of the positive zeros of `J_ν`. -/
theorem dlmf_10_23_20 {ν : ℝ} (hν : -(1 / 2) ≤ ν) {j : ℕ → ℝ} (hj : IsBesselZeroSeq ν j) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t : ℝ => ((√t : ℝ) : ℂ) * f t) (Ioo 0 1)) {x δ : ℝ} (hδ : 0 < δ)
    (hδx : δ < x) (hx1 : x + δ < 1) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, fbCoeff ν f (j m) * besselJ ν (j m * x)) atTop
      (𝓝 (1 / 2 * Lm + 1 / 2 * Lp)) := by
  have hν1 : -1 < ν := by linarith
  have hx : 0 < x := hδ.trans hδx
  have hx1' : x < 1 := by linarith
  have hsx : ((√x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
  set F := fbExt f with hFdef
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioo).2 hf
  have hFw : IntegrableOn (fun y => htWeight ν y * ‖F y‖) (Ioi 0) :=
    integrableOn_htWeight_mul hF.integrableOn fun h => absurd h (by linarith)
  -- `F` near `x`
  have hin : ∀ t ∈ Icc (x - δ) (x + δ), t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hFeq : ∀ t ∈ Icc (x - δ) (x + δ), F t = ((√t : ℝ) : ℂ) * f t := fun t ht =>
    indicator_of_mem (hin t ht) _
  have hFbv : BoundedVariationOn F (Icc (x - δ) (x + δ)) := by
    have h1 : BoundedVariationOn (fun t : ℝ => ((√t : ℝ) : ℂ)) (Icc (x - δ) (x + δ)) :=
      boundedVariationOn_ofReal_mono (by linarith) fun a _ b _ hab => Real.sqrt_le_sqrt hab
    refine bv_of_eqOn (boundedVariationOn_mul h1 hbv (A := 1)
      (B := ‖f x‖ + (eVariationOn f (Icc (x - δ) (x + δ))).toReal) (fun t ht => ?_) fun t ht => ?_)
        fun t ht => (hFeq t ht).symm
    · rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (hin t ht).2.le
    · have h2 := hbv.dist_le ht (⟨by linarith, by linarith⟩ : x ∈ Icc (x - δ) (x + δ))
      rw [dist_eq_norm] at h2
      have h3 := norm_add_le (f x) (f t - f x)
      rw [add_sub_cancel] at h3
      linarith
  have hev : (fun t : ℝ => ((√t : ℝ) : ℂ) * f t) =ᶠ[𝓝 x] F := by
    filter_upwards [Icc_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)] with t ht
    exact (hFeq t ht).symm
  have hsq : Tendsto (fun t : ℝ => ((√t : ℝ) : ℂ)) (𝓝 x) (𝓝 ((√x : ℝ) : ℂ)) :=
    (continuous_ofReal.comp Real.continuous_sqrt).tendsto x
  have hFp : Tendsto F (𝓝[>] x) (𝓝 (((√x : ℝ) : ℂ) * Lp)) :=
    ((hsq.mono_left nhdsWithin_le_nhds).mul hp).congr' (hev.filter_mono nhdsWithin_le_nhds)
  have hFm : Tendsto F (𝓝[<] x) (𝓝 (((√x : ℝ) : ℂ) * Lm)) :=
    ((hsq.mono_left nhdsWithin_le_nhds).mul hm).congr' (hev.filter_mono nhdsWithin_le_nhds)
  -- Hankel's integral
  have hδ0 : (0 : ℝ) < x - δ := by linarith
  have t1 : Tendsto (fun R : ℝ => ∫ y in Ioi (0 : ℝ), F y * (htK ν R x y : ℂ)) atTop
      (𝓝 ((((√x : ℝ) : ℂ) * Lp + ((√x : ℝ) : ℂ) * Lm) / 2)) := by
    obtain ⟨i1, h1⟩ := tendsto_dirichlet hδ hδ0 hF.integrableOn hFbv hFp hFm
    have h2 := (tendsto_hankel_error hν1 le_rfl hδ hδ0 hF.integrableOn hFw).add h1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have i2 := integrableOn_hankK hν1 le_rfl hx hF.integrableOn hFw hR
    have i3 : IntegrableOn (fun y => F y * ((htK ν R x y -
        1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) (Ioi 0) :=
      (i2.sub (i1 R)).congr (Eventually.of_forall fun y => by
        simp only [Pi.sub_apply]; push_cast; ring)
    rw [← integral_add i3 (i1 R)]
    exact integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
  obtain ⟨K, hK, hKb⟩ := hj.exists_fbRad_between
  have hF1 : IntegrableOn F (Ioc 0 1) := hF.integrableOn
  obtain ⟨i4, t2⟩ := tendsto_fbK hν hx hx1' hF1
  have t3 := (t1.comp ((tendsto_fbRad ν).comp hK)).add (t2.comp hK)
  rw [add_zero] at t3
  -- the partial sums
  have hsum : ∀ᶠ n in atTop, ((√x : ℝ) : ℂ) *
      ∑ m ∈ Finset.range (n + 1), fbCoeff ν f (j m) * besselJ ν (j m * x) =
      (∫ y in Ioi (0 : ℝ), F y * (htK ν (fbRad ν (K n)) x y : ℂ)) +
        ∫ t in Ioc (0 : ℝ) 1, F t * ((fbK ν x (K n) t).re : ℂ) := by
    filter_upwards [hKb, hK.eventually i4] with n hn hi4
    set R := fbRad ν (K n) with hR
    have hR0 : 0 < R := (hj.pos n).trans hn.1
    set Z : Finset ℝ := (Finset.range (n + 1)).image j with hZ
    have hZ1 : ∀ s ∈ Z, 0 < s ∧ besselJ ν s = 0 := fun s hs => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨hj.pos m, hj.zero m⟩
    have hZ2 : ∀ s ∈ Z, s < R := fun s hs => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs
      exact (hj.strictMono.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans_lt hn.1
    have hZ3 : ∀ s : ℝ, 0 < s → s ≤ R → besselJ ν s = 0 → s ∈ Z := fun s hs hsR h0 => by
      obtain ⟨m, rfl⟩ := hj.complete s hs h0
      refine Finset.mem_image_of_mem j (Finset.mem_range.2 ?_)
      exact hj.strictMono.lt_iff_lt.1 (hsR.trans_lt hn.2)
    have hker : ∀ t ∈ Ioc (0 : ℝ) 1, ∑ m ∈ Finset.range (n + 1), F t * (fbRho ν x t (j m) : ℂ) =
        F t * (htK ν R x t : ℂ) + F t * ((fbK ν x (K n) t).re : ℂ) := fun t ht => by
      have h1 := fb_contour hν1 hx ht.1 hR0 hZ1 hZ2 hZ3
      rw [hZ, Finset.sum_image fun a _ b _ h => hj.strictMono.injective h] at h1
      rw [← Finset.mul_sum, ← ofReal_sum, h1, ofReal_add, mul_add]; rfl
    have hout : ∫ y in Ioi (0 : ℝ), F y * (htK ν R x y : ℂ) =
        ∫ y in Ioc (0 : ℝ) 1, F y * (htK ν R x y : ℂ) := by
      refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self fun y hy => ?_)
      have : y ∉ Ioo (0 : ℝ) 1 := fun h => hy.2 ⟨h.1, h.2.le⟩
      rw [hFdef, fbExt, indicator_of_notMem this, zero_mul]
    have i5 : IntegrableOn (fun y => F y * (htK ν R x y : ℂ)) (Ioc 0 1) :=
      (integrableOn_hankK hν1 le_rfl hx hF.integrableOn hFw hR0.le).mono_set Ioc_subset_Ioi_self
    rw [hout, ← integral_add i5 hi4, Finset.mul_sum,
      Finset.sum_congr rfl fun m _ => fbCoeff_term hx (hj.pos m) f,
      ← integral_finsetSum _ fun m _ => integrable_fbRho hν (hj.pos m) hF1]
    exact setIntegral_congr_fun measurableSet_Ioc hker
  have t4 := (t3.congr' (hsum.mono fun n hn => hn.symm)).const_mul (((√x : ℝ) : ℂ)⁻¹)
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  convert t4 using 1
  · funext n; rw [inv_mul_cancel_left₀ hsx]
  · congr 1; field_simp; ring

/-- 10.23.20 at a point of continuity. -/
theorem dlmf_10_23_20_continuousAt {ν : ℝ} (hν : -(1 / 2) ≤ ν) {j : ℕ → ℝ} (hj : IsBesselZeroSeq ν j)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t : ℝ => ((√t : ℝ) : ℂ) * f t) (Ioo 0 1)) {x δ : ℝ}
    (hδ : 0 < δ) (hδx : δ < x) (hx1 : x + δ < 1) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ)))
    (hc : ContinuousAt f x) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, fbCoeff ν f (j m) * besselJ ν (j m * x)) atTop
      (𝓝 (f x)) := by
  have h := dlmf_10_23_20 hν hj hf hδ hδx hx1 hbv (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [← add_mul, show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num, one_mul] at h

/-- 10.23.20 with `j_{ν,m}` of §10.21, `ν ≥ 0`. -/
theorem dlmf_10_23_20_besselJZero {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t : ℝ => ((√t : ℝ) : ℂ) * f t) (Ioo 0 1)) {x δ : ℝ} (hδ : 0 < δ)
    (hδx : δ < x) (hx1 : x + δ < 1) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, fbCoeff ν f (besselJZero ν (m + 1)) *
      besselJ ν (besselJZero ν (m + 1) * x)) atTop (𝓝 (1 / 2 * Lm + 1 / 2 * Lp)) :=
  dlmf_10_23_20 (by linarith) (isBesselZeroSeq_besselJZero hν) hf hδ hδx hx1 hbv hp hm

/-! ### DLMF 10.23.21 -/

theorem fbCoeff_rpow {ν j : ℝ} (hν : -(1 / 2) ≤ ν) (hj : 0 < j) (h0 : besselJ ν j = 0) :
    fbCoeff ν (fun t => ((t ^ ν : ℝ) : ℂ)) j = 2 / (j * besselJ ((ν + 1 : ℝ) : ℂ) j) := by
  have hjc : (j : ℂ) ≠ 0 := ofReal_ne_zero.2 hj.ne'
  have hsj : ((√j : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hj).ne'
  have hJ : besselJ ((ν + 1 : ℝ) : ℂ) j ≠ 0 := fun h =>
    jr_succ_ne hj h0 ((jr_eq_zero_iff (ν + 1) hj).2 h)
  have h1 := integral_rpow_mul_sJ hν (ofReal_mem_quad hj) one_pos
  rw [Real.one_rpow, ofReal_one, one_mul, one_mul, sJ, ofReal_cpow_half_sqrt hj.le] at h1
  have h2 : ∫ t in (0 : ℝ)..1, ((t ^ (ν + 1 / 2) : ℝ) : ℂ) * sJ ν (t * j) =
      ((√j : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, t * ((t ^ ν : ℝ) : ℂ) * besselJ ν (j * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have h3 : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by rw [← ofReal_mul, Real.mul_self_sqrt ht.1.le]
    rw [← ofReal_mul, sJ, ofReal_cpow_half_sqrt (mul_pos ht.1 hj).le, Real.sqrt_mul ht.1.le,
      Real.rpow_add ht.1, ← Real.sqrt_eq_rpow, ofReal_mul t j, mul_comm (j : ℂ) t]
    push_cast
    linear_combination (((t ^ ν : ℝ) : ℂ) * ((√j : ℝ) : ℂ) * besselJ ν (t * j)) * h3
  rw [h2, mul_div_assoc] at h1
  rw [fbCoeff, mul_left_cancel₀ hsj h1]
  field_simp

/-- **DLMF 10.23.21**: `x^ν = ∑_{m≥1} 2J_ν(j_{ν,m}x)/(j_{ν,m}J_{ν+1}(j_{ν,m}))`, `ν > 0`, `0 ≤ x < 1`. -/
theorem dlmf_10_23_21 {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, 2 * besselJ ν (besselJZero ν (m + 1) * x) /
      (besselJZero ν (m + 1) * besselJ (ν + 1) (besselJZero ν (m + 1)))) atTop
      (𝓝 ((x ^ ν : ℝ) : ℂ)) := by
  have hj := isBesselZeroSeq_besselJZero hν.le
  rcases hx.eq_or_lt with rfl | hx0
  · have h0 : besselJ ν 0 = 0 := by
      rw [besselJ_eq_mul_besselE, mul_zero, zero_cpow (ofReal_ne_zero.2 hν.ne'), zero_mul]
    simp only [ofReal_zero, mul_zero, h0, zero_div, Finset.sum_const_zero, Real.zero_rpow hν.ne']
    exact tendsto_const_nhds
  · set δ := min x (1 - x) / 2 with hδ
    have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
    have hδ0 : 0 < δ := by positivity
    have h1 : δ < x := by have := min_le_left x (1 - x); linarith
    have h2 : x + δ < 1 := by have := min_le_right x (1 - x); linarith
    have hc : Continuous fun t : ℝ => ((t ^ ν : ℝ) : ℂ) :=
      continuous_ofReal.comp (Real.continuous_rpow_const hν.le)
    have h3 := dlmf_10_23_20_continuousAt (ν := ν) (by linarith) hj (f := fun t => ((t ^ ν : ℝ) : ℂ))
      (((continuous_ofReal.comp Real.continuous_sqrt).mul hc).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) hδ0 h1 h2
      (boundedVariationOn_ofReal_mono (by linarith) fun a ha b _ hab =>
        Real.rpow_le_rpow (by linarith [ha.1]) hab hν.le) hc.continuousAt
    refine h3.congr fun n => Finset.sum_congr rfl fun m _ => ?_
    rw [fbCoeff_rpow (by linarith) (hj.pos m) (hj.zero m)]
    push_cast
    ring

end Azurite.DLMF
