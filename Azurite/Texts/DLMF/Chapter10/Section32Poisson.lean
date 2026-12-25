/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14TableFresnel
public import Azurite.Texts.DLMF.Chapter10.Section17Rep
public import Azurite.Texts.DLMF.Chapter10.Section32

@[expose] public section

/-!
# DLMF 10.9.5, 10.9.12

* **10.9.12** (`|ℜν| < ½`, `x > 0`): the boundary case `z → ∓ix` of 10.32.8. By parts on `[2, ∞)`,
  `∫₁^R e^{−zs}(s² − 1)^a ds → besselLapPhi a z` for `ℜz ≥ 0`, `z ≠ 0`, `−1 < ℜa < 0`, and `besselLapPhi` is continuous
  up to `ℜz = 0` (`tendsto_besselLapPhi`).
* **10.9.5** (`ℜν > −½`, `|ph z| < ½π`): Cauchy's theorem for `(1 − t²)^{ν−½}e^{izt}` on `[0, 1] × [0, ∞)`
  (`ℜν > ½`) with the Laplace representation of `H^{(1)}_ν` (§10.17, `hankelH1_eq_poissonC`), then
  continuation in `ν`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### 10.32.8 up to the boundary -/

/-- The limit of `∫₁^R e^{−zs}(s² − 1)^a ds`, integrated by parts on `[2, ∞)`. -/
noncomputable def besselLapPhi (a z : ℂ) : ℂ :=
  (∫ s in (1 : ℝ)..2, cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) + cexp (-(z * 2)) * (3 : ℂ) ^ a / z +
    1 / z * ∫ s in Ioi (2 : ℝ), cexp (-(z * s)) * (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1))

theorem integrableOn_sq_sub_one_deriv {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun s : ℝ => 2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)) (Ioi 2) := by
  have hd : ∀ s ∈ Ici (2 : ℝ), HasDerivAt (fun s : ℝ => (s ^ 2 - 1) ^ a.re)
      (2 * s * a.re * (s ^ 2 - 1) ^ (a.re - 1)) s := fun s hs => by
    have hs2 : (2 : ℝ) ≤ s := hs
    have h0 : s ^ 2 - 1 ≠ 0 := by nlinarith
    exact ((hasDerivAt_sq_sub_one s).rpow_const (p := a.re) (Or.inl h0)).congr_deriv (by ring)
  have ht : Tendsto (fun s : ℝ => (s ^ 2 - 1) ^ a.re) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ 2 - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp h1
    simpa only [neg_neg, Function.comp_def] using h2
  have hi := integrableOn_Ioi_deriv_of_nonpos' hd (fun s hs => by
    have hs2 : (2 : ℝ) < s := hs
    have h0 : 0 < s ^ 2 - 1 := by nlinarith
    have h1 : 0 < s * (s ^ 2 - 1) ^ (a.re - 1) := by positivity
    nlinarith) ht
  have hi2 := (hi.norm).const_mul (‖a‖ / |a.re|)
  refine hi2.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs2 : (2 : ℝ) < s := hs
  have h0 : 0 < s ^ 2 - 1 := by nlinarith
  have hs0 : 0 < s := by linarith
  have har : 0 < |a.re| := abs_pos.2 ha.ne
  rw [norm_mul, norm_sq_sub_one_cpow _ (by linarith : 1 < s), norm_mul, norm_mul, norm_real, sub_re, one_re,
    norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs0, abs_of_pos (Real.rpow_pos_of_pos h0 _), RCLike.norm_ofNat, abs_two]
  apply le_of_eq; field_simp

theorem hasDerivAt_sq_sub_one_cpow (a : ℂ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ a) (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)) s := by
  have hsl : (s : ℂ) ^ 2 - 1 ∈ slitPlane := by
    rw [show (s : ℂ) ^ 2 - 1 = ((s ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.2 (sq_sub_one_pos hs)
  have b : HasDerivAt (fun w : ℂ => w ^ 2 - 1) (2 * (s : ℂ)) (s : ℂ) := by
    simpa using (hasDerivAt_pow 2 (s : ℂ)).sub_const 1
  have h := b.cpow_const (c := a) hsl
  exact h.comp_ofReal.congr_deriv (by ring)

theorem intervalIntegrable_exp_sq_sub_one {a : ℂ} (ha : -1 < a.re) (z : ℂ) {R : ℝ} (hR : 1 ≤ R) :
    IntervalIntegrable (fun s : ℝ => cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) volume 1 R := by
  have h := (integral_exp_mul_sq_sub_one_real ha one_pos).1
  have h1 : IntervalIntegrable (fun s : ℝ => cexp (-(((1 : ℝ) : ℂ) * s)) * ((s : ℂ) ^ 2 - 1) ^ a) volume 1 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (h.mono_set Ioc_subset_Ioi_self)
  have h2 := h1.continuousOn_mul (g := fun s : ℝ => cexp ((1 - z) * s)) (by fun_prop)
  refine h2.congr fun s _ => ?_
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- By parts on `[2, R]`. -/
theorem integral_exp_sq_sub_one_parts (a : ℂ) {z : ℂ} (hz : z ≠ 0) {R : ℝ} (hR : 2 ≤ R) :
    ∫ s in (2 : ℝ)..R, cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a =
      cexp (-(z * 2)) * (3 : ℂ) ^ a / z - cexp (-(z * R)) * ((R : ℂ) ^ 2 - 1) ^ a / z +
        1 / z * ∫ s in (2 : ℝ)..R, cexp (-(z * s)) * (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)) := by
  have hgt : ∀ s ∈ uIcc (2 : ℝ) R, 1 < s := fun s hs => by
    rw [uIcc_of_le hR] at hs; linarith [hs.1]
  have hd : ∀ s ∈ uIcc (2 : ℝ) R, HasDerivAt
      (fun s : ℝ => -(cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a / z))
      (cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a -
        1 / z * (cexp (-(z * s)) * (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)))) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => cexp (-(z * s))) (cexp (-(z * s)) * -z) s := by
      have : HasDerivAt (fun w : ℂ => cexp (-(z * w))) (cexp (-(z * s)) * -z) (s : ℂ) := by
        have := (((hasDerivAt_id (s : ℂ)).const_mul z).neg).cexp
        simpa using this
      exact this.comp_ofReal
    refine (((h1.mul (hasDerivAt_sq_sub_one_cpow a (hgt s hs))).div_const z).neg).congr_deriv ?_
    field_simp; ring
  have c1 : ContinuousOn (fun s : ℝ => cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) (uIcc 2 R) := fun s hs =>
    ((by fun_prop : ContinuousAt (fun s : ℝ => cexp (-(z * s))) s).mul
      (continuousAt_sq_sub_one_cpow a (hgt s hs))).continuousWithinAt
  have c2 : ContinuousOn (fun s : ℝ => cexp (-(z * s)) * (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)))
      (uIcc 2 R) := fun s hs =>
    ((by fun_prop : ContinuousAt (fun s : ℝ => cexp (-(z * s))) s).mul
      ((by fun_prop : ContinuousAt (fun s : ℝ => 2 * a * (s : ℂ)) s).mul
        (continuousAt_sq_sub_one_cpow (a - 1) (hgt s hs)))).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (c1.intervalIntegrable.sub (c2.intervalIntegrable.const_mul _))
  rw [intervalIntegral.integral_sub c1.intervalIntegrable (c2.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul] at h
  have h3 : (((2 : ℝ) : ℂ) ^ 2 - 1) = 3 := by push_cast; norm_num
  rw [h3] at h
  push_cast at h
  linear_combination h

theorem norm_cexp_neg_mul_le_one_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖cexp (-(z * s))‖ ≤ 1 := by
  rw [norm_exp, neg_re, re_mul_ofReal]
  exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hz hs])

/-- `∫₁^R e^{−zs}(s² − 1)^a ds → besselLapPhi a z`, `ℜz ≥ 0`, `z ≠ 0`, `−1 < ℜa < 0`. -/
theorem tendsto_integral_besselLapPhi {a : ℂ} (ha : -1 < a.re) (ha0 : a.re < 0) {z : ℂ} (hz : 0 ≤ z.re)
    (hz0 : z ≠ 0) : Tendsto (fun R : ℝ => ∫ s in (1 : ℝ)..R, cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) atTop
      (𝓝 (besselLapPhi a z)) := by
  have hi : IntegrableOn (fun s : ℝ => cexp (-(z * s)) * (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)))
      (Ioi 2) := by
    refine (integrableOn_sq_sub_one_deriv ha0).norm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs2 : (2 : ℝ) < s := hs
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_neg_mul_le_one_of_re_nonneg hz (by linarith))
  have h2 := (intervalIntegral_tendsto_integral_Ioi 2 hi tendsto_id).const_mul (1 / z)
  have h3 : Tendsto (fun R : ℝ => cexp (-(z * R)) * ((R : ℂ) ^ 2 - 1) ^ a / z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ 2 - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp h1
    simp only [neg_neg, Function.comp_def] at h2
    have h4 : Tendsto (fun R : ℝ => cexp (-(z * R)) * ((R : ℂ) ^ 2 - 1) ^ a) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_gt_atTop 1] with R hR
      rw [norm_mul, norm_sq_sub_one_cpow a hR]
      exact mul_le_of_le_one_left (by have := sq_sub_one_pos hR; positivity)
        (norm_cexp_neg_mul_le_one_of_re_nonneg hz (by linarith))
    simpa using h4.div_const z
  have h := ((tendsto_const_nhds (x := (∫ s in (1 : ℝ)..2, cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) +
    cexp (-(z * 2)) * (3 : ℂ) ^ a / z)).sub h3).add h2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  have hii := intervalIntegrable_exp_sq_sub_one ha z (R := R) (by linarith)
  have i1 : IntervalIntegrable (fun s : ℝ => cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) volume 1 2 :=
    intervalIntegrable_exp_sq_sub_one ha z (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i1.symm.trans hii),
    integral_exp_sq_sub_one_parts a hz0 hR]
  simp only [id]; ring

/-- For `ℜz > 0`, `besselLapPhi` is the integral 10.32.8. -/
theorem besselLapPhi_eq {a : ℂ} (ha : -1 < a.re) (ha0 : a.re < 0) {z : ℂ} (hz : 0 < z.re) :
    besselLapPhi a z = Gamma (a + 1) / ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ (-(a + 1 / 2)) * besselK (a + 1 / 2) z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  rw [← integral_exp_mul_sq_sub_one ha hz]
  have ha' : -1 < ((a.re : ℝ) : ℂ).re := by simpa using ha
  have hi : IntegrableOn (fun s : ℝ => cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) (Ioi 1) := by
    refine (integral_exp_mul_sq_sub_one_real ha' hz).1.norm.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_mul, norm_sq_sub_one_cpow a hs, norm_sq_sub_one_cpow _ hs, ofReal_re, norm_exp,
      norm_exp, neg_re, neg_re, re_mul_ofReal, re_mul_ofReal, ofReal_re]
  exact tendsto_nhds_unique (tendsto_integral_besselLapPhi ha ha0 hz.le hz0)
    (intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id)

/-- `besselLapPhi` is continuous along `z + ε`, `ε → 0⁺`, for `ℜz = 0`, `z ≠ 0`. -/
theorem tendsto_besselLapPhi {a : ℂ} (ha : -1 < a.re) (ha0 : a.re < 0) {z : ℂ} (hz : z.re = 0) (hz0 : z ≠ 0) :
    Tendsto (fun ε : ℝ => besselLapPhi a (z + ε)) (𝓝[>] 0) (𝓝 (besselLapPhi a z)) := by
  have hzε : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ))) :=
      (by fun_prop : Continuous fun ε : ℝ => z + (ε : ℂ)).tendsto 0
    rw [ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hexp : ∀ s : ℝ, Tendsto (fun ε : ℝ => cexp (-((z + ε) * s))) (𝓝[>] 0) (𝓝 (cexp (-(z * s)))) :=
    fun s => ((by fun_prop : Continuous fun w : ℂ => cexp (-(w * s))).tendsto z).comp hzε
  have hn : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℝ, 0 ≤ s → ‖cexp (-((z + ε) * s))‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε s hs
    have hε' : (0 : ℝ) < ε := hε
    exact norm_cexp_neg_mul_le_one_of_re_nonneg (by rw [add_re, hz, ofReal_re]; linarith) hs
  have hint1 : IntervalIntegrable (fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ a) volume 1 2 := by
    simpa using intervalIntegrable_exp_sq_sub_one ha 0 (R := 2) (by norm_num)
  have t1 : Tendsto (fun ε : ℝ => ∫ s in (1 : ℝ)..2, cexp (-((z + ε) * s)) * ((s : ℂ) ^ 2 - 1) ^ a)
      (𝓝[>] 0) (𝓝 (∫ s in (1 : ℝ)..2, cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖((s : ℂ) ^ 2 - 1) ^ a‖) (Eventually.of_forall fun ε =>
        Measurable.aestronglyMeasurable (by fun_prop)) ?_ hint1.norm
      (Eventually.of_forall fun s _ => (hexp s).mul_const _)
    filter_upwards [hn] with ε hε
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le (by norm_num)] at hs
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε s (by linarith [hs.1]))
  have t3 : Tendsto (fun ε : ℝ => ∫ s in Ioi (2 : ℝ), cexp (-((z + ε) * s)) *
      (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1))) (𝓝[>] 0) (𝓝 (∫ s in Ioi (2 : ℝ), cexp (-(z * s)) *
      (2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖2 * a * s * ((s : ℂ) ^ 2 - 1) ^ (a - 1)‖) (Eventually.of_forall fun ε =>
        Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrableOn_sq_sub_one_deriv ha0).norm
      (Eventually.of_forall fun s => (hexp s).mul_const _)
    filter_upwards [hn] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs2 : (2 : ℝ) < s := hs
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hε s (by linarith))
  have t2 := ((hexp 2).mul_const ((3 : ℂ) ^ a)).div hzε hz0
  push_cast at t2
  exact (t1.add t2).add ((tendsto_const_nhds.div hzε hz0).mul t3)

/-- 10.32.8 on the boundary `ℜz = 0`, `z ≠ 0` (`−1 < ℜa < 0`; limit of `∫₁^R`). -/
theorem tendsto_integral_exp_sq_sub_one_boundary {a : ℂ} (ha : -1 < a.re) (ha0 : a.re < 0) {z : ℂ}
    (hz : z.re = 0) (hz0 : z ≠ 0) :
    Tendsto (fun R : ℝ => ∫ s in (1 : ℝ)..R, cexp (-(z * s)) * ((s : ℂ) ^ 2 - 1) ^ a) atTop
      (𝓝 (Gamma (a + 1) / ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ (-(a + 1 / 2)) * besselK (a + 1 / 2) z)) := by
  have him : z.im ≠ 0 := fun h => hz0 (Complex.ext (by simpa using hz) (by simpa using h))
  have hsl : z ∈ slitPlane := by rw [mem_slitPlane_iff]; right; exact him
  have hsl2 : 1 / 2 * z ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul]
    exact mul_ne_zero (by norm_num) him
  have hc : ContinuousAt (fun z => Gamma (a + 1) / ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ (-(a + 1 / 2)) *
      besselK (a + 1 / 2) z) z :=
    (continuousAt_const.mul ((by fun_prop : ContinuousAt (fun z : ℂ => 1 / 2 * z) z).cpow
      continuousAt_const hsl2)).mul (besselK_analytic _ z hsl).continuousAt
  have hzε : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ))) :=
      (by fun_prop : Continuous fun ε : ℝ => z + (ε : ℂ)).tendsto 0
    rw [ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_besselLapPhi ha ha0 hz hz0
  have h2 : Tendsto (fun ε : ℝ => besselLapPhi a (z + ε)) (𝓝[>] 0) (𝓝 (Gamma (a + 1) / ((√π : ℝ) : ℂ) *
      (1 / 2 * z) ^ (-(a + 1 / 2)) * besselK (a + 1 / 2) z)) := by
    refine (hc.tendsto.comp hzε).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    exact (besselLapPhi_eq ha ha0 (by rw [add_re, hz, ofReal_re]; linarith)).symm
  rw [← tendsto_nhds_unique h1 h2]
  exact tendsto_integral_besselLapPhi ha ha0 hz.ge hz0

/-! ### 10.9.12 -/

theorem tendsto_integral_hankel_ray {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| < 1 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, cexp (I * x * t) * ((t : ℂ) ^ 2 - 1) ^ (-(ν + 1 / 2))) atTop
      (𝓝 (Gamma (1 / 2 - ν) * ((√π : ℝ) : ℂ) / 2 * (1 / 2 * x) ^ ν * (I * hankelH1 ν x))) ∧
    Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, cexp (-(I * x * t)) * ((t : ℂ) ^ 2 - 1) ^ (-(ν + 1 / 2))) atTop
      (𝓝 (Gamma (1 / 2 - ν) * ((√π : ℝ) : ℂ) / 2 * (1 / 2 * x) ^ ν * (-(I * hankelH2 ν x)))) := by
  have hπ := Real.pi_pos
  have hν' := abs_lt.1 hν
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  have hsq : (π : ℂ) = ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hπ.le]
  have hre : (-(ν + 1 / 2)).re = -(ν.re + 1 / 2) := by simp
  have ha : -1 < (-(ν + 1 / 2)).re := by rw [hre]; linarith
  have ha0 : (-(ν + 1 / 2)).re < 0 := by rw [hre]; linarith
  have harg : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
  have hc := half_I_mul_cpow_of_arg ν hxc
  have hE : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hII : I * (-I * (x : ℂ)) = x := by linear_combination (-(x : ℂ)) * I_sq
  have hII' : -I * (I * (x : ℂ)) = x := by linear_combination (-(x : ℂ)) * I_sq
  have a1 : arg (-I * (x : ℂ)) ≤ π / 2 := by
    rw [mul_comm, arg_real_mul _ hx, arg_neg_I]; linarith
  have a2 : -(π / 2) < arg (I * (x : ℂ)) := by
    rw [mul_comm, arg_real_mul _ hx, arg_I]; linarith
  have e1 : -(ν + 1 / 2) + 1 = 1 / 2 - ν := by ring
  have e2 : -(ν + 1 / 2) + 1 / 2 = -ν := by ring
  constructor
  · have h := tendsto_integral_exp_sq_sub_one_boundary ha ha0 (z := -I * x) (by simp)
      (neg_I_mul_ne hxc)
    rw [e1, e2, neg_neg, dlmf_10_27_3 ν (neg_I_mul_ne hxc), (dlmf_10_27_8 ν (neg_I_mul_ne hxc)).1 a1, hII,
      hc.2 (by rw [harg]; linarith)] at h
    refine (h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_).trans
      (le_of_eq (congrArg 𝓝 ?_))
    · congr 2; ring
    · calc _ = Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (1 / 2 * x) ^ ν * (π * I / 2 * hankelH1 ν x) *
            (cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2))) := by ring
        _ = _ := by rw [hE, hsq]; field_simp
  · have h := tendsto_integral_exp_sq_sub_one_boundary ha ha0 (z := I * x) (by simp)
      (mul_ne_zero I_ne_zero hxc)
    rw [e1, e2, neg_neg, dlmf_10_27_3 ν (mul_ne_zero I_ne_zero hxc),
      (dlmf_10_27_8 ν (mul_ne_zero I_ne_zero hxc)).2 a2, hII', hc.1 (by rw [harg]; linarith)] at h
    refine h.trans (le_of_eq (congrArg 𝓝 ?_))
    calc _ = Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (1 / 2 * x) ^ ν * (-(π * I / 2 * hankelH2 ν x)) *
          (cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2))) := by ring
      _ = _ := by rw [hE, hsq]; field_simp

/-- **DLMF 10.9.12**: for `|ℜν| < ½`, `x > 0`,
`J_ν(x) = 2(½x)^{−ν}/(π^{1/2}Γ(½−ν)) ∫₁^∞ sin(xt) dt/(t² − 1)^{ν+½}` and
`Y_ν(x) = −2(½x)^{−ν}/(π^{1/2}Γ(½−ν)) ∫₁^∞ cos(xt) dt/(t² − 1)^{ν+½}` (limits of `∫₁^R`). -/
theorem dlmf_10_9_12 {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| < 1 / 2) :
    Tendsto (fun R : ℝ => 2 * (1 / 2 * x) ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (1 / 2 - ν)) *
      ∫ t in (1 : ℝ)..R, Complex.sin (x * t) / ((t : ℂ) ^ 2 - 1) ^ (ν + 1 / 2)) atTop (𝓝 (besselJ ν x)) ∧
    Tendsto (fun R : ℝ => -(2 * (1 / 2 * x) ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (1 / 2 - ν))) *
      ∫ t in (1 : ℝ)..R, Complex.cos (x * t) / ((t : ℂ) ^ 2 - 1) ^ (ν + 1 / 2)) atTop (𝓝 (besselY ν x)) := by
  have hν' := abs_lt.1 hν
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hΓ : Gamma (1 / 2 - ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith)
  have ha : -1 < (-(ν + 1 / 2)).re := by simp; linarith
  obtain ⟨h1, h2⟩ := tendsto_integral_hankel_ray hx hν
  have hpq := cpow_mul_cpow_neg hxc ν
  have hi1 : ∀ R : ℝ, 1 ≤ R → IntervalIntegrable (fun t : ℝ => cexp (I * x * t) *
      ((t : ℂ) ^ 2 - 1) ^ (-(ν + 1 / 2))) volume 1 R := fun R hR => by
    refine (intervalIntegrable_exp_sq_sub_one ha (-(I * x)) hR).congr fun t _ => ?_
    congr 2; ring
  have hi2 : ∀ R : ℝ, 1 ≤ R → IntervalIntegrable (fun t : ℝ => cexp (-(I * x * t)) *
      ((t : ℂ) ^ 2 - 1) ^ (-(ν + 1 / 2))) volume 1 R := fun R hR =>
    intervalIntegrable_exp_sq_sub_one ha (I * x) hR
  constructor
  · have h := (h1.sub h2).const_mul (2 * (1 / 2 * x) ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (1 / 2 - ν)) *
      (-I / 2))
    refine (h.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · filter_upwards [eventually_ge_atTop 1] with R hR
      rw [mul_assoc]; congr 1
      rw [← intervalIntegral.integral_sub (hi1 R hR) (hi2 R hR), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Complex.sin, cpow_neg, div_eq_mul_inv]
      rw [show -((x : ℂ) * t) * I = -(I * x * t) by ring, show (x : ℂ) * t * I = I * x * t by ring]
      ring
    · rw [hankelH1, hankelH2]
      generalize (1 / 2 * (x : ℂ)) ^ (-ν) = q at hpq ⊢
      generalize (1 / 2 * (x : ℂ)) ^ ν = p at hpq ⊢
      generalize Gamma (1 / 2 - ν) = G at hΓ ⊢
      calc _ = -(I ^ 2) * (p * q) * besselJ ν x := by field_simp; ring
        _ = _ := by rw [hpq, I_sq]; ring
  · have h := (h1.add h2).const_mul (-(2 * (1 / 2 * x) ^ (-ν) / (((√π : ℝ) : ℂ) * Gamma (1 / 2 - ν))) *
      (1 / 2))
    refine (h.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · filter_upwards [eventually_ge_atTop 1] with R hR
      rw [mul_assoc]; congr 1
      rw [← intervalIntegral.integral_add (hi1 R hR) (hi2 R hR), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Complex.cos, cpow_neg, div_eq_mul_inv]
      rw [show -((x : ℂ) * t) * I = -(I * x * t) by ring, show (x : ℂ) * t * I = I * x * t by ring]
      ring
    · rw [hankelH1, hankelH2]
      generalize (1 / 2 * (x : ℂ)) ^ (-ν) = q at hpq ⊢
      generalize (1 / 2 * (x : ℂ)) ^ ν = p at hpq ⊢
      generalize Gamma (1 / 2 - ν) = G at hΓ ⊢
      calc _ = -(I ^ 2) * (p * q) * besselY ν x := by field_simp; ring
        _ = _ := by rw [hpq, I_sq]; ring

/-! ### 10.9.5 -/

/-- The Laplace representation on the line `t = 1 + iy`:
`H^{(1)}_ν(z) = −2i(½z)^ν/(π^{1/2}Γ(ν+½)) ∫₀^∞ (1 − t²)^{ν−½}e^{izt}|_{t = 1+iy} dy`, `ℜν > −½`. -/
theorem hankelH1_eq_poissonC {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    hankelH1 ν z = -2 * I * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I) := by
  have hπ := Real.pi_pos
  rw [(hankel_eq_lap hν hz).1, integral_poissonC_right_eq, half_mul_cpow, two_cpow_sub_half]
  unfold hankCp hankW
  have hX : (2 : ℂ) ^ ν ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hs2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hs2' : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  have hsq : ((√(2 / π) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) / ((√π : ℝ) : ℂ) := by
    rw [Real.sqrt_div' _ hπ.le]; push_cast; ring
  have eR : cexp (-(I * (ν * π / 2 + π / 4))) = cexp (-(π / 2) * I * (ν - 1 / 2)) * (-I) := by
    rw [show -I = cexp (-(π / 2 * I)) by rw [Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I],
      ← Complex.exp_add]; ring_nf
  have h2 : (2 : ℂ) * (((√2 : ℝ) : ℂ))⁻¹ = ((√2 : ℝ) : ℂ) := by
    rw [← hs2]; field_simp
  rw [hsq, eR, ofReal_one, mul_one]
  generalize (((√2 : ℝ) : ℂ))⁻¹ = t at h2 ⊢
  rw [← h2]
  field_simp

theorem poissonC_mul_I (ν z : ℂ) (y : ℝ) :
    poissonC ν z (y * I) = ((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * y)) := by
  unfold poissonC
  have h : ((1 : ℂ) - y * I) ^ (ν - 1 / 2) * (1 + y * I) ^ (ν - 1 / 2) =
      ((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    have hre : ∀ w : ℂ, w.re = 1 → |arg w| < π / 2 := fun w hw =>
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hw]; norm_num))
    have h1 := abs_lt.1 (hre (1 - y * I) (by simp))
    have h2 := abs_lt.1 (hre (1 + y * I) (by simp))
    rw [← mul_cpow ⟨by linarith, by linarith⟩]
    congr 1; push_cast; linear_combination (-(y : ℂ) ^ 2) * I_sq
  rw [h]; congr 2; linear_combination (z * y) * I_sq

theorem one_add_sq_rpow_le_pow {y : ℝ} (hy : 0 ≤ y) {r M : ℝ} (hM : 0 ≤ M) (hr : r ≤ M) :
    (1 + y ^ 2) ^ r ≤ (1 + y) ^ (2 * M) := by
  have h1 : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
  calc (1 + y ^ 2) ^ r ≤ (1 + y ^ 2) ^ M := Real.rpow_le_rpow_of_exponent_le h1 hr
    _ ≤ ((1 + y) ^ 2) ^ M := Real.rpow_le_rpow (by positivity) (by nlinarith) hM
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; rfl

theorem norm_one_add_sq_exp_le {ν z : ℂ} {M : ℝ} (hM : 0 ≤ M) (hν : ν.re - 1 / 2 ≤ M) {y : ℝ} (hy : 0 < y) :
    ‖((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * y))‖ ≤
      y ^ (0 : ℝ) * (1 + y) ^ (2 * M) * Real.exp (-(z.re * y)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity), norm_exp, neg_re, re_mul_ofReal, Real.rpow_zero,
    one_mul]
  refine mul_le_mul_of_nonneg_right (one_add_sq_rpow_le_pow hy.le hM ?_) (Real.exp_pos _).le
  simpa using hν

theorem integrableOn_one_add_sq_exp (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * y))) (Ioi 0) := by
  refine (integrableOn_rpow_one_add_exp (p := 0) (M := 2 * |ν.re - 1 / 2|) (by norm_num) (by positivity)
    hz).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact norm_one_add_sq_exp_le (abs_nonneg _) (le_abs_self _) hy

theorem tendsto_poissonC_top_right {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..1, poissonC ν z (x + T * I)) atTop (𝓝 0) := by
  set a := ν - 1 / 2
  have ha : 0 < a.re := by
    simp only [a, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  set E := Real.exp (π * |a.im|)
  set K := E * E * Real.exp |z.im| * 2 ^ (2 * a.re)
  have ht := (tendsto_rpow_one_add_exp 0 (by positivity : (0 : ℝ) ≤ 2 * a.re) hz).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT1 : (0 : ℝ) < 1 + T := by linarith
  have hb : ∀ x ∈ uIoc (0 : ℝ) 1, ‖poissonC ν z (x + T * I)‖ ≤
      K * ((1 + T) ^ (2 * a.re) * Real.exp (-(z.re * T))) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hTI : ‖(T : ℂ) * I‖ = T := by simp [abs_of_pos (by linarith : (0 : ℝ) < T)]
    have hn : ∀ w : ℂ, ‖w‖ ≤ 2 * (1 + T) → ‖w ^ a‖ ≤ (2 * (1 + T)) ^ a.re * E := fun w hw =>
      (norm_cpow_le_exp w a).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hw ha.le) (Real.exp_pos _).le)
    have h1 : ‖(1 : ℂ) - (x + T * I)‖ ≤ 2 * (1 + T) := by
      rw [show (1 : ℂ) - (x + T * I) = ((1 - x : ℝ) : ℂ) - T * I by push_cast; ring]
      refine (norm_sub_le _ _).trans ?_
      rw [hTI, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
    have h2 : ‖(1 : ℂ) + (x + T * I)‖ ≤ 2 * (1 + T) := by
      rw [show (1 : ℂ) + (x + T * I) = ((1 + x : ℝ) : ℂ) + T * I by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [hTI, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h3 : ‖cexp (I * z * (x + T * I))‖ ≤ Real.exp |z.im| * Real.exp (-(z.re * T)) := by
      rw [norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : (I * z * (x + T * I)).re = -(z.im * x) + -(z.re * T) := by
        simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, mul_im, add_re, ofReal_re,
          ofReal_im, mul_zero, sub_zero, add_im, zero_add, mul_one, add_zero]; ring
      rw [this]
      have h4 : -(z.im * x) ≤ |z.im| := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_of_pos hx.1]; exact mul_le_of_le_one_right (abs_nonneg _) hx.2
      linarith
    have hpow : (2 * (1 + T)) ^ a.re * (2 * (1 + T)) ^ a.re = 2 ^ (2 * a.re) * (1 + T) ^ (2 * a.re) := by
      rw [← Real.rpow_add (by positivity), ← two_mul, Real.mul_rpow (by norm_num) hT1.le]
    unfold poissonC
    rw [norm_mul, norm_mul]
    calc _ ≤ ((2 * (1 + T)) ^ a.re * E) * ((2 * (1 + T)) ^ a.re * E) *
          (Real.exp |z.im| * Real.exp (-(z.re * T))) :=
          mul_le_mul (mul_le_mul (hn _ h1) (hn _ h2) (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = E * E * Real.exp |z.im| * ((2 * (1 + T)) ^ a.re * (2 * (1 + T)) ^ a.re) *
          Real.exp (-(z.re * T)) := by ring
      _ = _ := by rw [hpow]; ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.rpow_zero, one_mul]
  simpa using this

/-- `∫₀¹ = i∫₀^∞ (iy) dy − i∫₀^∞ (1 + iy) dy` for `(1 − t²)^{ν−½}e^{izt}`, `ℜν > ½`, `ℜz > 0`. -/
theorem integral_poissonC_quarter {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in (0 : ℝ)..1, poissonC ν z t =
      I * (∫ y in Ioi (0 : ℝ), ((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * y))) -
        I * ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I) := by
  have hν' : -1 / 2 < ν.re := by linarith
  have hrect : ∀ T : ℝ, 0 < T → (∫ x in (0 : ℝ)..1, poissonC ν z x) -
      (∫ x in (0 : ℝ)..1, poissonC ν z (x + T * I)) +
      I * (∫ y in (0 : ℝ)..T, poissonC ν z (1 + y * I)) -
      I * (∫ y in (0 : ℝ)..T, poissonC ν z (y * I)) = 0 := by
    intro T hT
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (poissonC ν z) (0 : ℂ) (1 + T * I) (fun t ht => by
        rw [mem_reProdIm] at ht
        simp only [zero_re, one_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero] at ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact (continuousAt_poissonC hν z ht.1.2 (by linarith [ht.1.1])).continuousWithinAt)
      (fun t ht => by
        rw [mem_reProdIm] at ht
        simp only [zero_im, one_im, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
          I_re, mul_zero, add_zero, zero_add] at ht
        rw [min_eq_left hT.le, max_eq_right hT.le] at ht
        exact (differentiableAt_poissonC ν z ht.2.1.ne').differentiableWithinAt)
    simp only [zero_re, one_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_im, one_im, add_im, zero_add, ofReal_zero, zero_mul,
      smul_eq_mul, ofReal_one, mul_im] at h
    exact h
  have hR : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..T, poissonC ν z (1 + y * I)) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_poissonC_right hν' hz) tendsto_id
  have hL : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..T, poissonC ν z (y * I)) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), ((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * y)))) := by
    simp only [poissonC_mul_I]
    exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_one_add_sq_exp ν hz) tendsto_id
  have hlim := ((((tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, poissonC ν z x)).sub
    (tendsto_poissonC_top_right hν hz)).add (hR.const_mul I)).sub (hL.const_mul I))
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun T hT => (hrect T hT).symm))
  linear_combination h0

theorem intervalIntegrable_poisson_sin {c : ℂ} (hc : -1 < c.re) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ c * Complex.sin (z * t)) volume 0 1 := by
  have h : IntervalIntegrable (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ c) volume 0 1 := by
    simpa using intervalIntegrable_poisson hc 0
  exact h.mul_continuousOn (by fun_prop)

/-- 10.9.5 for `ℜν > ½`. -/
theorem dlmf_10_9_5_aux {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    besselY ν z = 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ((∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t)) -
        ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * t))) := by
  have hν' : -1 / 2 < ν.re := by linarith
  have hc : -1 < (ν - 1 / 2).re := by simp; linarith
  have hJ := dlmf_10_9_4_t hν' z
  have hH := hankelH1_eq_poissonC hν' hz
  have hQ := integral_poissonC_quarter hν hz
  have hP : ∫ t in (0 : ℝ)..1, poissonC ν z t =
      (∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t)) +
        I * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (intervalIntegrable_poisson hc z) ((intervalIntegrable_poisson_sin hc z).const_mul I)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have h2 : (0 : ℝ) ≤ 1 + t := by linarith [ht.1]
    have e1 : ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) =
        ((1 - t : ℝ) : ℂ) ^ (ν - 1 / 2) * ((1 + t : ℝ) : ℂ) ^ (ν - 1 / 2) := by
      rw [← mul_cpow_ofReal_nonneg h1 h2]; congr 2; push_cast; ring
    simp only [poissonC]
    rw [e1, show I * z * t = z * t * I by ring, exp_mul_I]
    push_cast; ring
  rw [hP] at hQ
  rw [hankelH1, hJ] at hH
  generalize ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t) = C at hQ hH
  generalize ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t) = S at hQ ⊢
  generalize ∫ y in Ioi (0 : ℝ), ((1 + y ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * y)) = L at hQ ⊢
  generalize ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I) = P at hQ hH
  have h1 : I * besselY ν z = I * (2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * (S - L)) := by
    linear_combination hH - 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * hQ
  exact mul_left_cancel₀ I_ne_zero h1

theorem differentiableOn_poisson_sin (z : ℂ) :
    DifferentiableOn ℂ (fun ν : ℂ => ∫ t in Ioo (0 : ℝ) 1,
      ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t)) {ν | -1 / 2 < ν.re} := by
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < 1 - t ^ 2 := fun t ht => by nlinarith [ht.1, ht.2]
  refine differentiableOn_param_integral measurableSet_Ioo (isOpen_lt continuous_const continuous_re)
    (fun ν => Measurable.aestronglyMeasurable (by fun_prop)) (fun t ht => ?_) fun ν₀ hν₀ => ?_
  · exact ((differentiable_id.sub_const _).const_cpow
      (Or.inl (ofReal_ne_zero.2 (hpos t ht).ne'))).mul_const _
  · have hν₀' : -1 / 2 < ν₀.re := hν₀
    set m := (ν₀.re - 1 / 2) / 2 with hm
    have hc : -1 < ((((ν₀.re - 1 / 2 - (ν₀.re + 1 / 2) / 2 : ℝ)) : ℂ)).re := by
      rw [ofReal_re]; linarith
    have hg := (intervalIntegrable_poisson_sin hc z).norm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hg
    refine ⟨(ν₀.re + 1 / 2) / 2, by linarith, _, hg, fun ν hν t ht => ?_⟩
    have h1 := (abs_le.1 ((abs_re_le_norm _).trans hν)).1
    rw [sub_re] at h1
    have hp := hpos t ht
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, norm_cpow_eq_rpow_re_of_pos hp, ofReal_re]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hp (by nlinarith [ht.1]) ?_)
      (norm_nonneg _)
    simp; linarith

theorem differentiable_one_add_sq_exp {z : ℂ} (hz : 0 < z.re) :
    Differentiable ℂ fun ν : ℂ => ∫ t in Ioi (0 : ℝ),
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * t)) := by
  rw [← differentiableOn_univ]
  refine differentiableOn_param_integral measurableSet_Ioi isOpen_univ
    (fun ν => Measurable.aestronglyMeasurable (by fun_prop)) (fun t _ => ?_) fun ν₀ _ => ?_
  · exact ((differentiable_id.sub_const _).const_cpow
      (Or.inl (ofReal_ne_zero.2 (by positivity)))).mul_const _
  · refine ⟨1, one_pos, _, integrableOn_rpow_one_add_exp (p := 0) (M := 2 * (|ν₀.re| + 1)) (by norm_num)
      (by positivity) hz, fun ν hν t ht => ?_⟩
    have h1 := (abs_le.1 ((abs_re_le_norm _).trans hν)).2
    rw [sub_re] at h1
    exact norm_one_add_sq_exp_le (by positivity) (by linarith [le_abs_self ν₀.re]) ht

/-- **DLMF 10.9.5**: for `ℜν > −½`, `|ph z| < ½π`,
`Y_ν(z) = 2(½z)^ν/(π^{1/2}Γ(ν+½)) (∫₀¹ (1−t²)^{ν−½} sin(zt) dt − ∫₀^∞ e^{−zt}(1+t²)^{ν−½} dt)`. -/
theorem dlmf_10_9_5 {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    besselY ν z = 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ((∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t)) -
        ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * t))) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  set U : Set ℂ := {ν | -1 / 2 < ν.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hS : DifferentiableOn ℂ (fun ν : ℂ => ∫ t in (0 : ℝ)..1,
      ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t)) U := by
    refine (differentiableOn_poisson_sin z).congr fun ν _ => ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hG : Differentiable ℂ fun ν : ℂ => (Gamma (ν + 1 / 2))⁻¹ := fun ν => by
    have := (Complex.differentiable_one_div_Gamma (ν + 1 / 2)).comp ν
      ((differentiableAt_id (𝕜 := ℂ)).add_const (1 / 2 : ℂ))
    exact this
  have hR : DifferentiableOn ℂ (fun ν : ℂ => 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ((∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.sin (z * t)) -
        ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * t)))) U := by
    have h1 : Differentiable ℂ fun ν : ℂ => 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) := by
      have := ((differentiable_id.const_cpow (Or.inl (half_mul_ne_zero hz0))).const_mul
        (2 / ((√π : ℝ) : ℂ))).mul hG
      have e : (fun ν : ℂ => 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))) =
          fun ν => 2 / ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ id ν * (Gamma (ν + 1 / 2))⁻¹ :=
        funext fun ν => by simp only [id, div_eq_mul_inv, mul_inv]; ring
      rw [e]; exact this
    exact h1.differentiableOn.mul (hS.sub (differentiable_one_add_sq_exp hz).differentiableOn)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((dlmf_10_2_3_entire_nu hz0).differentiableOn.analyticOnNhd hUo) (hR.analyticOnNhd hUo)
    (convex_halfSpace_re_gt (-1 / 2)).isPreconnected (z₀ := 1) (by simp [hU]; norm_num) ?_ hν
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with μ hμ
  exact dlmf_10_9_5_aux hμ hz

end Azurite.DLMF
