/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Lorentz
public import Azurite.Texts.DLMF.Chapter10.Section22SonineInf
public import Azurite.Texts.DLMF.Chapter10.Section22MellinY
public import Azurite.Texts.DLMF.Chapter1.Section14TableCosLog

@[expose] public section

/-!
# DLMF 10.22.47: `∫₀^∞ t^νY_ν(at)/(t² + b²)dt`

By scaling `a = 1`. For `0 < ℜν < ½`, 10.32.8 on the imaginary axis gives the Mehler–Sonine integral
**10.9.12** `x^νY_ν(x) = −2^{ν+1}/(√πΓ(½ − ν))·∫₁^∞ cos(xs)(s² − 1)^{−ν−1/2}ds`, and Fubini with
`∫₀^∞ cos(st)/(t² + c²)dt = πe^{−cs}/(2c)` gives the result. Two integrations by parts on `(1, ∞)`
express the integral through absolutely convergent ones (`lorentzYValue`) for `−½ < ℜν < 5/2`; that
expression is holomorphic in `ν`, so the formula holds on the whole strip.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### DLMF 10.9.12 for `0 < ℜν < ½` -/

/-- `(s² − 1)^{−ν−1/2}` is integrable on `(1, ∞)` for `0 < ℜν < ½`. -/
theorem integrableOn_mehlerSonine_weight {ν : ℂ} (h0 : 0 < ν.re) (h1 : ν.re < 1 / 2) :
    IntegrableOn (fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) (Ioi 1) := by
  have hre : (-ν - 1 / 2).re = -ν.re - 1 / 2 := by
    rw [sub_re, neg_re]; norm_num
  have hc : ContinuousOn (fun s : ℝ => ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) (Ioi 1) := fun s hs =>
    (continuousAt_sq_sub_one_cpow _ hs).continuousWithinAt
  rw [← Ioc_union_Ioi_eq_Ioi one_le_two]
  refine IntegrableOn.union ?_ ?_
  · have h2 := ((integral_exp_mul_sq_sub_one_real (α := -ν - 1 / 2) (by rw [hre]; linarith)
      one_pos).1.mono_set (Ioc_subset_Ioi_self : Ioc (1 : ℝ) 2 ⊆ Ioi 1)).norm.const_mul (Real.exp 2)
    refine Integrable.mono' h2 ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have e : ‖cexp (-(((1 : ℝ) : ℂ) * s))‖ = Real.exp (-s) := by
      rw [norm_exp]; simp
    rw [norm_mul, e, ← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by linarith [hs.2]))
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := 2 * (-ν.re - 1 / 2)) (by linarith)
      two_pos).const_mul (1 + 2 ^ (-(-ν.re - 1 / 2)))) ((hc.mono
        (Ioi_subset_Ioi one_le_two)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (2 : ℝ) < s := hs
    rw [norm_sq_sub_one_cpow _ (by linarith), hre]
    exact sq_sub_one_rpow_le _ hs'.le

/-- `∫₁^∞ e^{ixs}(s² − 1)^{−ν−1/2}ds` through `H^{(1)}_ν(x)`. -/
theorem integral_exp_I_mehlerSonine {ν : ℂ} (h0 : 0 < ν.re) (h1 : ν.re < 1 / 2) {x : ℝ}
    (hx : 0 < x) :
    ∫ s in Ioi (1 : ℝ), cexp (I * x * s) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) =
      Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (π * I / 2) * (1 / 2 * x) ^ ν * hankelH1 ν x := by
  have hre : (-ν - 1 / 2).re = -ν.re - 1 / 2 := by
    rw [sub_re, neg_re]; norm_num
  have hw := integrableOn_mehlerSonine_weight h0 h1
  have hupper : ∀ ζ : ℂ, 0 < ζ.im →
      ∫ s in Ioi (1 : ℝ), cexp (I * ζ * s) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) =
        Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (π * I / 2) * (1 / 2 * ζ) ^ ν * hankelH1 ν ζ := by
    intro ζ hζ
    set z := -I * ζ with hz
    have hzre : 0 < z.re := by rw [hz]; simpa using hζ
    have hIz : I * z = ζ := by rw [hz, ← mul_assoc, mul_neg, I_mul_I]; ring
    have h := integral_exp_mul_sq_sub_one (α := -ν - 1 / 2) (by rw [hre]; linarith) hzre
    rw [show -ν - 1 / 2 + 1 / 2 = -ν by ring, neg_neg, besselK_neg _ hzre,
      besselK_eq_hankelH1 _ hzre, hIz, show -ν - 1 / 2 + 1 = 1 / 2 - ν by ring] at h
    have e : ∀ s : ℝ, cexp (I * ζ * s) = cexp (-(z * s)) := fun s => by
      congr 1; rw [hz]; ring
    simp only [e]
    rw [h, ← hIz, half_I_mul_cpow hzre]; ring
  have hray : Tendsto (sonineRay x) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have := ((continuous_sonineRay x).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [sonineRay_zero] at this
  have hxm : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have hL : Tendsto (fun ε => ∫ s in Ioi (1 : ℝ), cexp (I * sonineRay x ε * s) *
      ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (1 : ℝ), cexp (I * x * s) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => (by fun_prop : Continuous fun s : ℝ =>
        cexp (I * sonineRay x ε * s)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      ?_ hw.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, norm_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have hs0 : (0 : ℝ) < s := one_pos.trans hs
      have hε0 : (0 : ℝ) < ε := hε
      rw [re_mul_ofReal, I_mul_re, sonineRay_im]
      have : 0 < x * ε * s := by positivity
      linarith
    · filter_upwards with s
      have hc : Continuous fun ζ : ℂ => cexp (I * ζ * s) := by fun_prop
      exact ((hc.tendsto _).comp hray).mul_const _
  have hR : Tendsto (fun ε => Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (π * I / 2) *
      (1 / 2 * sonineRay x ε) ^ ν * hankelH1 ν (sonineRay x ε)) (𝓝[>] 0)
      (𝓝 (Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (π * I / 2) * (1 / 2 * x) ^ ν * hankelH1 ν x)) := by
    have hx2 : 1 / 2 * (x : ℂ) ∈ slitPlane := by
      rw [show (1 / 2 : ℂ) * x = ((1 / 2 * x : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    have t5 : ContinuousAt (fun z : ℂ => (1 / 2 * z) ^ ν) (x : ℂ) :=
      (by fun_prop : ContinuousAt (fun z : ℂ => 1 / 2 * z) (x : ℂ)).cpow continuousAt_const hx2
    exact ((t5.tendsto.comp hray).const_mul _).mul
      (((continuousOn_hankelH1_slitPlane _).continuousAt
        (isOpen_slitPlane.mem_nhds hxm)).tendsto.comp hray)
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hupper _ (by rw [sonineRay_im]; exact mul_pos hx hε)).symm

theorem conj_half_sub (w : ℂ) : conj (1 / 2 - w) = 1 / 2 - conj w := by
  have h := conj_ofReal (1 / 2)
  push_cast at h
  rw [map_sub, h]

/-- **DLMF 10.9.12** (`Y_ν`), for `0 < ℜν < ½`:
`∫₁^∞ cos(xs)(s² − 1)^{−ν−1/2}ds = −½√πΓ(½ − ν)(½x)^νY_ν(x)`. -/
theorem integral_cos_mehlerSonine {ν : ℂ} (h0 : 0 < ν.re) (h1 : ν.re < 1 / 2) {x : ℝ}
    (hx : 0 < x) :
    ∫ s in Ioi (1 : ℝ), ((Real.cos (x * s) : ℝ) : ℂ) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) =
      -(1 / 2 * ((√π : ℝ) : ℂ) * Gamma (1 / 2 - ν) * (1 / 2 * x) ^ ν * besselY ν x) := by
  have hE : ∀ ν : ℂ, 0 < ν.re → ν.re < 1 / 2 → IntegrableOn (fun s : ℝ =>
      cexp (I * x * s) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) (Ioi 1) := fun ν h0 h1 => by
    have hw := integrableOn_mehlerSonine_weight h0 h1
    refine Integrable.mono' hw.norm ((by fun_prop : Continuous fun s : ℝ =>
        cexp (I * x * s)).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
    rw [norm_mul, show I * (x : ℂ) * s = ((x * s : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have c0 : 0 < (conj ν).re := by simpa using h0
  have c1 : (conj ν).re < 1 / 2 := by simpa using h1
  have a1 := integral_exp_I_mehlerSonine h0 h1 hx
  have a2 := congrArg conj (integral_exp_I_mehlerSonine c0 c1 hx)
  rw [← integral_conj] at a2
  have hconj : ∀ s ∈ Ioi (1 : ℝ), conj (cexp (I * x * s) * ((s : ℂ) ^ 2 - 1) ^ (-conj ν - 1 / 2)) =
      cexp (-(I * x * s)) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) := fun s hs => by
    rw [map_mul, ← Complex.exp_conj, show -conj ν - 1 / 2 = conj (-ν - 1 / 2) by
      rw [show -ν - 1 / 2 = -(1 / 2 - -ν) by ring, map_neg, conj_half_sub, map_neg]; ring, show (s : ℂ) ^ 2 - 1 = ((s ^ 2 - 1 : ℝ) : ℂ) by
        push_cast; rfl, conj_ofReal_cpow (sq_sub_one_pos hs)]
    congr 2; simp
  have hconjI : IntegrableOn (fun s : ℝ => cexp (-(I * x * s)) *
      ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) (Ioi 1) := by
    refine IntegrableOn.congr_fun (f := fun s : ℝ => conj (cexp (I * x * s) *
      ((s : ℂ) ^ 2 - 1) ^ (-conj ν - 1 / 2))) ?_ hconj measurableSet_Ioi
    exact Integrable.mono (hE _ c0 c1) (Complex.continuous_conj.comp_aestronglyMeasurable (hE _ c0 c1).1)
      (Eventually.of_forall fun s => (norm_conj _).le)
  rw [setIntegral_congr_fun measurableSet_Ioi hconj] at a2
  have hx2 : ((1 / 2 * x : ℝ) : ℂ) = 1 / 2 * (x : ℂ) := by push_cast; rfl
  have a3 : conj (Gamma (1 / 2 - conj ν) / ((√π : ℝ) : ℂ) * (π * I / 2) * (1 / 2 * (x : ℂ)) ^ conj ν *
      hankelH1 (conj ν) x) =
      -(Gamma (1 / 2 - ν) / ((√π : ℝ) : ℂ) * (π * I / 2) * (1 / 2 * x) ^ ν * hankelH2 ν x) := by
    rw [show (1 / 2 : ℂ) - conj ν = conj (1 / 2 - ν) from (conj_half_sub ν).symm, Gamma_conj, ← hx2]
    have hc2 : conj (2 : ℂ) = 2 := by have := conj_ofReal 2; push_cast at this; exact this
    simp only [map_mul, map_div₀, conj_conj, conj_ofReal, conj_I, hc2]
    rw [conj_ofReal_cpow (by positivity), conj_hankelH1_ofReal hx]
    ring
  rw [a3] at a2
  have e : ∀ s : ℝ, ((Real.cos (x * s) : ℝ) : ℂ) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) =
      1 / 2 * (cexp (I * x * s) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) +
        cexp (-(I * x * s)) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) := fun s => by
    rw [ofReal_cos, Complex.cos, show ((x * s : ℝ) : ℂ) * I = I * x * s by push_cast; ring,
      show -((x * s : ℝ) : ℂ) * I = -(I * x * s) by push_cast; ring]
    ring
  simp only [e]
  rw [integral_const_mul, integral_add (hE ν h0 h1) hconjI, a1, a2, dlmf_10_4_4_Y]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hI : (1 : ℂ) / (2 * I) = -I / 2 := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero) two_ne_zero]
    linear_combination (2 : ℂ) * I_sq
  rw [hI, ← hs2]
  field_simp
  ring

/-! ### `0 < ℜν < ½` -/

/-- `t^νY_ν(t)/(t² + c²)`. -/
noncomputable def lorentzY (ν c : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ν * besselY ν t * ((t : ℂ) ^ 2 + c ^ 2)⁻¹

theorem continuous_lorentz_inv {c : ℂ} (hc : 0 < c.re) :
    Continuous fun t : ℝ => ((t : ℂ) ^ 2 + c ^ 2)⁻¹ :=
  (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ 2 + c ^ 2).inv₀ fun t =>
    slitPlane_ne_zero (lorentz_mem_slitPlane hc t)

theorem exists_norm_lorentz_inv_le {c : ℂ} (hc : 0 < c.re) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, ‖((t : ℂ) ^ 2 + c ^ 2)⁻¹‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨κ, K, hκ, -, h⟩ := lorentz_two_sided hc
  refine ⟨κ⁻¹, by positivity, fun t => ?_⟩
  have := (h c (Metric.mem_closedBall_self (by positivity)) t).1
  rw [norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) this

theorem integral_lorentzY_strip {ν c : ℂ} (h0 : 0 < ν.re) (h1 : ν.re < 1 / 2) (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), lorentzY ν c t = -c ^ (ν - 1) * besselK ν c := by
  have hre : (-ν - 1 / 2).re = -ν.re - 1 / 2 := by
    rw [sub_re, neg_re]; norm_num
  have hc0 : c ≠ 0 := by intro e; rw [e, zero_re] at hc; exact lt_irrefl _ hc
  have hw := integrableOn_mehlerSonine_weight h0 h1
  obtain ⟨C, hC0, hC⟩ := exists_norm_lorentz_inv_le hc
  have hq : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ 2 + c ^ 2)⁻¹) (Ioi 0) :=
    ((integrable_inv_one_add_sq.const_mul C).mono' (continuous_lorentz_inv hc).aestronglyMeasurable
      (Eventually.of_forall hC)).integrableOn
  set G := Gamma (1 / 2 - ν) with hG
  have hG0 : G ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [sub_re]; norm_num; linarith)
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have h2ν : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  -- Fubini
  have hP : Integrable (Function.uncurry fun t s : ℝ => ((t : ℂ) ^ 2 + c ^ 2)⁻¹ *
      (((Real.cos (t * s) : ℝ) : ℂ) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 1))) := by
    have hm := Integrable.mul_prod hq hw
    refine hm.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have e : (Function.uncurry fun t s : ℝ => ((t : ℂ) ^ 2 + c ^ 2)⁻¹ *
          (((Real.cos (t * s) : ℝ) : ℂ) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2))) =
          fun p : ℝ × ℝ => ((Real.cos (p.1 * p.2) : ℝ) : ℂ) *
            (((p.1 : ℂ) ^ 2 + c ^ 2)⁻¹ * ((p.2 : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) := by
        funext p; simp only [Function.uncurry]; ring
      rw [e]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        ((Real.cos (p.1 * p.2) : ℝ) : ℂ)).aestronglyMeasurable.mul hm.aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hswap := integral_integral_swap hP
  have eL : ∀ t ∈ Ioi (0 : ℝ), ∫ s in Ioi (1 : ℝ), ((t : ℂ) ^ 2 + c ^ 2)⁻¹ *
      (((Real.cos (t * s) : ℝ) : ℂ) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) =
        -(1 / 2 * ((√π : ℝ) : ℂ) * G * (2 ^ ν)⁻¹) * lorentzY ν c t := fun t ht => by
    rw [integral_const_mul, integral_cos_mehlerSonine h0 h1 ht, lorentzY,
      show (1 / 2 : ℂ) * t = (t : ℂ) * ((2 : ℝ) : ℂ)⁻¹ by push_cast; ring, ofReal_pos_mul_cpow ht,
      inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos)]
    push_cast; ring
  have eR : ∀ s ∈ Ioi (1 : ℝ), ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ 2 + c ^ 2)⁻¹ *
      (((Real.cos (t * s) : ℝ) : ℂ) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) =
        π / (2 * c) * (cexp (-(c * s)) * ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2)) := fun s hs => by
    have h := integral_inv_sq_add_sq_cos hc (one_pos.trans hs : (0 : ℝ) < s)
    calc _ = ∫ t in Ioi (0 : ℝ), ((s : ℂ) ^ 2 - 1) ^ (-ν - 1 / 2) *
          (1 / (c ^ 2 + (t : ℂ) ^ 2) * ((Real.cos (s * t) : ℝ) : ℂ)) := by
          congr 1; funext t; rw [mul_comm t s, add_comm ((t : ℂ) ^ 2)]; ring
      _ = _ := by rw [integral_const_mul, h]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi eL, setIntegral_congr_fun measurableSet_Ioi eR,
    integral_const_mul, integral_const_mul,
    integral_exp_mul_sq_sub_one (α := -ν - 1 / 2) (by rw [hre]; linarith) hc,
    show -ν - 1 / 2 + 1 / 2 = -ν by ring, neg_neg, besselK_neg _ hc,
    show -ν - 1 / 2 + 1 = 1 / 2 - ν by ring, ← hG] at hswap
  have hcp : (1 / 2 * c) ^ ν = (2 ^ ν)⁻¹ * c ^ ν := by
    rw [show (1 / 2 : ℂ) * c = ((2⁻¹ : ℝ) : ℂ) * c by push_cast; ring,
      ofReal_pos_mul_cpow (by norm_num), ofReal_inv,
      inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos)]
    push_cast; rfl
  rw [hcp] at hswap
  have hA : -(1 / 2 * ((√π : ℝ) : ℂ) * G * (2 ^ ν)⁻¹) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hG0) (inv_ne_zero h2ν))
  refine mul_left_cancel₀ hA (hswap.trans ?_)
  rw [cpow_sub _ _ hc0, cpow_one, ← hs2]
  field_simp

/-! ### Uniform bounds in the order -/

/-- Every punctured neighborhood radius can be shrunk so that the circle avoids the integers. -/
theorem exists_circle_avoid_int (c : ℂ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ ∀ l : ℂ, ‖l - c‖ = δ → ∀ m : ℤ, l ≠ m := by
  have hcount : (Set.range fun m : ℤ => ‖(m : ℂ) - c‖).Countable := Set.countable_range _
  obtain ⟨δ, hδ1, hδ2⟩ := (hcount.dense_compl ℝ).exists_between hδ₀
  exact ⟨δ, hδ2.1, hδ2.2, fun l hl m e => hδ1 ⟨m, by simp only; rw [← e, hl]⟩⟩

/-- The maximum modulus principle in the order for `t^{ν+k}Y_ν(t)`. -/
theorem exists_norm_besselY_le_of_circle_gen (c : ℂ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ K : ℝ, 0 < δ ∧ δ < δ₀ ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ G : ℝ,
      (∀ l : ℂ, ‖l - c‖ = δ → ‖(t : ℂ) ^ l * besselJ l t‖ ≤ G ∧ ‖(t : ℂ) ^ l * besselJ (-l) t‖ ≤ G) →
      ∀ ν : ℂ, ‖ν - c‖ ≤ δ → ‖(t : ℂ) ^ ν * besselY ν t‖ ≤ K * G := by
  obtain ⟨δ, hδ, hδδ, hint⟩ := exists_circle_avoid_int c hδ₀
  obtain ⟨μ₀, hμ₀, hmin⟩ := (isCompact_sphere c δ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hδ.le) (f := fun μ => ‖Complex.sin (μ * π)‖) (by fun_prop)
  have hsin : ∀ μ : ℂ, ‖μ - c‖ = δ → Complex.sin (μ * π) ≠ 0 := fun μ hμ =>
    (sin_mul_pi_ne_zero_iff μ).2 (hint μ hμ)
  have hμ₀' : ‖μ₀ - c‖ = δ := by simpa [dist_eq_norm] using hμ₀
  set m := ‖Complex.sin (μ₀ * π)‖
  have hm : 0 < m := norm_pos_iff.2 (hsin μ₀ hμ₀')
  set E := Real.exp ((‖c‖ + δ) * π)
  refine ⟨δ, (E + 1) / m, hδ, hδδ, by positivity, fun t ht G hG ν hν => ?_⟩
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hcirc : ∀ μ ∈ frontier (Metric.ball c δ), ‖(t : ℂ) ^ μ * besselY μ t‖ ≤ (E + 1) / m * G := by
    intro μ hμ
    rw [frontier_ball _ hδ.ne', mem_sphere_iff_norm] at hμ
    have hmle : m ≤ ‖Complex.sin (μ * π)‖ := hmin (by simpa [dist_eq_norm] using hμ)
    have hnorm : ‖μ‖ ≤ ‖c‖ + δ := by
      have := norm_add_le (μ - c) c
      rw [sub_add_cancel, hμ] at this; linarith
    obtain ⟨h1, h2⟩ := hG μ hμ
    have hG0 : 0 ≤ G := (norm_nonneg _).trans h1
    have h3 : ‖Complex.cos (μ * π)‖ ≤ E := by
      refine (norm_sin_cos_le_exp _).2.trans (Real.exp_le_exp.2 ?_)
      rw [im_mul_ofReal, abs_mul, abs_of_pos Real.pi_pos]
      gcongr
      exact (abs_im_le_norm μ).trans hnorm
    rw [dlmf_10_2_3 (hint μ hμ), mul_div_assoc', norm_div, div_le_iff₀ (hm.trans_le hmle)]
    calc ‖(t : ℂ) ^ μ * (besselJ μ t * Complex.cos (μ * π) - besselJ (-μ) t)‖
        = ‖(t : ℂ) ^ μ * besselJ μ t * Complex.cos (μ * π) - (t : ℂ) ^ μ * besselJ (-μ) t‖ := by
          congr 1; ring
      _ ≤ G * E + G := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ = (E + 1) / m * G * m := by field_simp
      _ ≤ _ := by gcongr
  have hd : Differentiable ℂ fun μ : ℂ => (t : ℂ) ^ μ * besselY μ t :=
    (differentiable_id.const_cpow (Or.inl htc)).mul (dlmf_10_2_3_entire_nu htc)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd.diffContOnCl hcirc
    (by rw [closure_ball _ hδ.ne']; simpa [dist_eq_norm] using hν)

/-- `‖t^νY_ν(t)‖ ≤ K(1 + t^r)` on `(0, 1]` near `c`, for any `r < 2ℜc`. -/
theorem exists_cpow_besselY_head_bound (c : ℂ) {r : ℝ} (hr : r < 2 * c.re) : ∃ δ K : ℝ, 0 < δ ∧
    0 ≤ K ∧ ∀ ν : ℂ, ‖ν - c‖ ≤ δ → ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(t : ℂ) ^ ν * besselY ν t‖ ≤ K * (1 + t ^ r) := by
  obtain ⟨δ, K, hδ, hδ1, hK0, hK⟩ := exists_norm_besselY_le_of_circle_gen c
    (δ₀ := (2 * c.re - r) / 2) (by linarith)
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := 1) one_ne_zero
    (ρ := ‖c‖ + δ) (by positivity)
  refine ⟨δ, K * A, hδ, by positivity, fun ν hν t ht => ?_⟩
  have hp : 0 < t ^ r := Real.rpow_pos_of_pos ht.1 _
  have h := hK t ht.1 (A * (1 + t ^ r)) (fun l hl => ?_) ν hν
  · linarith
  · have hnorm : ‖l‖ ≤ ‖c‖ + δ := by
      have := norm_add_le (l - c) c
      rw [sub_add_cancel, hl] at this; linarith
    have hre : r / 2 ≤ l.re := by
      have h1 := (abs_le.1 (abs_re_le_norm (l - c))).1
      rw [hl, sub_re] at h1; linarith
    have h1 := hA l hnorm t ht.1 ht.2
    have h2 := hA (-l) (by rwa [norm_neg]) t ht.1 ht.2
    rw [one_mul] at h1 h2
    have hp1 : 0 < t ^ l.re := Real.rpow_pos_of_pos ht.1 _
    constructor
    · rw [norm_mul, norm_cpow_ofReal_pos ht.1]
      calc _ ≤ t ^ l.re * (A * t ^ l.re) := by gcongr
        _ = A * t ^ (2 * l.re) := by rw [two_mul, Real.rpow_add ht.1]; ring
        _ ≤ A * (1 + t ^ r) := by
            have := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith : r ≤ 2 * l.re)
            gcongr; linarith
    · rw [norm_mul, norm_cpow_ofReal_pos ht.1]
      calc _ ≤ t ^ l.re * (A * t ^ (-l).re) := by gcongr
        _ = A * 1 := by
            rw [neg_re, Real.rpow_neg ht.1.le]; field_simp
        _ ≤ A * (1 + t ^ r) := by gcongr; linarith

/-- `‖t^νY_ν(t)‖ ≤ Kt^r` on `[1, ∞)` near `c`, for any `r > ℜc`. -/
theorem exists_cpow_besselY_tail_bound (c : ℂ) {r : ℝ} (hr : c.re < r) : ∃ δ K : ℝ, 0 < δ ∧
    0 ≤ K ∧ ∀ ν : ℂ, ‖ν - c‖ ≤ δ → ∀ t : ℝ, 1 ≤ t →
      ‖(t : ℂ) ^ ν * besselY ν t‖ ≤ K * t ^ r := by
  obtain ⟨δ, K, hδ, hδ1, hK0, hK⟩ := exists_norm_besselY_le_of_circle_gen c
    (δ₀ := r - c.re) (by linarith)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_order_le (M := ‖c‖ + δ) (by positivity)
  refine ⟨δ, K * B, hδ, by positivity, fun ν hν t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have h := hK t ht0 (B * t ^ r) (fun l hl => ?_) ν hν
  · linarith
  · have hnorm : ‖l‖ ≤ ‖c‖ + δ := by
      have := norm_add_le (l - c) c
      rw [sub_add_cancel, hl] at this; linarith
    have hre : l.re ≤ r := by
      have h1 := (abs_le.1 (abs_re_le_norm (l - c))).2
      rw [hl, sub_re] at h1; linarith
    have h3 : t ^ l.re ≤ t ^ r := Real.rpow_le_rpow_of_exponent_le ht hre
    have h1 := hB l hnorm t ht
    have h2 := hB (-l) (by rwa [norm_neg]) t ht
    constructor <;>
    · rw [norm_mul, norm_cpow_ofReal_pos ht0, mul_comm]
      gcongr

/-! ### Integration by parts -/

/-- `g₁ = 1/(tq)`, `q = t² + c²`. -/
noncomputable def lorentzG1 (c : ℂ) (t : ℝ) : ℂ := ((t : ℂ) * ((t : ℂ) ^ 2 + c ^ 2))⁻¹

/-- `g₂ = g₁′/t = −(3t² + c²)/(t³q²)`. -/
noncomputable def lorentzG2 (c : ℂ) (t : ℝ) : ℂ :=
  -(3 * (t : ℂ) ^ 2 + c ^ 2) / ((t : ℂ) ^ 3 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2)

/-- `g₂′`. -/
noncomputable def lorentzD2 (c : ℂ) (t : ℝ) : ℂ :=
  (-(6 * (t : ℂ)) * ((t : ℂ) ^ 3 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2) +
    (3 * (t : ℂ) ^ 2 + c ^ 2) * (3 * (t : ℂ) ^ 2 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2 +
      (t : ℂ) ^ 3 * (4 * (t : ℂ) * ((t : ℂ) ^ 2 + c ^ 2)))) /
    ((t : ℂ) ^ 3 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2) ^ 2

theorem hasDerivAt_lorentzG1 {c : ℂ} (hc : 0 < c.re) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lorentzG1 c) (t * lorentzG2 c t) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hq := slitPlane_ne_zero (lorentz_mem_slitPlane hc t)
  have h1 : HasDerivAt (fun z : ℂ => z * (z ^ 2 + c ^ 2))
      (1 * ((t : ℂ) ^ 2 + c ^ 2) + t * (2 * t)) (t : ℂ) := by
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2 + c ^ 2) (2 * (t : ℂ)) (t : ℂ) := by
      simpa using (hasDerivAt_pow 2 (t : ℂ)).add_const (c ^ 2)
    exact (hasDerivAt_id' (t : ℂ)).mul h2
  refine (h1.inv (mul_ne_zero h0 hq)).comp_ofReal.congr_deriv ?_
  rw [lorentzG2]; field_simp; ring

theorem hasDerivAt_lorentzG2 {c : ℂ} (hc : 0 < c.re) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lorentzG2 c) (lorentzD2 c t) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hq := slitPlane_ne_zero (lorentz_mem_slitPlane hc t)
  have h2 : HasDerivAt (fun z : ℂ => z ^ 2 + c ^ 2) (2 * (t : ℂ)) (t : ℂ) := by
    simpa using (hasDerivAt_pow 2 (t : ℂ)).add_const (c ^ 2)
  have h3 : HasDerivAt (fun z : ℂ => -(3 * z ^ 2 + c ^ 2)) (-(6 * (t : ℂ))) (t : ℂ) := by
    refine (((hasDerivAt_pow 2 (t : ℂ)).const_mul 3).add_const (c ^ 2)).neg.congr_deriv ?_
    push_cast; ring
  have h4 : HasDerivAt (fun z : ℂ => z ^ 3 * (z ^ 2 + c ^ 2) ^ 2)
      (3 * (t : ℂ) ^ 2 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2 +
        (t : ℂ) ^ 3 * (4 * (t : ℂ) * ((t : ℂ) ^ 2 + c ^ 2))) (t : ℂ) := by
    refine ((hasDerivAt_pow 3 (t : ℂ)).mul (h2.pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; ring
  refine (h3.div h4 (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 2 hq))).comp_ofReal.congr_deriv ?_
  rw [lorentzD2]; congr 1; ring

theorem exists_lorentzG_bounds {c : ℂ} (hc : 0 < c.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    ‖lorentzG1 c t‖ ≤ C * t ^ (-3 : ℝ) ∧ ‖lorentzG2 c t‖ ≤ C * t ^ (-5 : ℝ) ∧
      ‖lorentzD2 c t‖ ≤ C * t ^ (-6 : ℝ) := by
  obtain ⟨κ, K, hκ, hK, h⟩ := lorentz_two_sided hc
  set N := 3 + ‖c‖ ^ 2 with hN
  have hN0 : 0 < N := by positivity
  set C3 := (6 * (2 * K) ^ 2 + N * (3 * (2 * K) ^ 2 + 4 * (2 * K))) / κ ^ 4 with hC3
  refine ⟨1 / κ + N / κ ^ 2 + C3, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨h1, h2⟩ := h c (Metric.mem_closedBall_self (by positivity)) t
  set q := ‖(t : ℂ) ^ 2 + c ^ 2‖ with hq
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hq1 : κ * t ^ 2 ≤ q := le_trans (by nlinarith) h1
  have hq2 : q ≤ 2 * K * t ^ 2 := h2.trans (by nlinarith [mul_le_mul_of_nonneg_left ht2 hK.le])
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq1
  have hnt : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht0.le]
  have hNb : ‖3 * (t : ℂ) ^ 2 + c ^ 2‖ ≤ N * t ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, hnt]
    have : ‖(3 : ℂ)‖ = 3 := by simp
    rw [this, hN]
    nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg ‖c‖)]
  have rp : ∀ n : ℕ, t ^ (-(n : ℝ)) = (t ^ n)⁻¹ := fun n => by
    rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
  have p3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by rw [← rp 3]; norm_num
  have p5 : t ^ (-5 : ℝ) = (t ^ 5)⁻¹ := by rw [← rp 5]; norm_num
  have p6 : t ^ (-6 : ℝ) = (t ^ 6)⁻¹ := by rw [← rp 6]; norm_num
  have hC30 : 0 ≤ C3 := by positivity
  have hM : κ ^ 2 * t ^ 7 ≤ t ^ 3 * q ^ 2 := by
    calc κ ^ 2 * t ^ 7 = t ^ 3 * (κ * t ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · have b1 : ‖lorentzG1 c t‖ ≤ 1 / κ * t ^ (-3 : ℝ) := by
      rw [lorentzG1, norm_inv, norm_mul, hnt, ← hq, p3, inv_eq_one_div]
      rw [show 1 / κ * (t ^ 3)⁻¹ = 1 / (t * (κ * t ^ 2)) by field_simp]
      gcongr
    refine b1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ N / κ ^ 2 := by positivity
    linarith
  · have b2 : ‖lorentzG2 c t‖ ≤ N / κ ^ 2 * t ^ (-5 : ℝ) := by
      rw [lorentzG2, norm_div, norm_neg, norm_mul, norm_pow, norm_pow, hnt, ← hq, p5]
      calc _ ≤ N * t ^ 2 / (κ ^ 2 * t ^ 7) := by gcongr
        _ = _ := by field_simp
    refine b2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ 1 / κ := by positivity
    linarith
  · have b3 : ‖lorentzD2 c t‖ ≤ C3 * t ^ (-6 : ℝ) := by
      have n6 : ‖(6 : ℂ)‖ = 6 := by simp
      have n3 : ‖(3 : ℂ)‖ = 3 := by simp
      have n4 : ‖(4 : ℂ)‖ = 4 := by simp
      have hnum : ‖-(6 * (t : ℂ)) * ((t : ℂ) ^ 3 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2) +
          (3 * (t : ℂ) ^ 2 + c ^ 2) * (3 * (t : ℂ) ^ 2 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2 +
            (t : ℂ) ^ 3 * (4 * (t : ℂ) * ((t : ℂ) ^ 2 + c ^ 2)))‖ ≤
          (6 * (2 * K) ^ 2 + N * (3 * (2 * K) ^ 2 + 4 * (2 * K))) * t ^ 8 := by
        have a1 : ‖3 * (t : ℂ) ^ 2 * ((t : ℂ) ^ 2 + c ^ 2) ^ 2 +
            (t : ℂ) ^ 3 * (4 * (t : ℂ) * ((t : ℂ) ^ 2 + c ^ 2))‖ ≤
            3 * t ^ 2 * q ^ 2 + t ^ 3 * (4 * t * q) := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, norm_pow, hnt, n3, n4, ← hq]; exact le_rfl
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul (3 * (t : ℂ) ^ 2 + c ^ 2)]
        simp only [norm_neg, norm_mul, norm_pow, hnt, n6, ← hq]
        calc _ ≤ 6 * t * (t ^ 3 * (2 * K * t ^ 2) ^ 2) +
              N * t ^ 2 * (3 * t ^ 2 * (2 * K * t ^ 2) ^ 2 + t ^ 3 * (4 * t * (2 * K * t ^ 2))) := by
              refine add_le_add (by gcongr) (mul_le_mul hNb (a1.trans (by gcongr))
                (norm_nonneg _) (by positivity))
          _ = _ := by ring
      rw [lorentzD2, norm_div, norm_pow (_ * _), norm_mul, norm_pow, norm_pow, hnt, ← hq, p6]
      calc _ ≤ (6 * (2 * K) ^ 2 + N * (3 * (2 * K) ^ 2 + 4 * (2 * K))) * t ^ 8 /
            (κ ^ 2 * t ^ 7) ^ 2 := by gcongr
        _ = _ := by rw [hC3]; field_simp
    refine b3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ 1 / κ + N / κ ^ 2 := by positivity
    linarith

theorem continuousOn_lorentzD2 {c : ℂ} (hc : 0 < c.re) : ContinuousOn (lorentzD2 c) (Ioi 0) := by
  intro t ht
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
  have hq := slitPlane_ne_zero (lorentz_mem_slitPlane hc t)
  exact ((by fun_prop : ContinuousAt (fun t : ℝ => -(6 * (t : ℂ)) * ((t : ℂ) ^ 3 *
    ((t : ℂ) ^ 2 + c ^ 2) ^ 2) + (3 * (t : ℂ) ^ 2 + c ^ 2) * (3 * (t : ℂ) ^ 2 *
      ((t : ℂ) ^ 2 + c ^ 2) ^ 2 + (t : ℂ) ^ 3 * (4 * (t : ℂ) * ((t : ℂ) ^ 2 + c ^ 2)))) t).div
    (by fun_prop) (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 h0)
      (pow_ne_zero 2 hq)))).continuousWithinAt

/-- `∫₁^R t^{ν+1}Y_νg = [t^{ν+1}Y_{ν+1}g]₁^R − ∫₁^R t^{ν+1}Y_{ν+1}g′`. -/
theorem integral_one_besselY_by_parts (ν : ℂ) {g g' : ℝ → ℂ}
    (hg : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Ioi 0)) {R : ℝ}
    (hR : 1 ≤ R) :
    ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (ν + 1) * besselY ν t * g t =
      (R : ℂ) ^ (ν + 1) * besselY (ν + 1) R * g R - besselY (ν + 1) 1 * g 1 -
        ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (ν + 1) * besselY (ν + 1) t * g' t := by
  have hpos : ∀ t ∈ uIcc 1 R, 0 < t := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact one_pos.trans_le ht.1
  have hsub : uIcc 1 R ⊆ Ioi 0 := fun t ht => hpos t ht
  have hd : ∀ t ∈ uIcc 1 R, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (ν + 1) * besselY (ν + 1) t * g t)
      ((t : ℂ) ^ (ν + 1) * besselY ν t * g t + (t : ℂ) ^ (ν + 1) * besselY (ν + 1) t * g' t) t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos t ht).ne'
    refine (((hasDerivAt_cpow_ofReal (ν + 1) (hpos t ht)).mul
      (hasDerivAt_besselY_ofReal_sub (ν + 1) (hpos t ht))).mul (hg t (hpos t ht))).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [add_sub_cancel_right, cpow_add _ _ ht0, cpow_one]
    field_simp
    ring
  have hgc : ContinuousOn g (Ioi 0) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (ν + 1) * besselY ν t * g t) volume 1 R :=
    (((continuousOn_cpow_mul_besselY (ν + 1) ν).mul hgc).mono hsub).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (ν + 1) * besselY (ν + 1) t * g' t)
      volume 1 R :=
    (((continuousOn_cpow_mul_besselY (ν + 1) (ν + 1)).mul hg').mono hsub).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, ofReal_one, one_cpow, one_mul] at this
  linear_combination this

/-- The value of `∫₀^∞ t^νY_ν(t)/(t² + c²)dt`, `−½ < ℜν < 5/2`, through absolutely convergent
integrals. -/
noncomputable def lorentzYValue (c ν : ℂ) : ℂ :=
  (∫ t in Ioc (0 : ℝ) 1, lorentzY ν c t) - besselY (ν + 1) 1 * lorentzG1 c 1 +
    besselY (ν + 2) 1 * lorentzG2 c 1 +
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t * lorentzD2 c t

theorem continuousOn_lorentzY (ν : ℂ) {c : ℂ} (hc : 0 < c.re) :
    ContinuousOn (lorentzY ν c) (Ioi 0) :=
  (continuousOn_cpow_mul_besselY ν ν).mul (continuous_lorentz_inv hc).continuousOn

theorem integrableOn_lorentzY_head {ν c : ℂ} (hν : -(1 / 2) < ν.re) (hc : 0 < c.re) :
    IntegrableOn (lorentzY ν c) (Ioc 0 1) := by
  have h1 := integrableOn_Ioc_cpow_mul_besselY (μ := ν) (ν := ν) (by rw [add_re]; linarith)
    (by rw [sub_self, zero_re]; norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h1).mul_continuousOn
      (continuous_lorentz_inv hc).continuousOn)

theorem integrableOn_lorentzY_tail {ν c : ℂ} (hν : ν.re < 5 / 2) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t * lorentzD2 c t) (Ioi 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_lorentzG_bounds hc
  obtain ⟨δ, K, hδ, hK0, hK⟩ := exists_cpow_besselY_tail_bound (ν + 2) (r := ν.re + 5 / 2)
    (by rw [add_re]; norm_num)
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := ν.re + 5 / 2 + -6) (by linarith)
    one_pos).const_mul (K * C)) ((((continuousOn_cpow_mul_besselY (ν + 2) (ν + 2)).mul
      (continuousOn_lorentzD2 hc)).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := one_pos.trans ht
  rw [norm_mul, Real.rpow_add ht0]
  calc _ ≤ K * t ^ (ν.re + 5 / 2) * (C * t ^ (-6 : ℝ)) :=
        mul_le_mul (hK _ (by simpa using hδ.le) t (le_of_lt ht)) (hC t (le_of_lt ht)).2.2
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem tendsto_integral_lorentzY {ν c : ℂ} (h0 : -(1 / 2) < ν.re) (h1 : ν.re < 5 / 2)
    (hc : 0 < c.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, lorentzY ν c t) atTop (𝓝 (lorentzYValue c ν)) := by
  obtain ⟨C, hC0, hC⟩ := exists_lorentzG_bounds hc
  have hbd : ∀ (k : ℕ) (g : ℝ → ℂ) (e : ℝ), (∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ C * t ^ e) →
      ν.re + k - 1 / 2 + e < 0 →
      Tendsto (fun R : ℝ => (R : ℂ) ^ (ν + k) * besselY (ν + k) R * g R) atTop (𝓝 0) := by
    intro k g e hg he
    obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_rpow (ν + k)
    refine squeeze_zero_norm' (a := fun t : ℝ => K * C * t ^ (-(-(ν.re + k - 1 / 2 + e)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : 0 < t := one_pos.trans_le ht
      have ee : t ^ (-(-(ν.re + k - 1 / 2 + e))) =
          t ^ (ν.re + k) * t ^ (-(1 / 2) : ℝ) * t ^ e := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, add_re, natCast_re, ee]
      calc _ ≤ t ^ (ν.re + k) * (K * t ^ (-(1 / 2) : ℝ)) * (C * t ^ e) := by
            gcongr
            · exact hK t ht
            · exact hg t ht
        _ = _ := by ring
    · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(ν.re + k - 1 / 2 + e))).const_mul
        (K * C)
  have b1 := hbd 1 (lorentzG1 c) (-3) (fun t ht => (hC t ht).1) (by push_cast; linarith)
  have b2 := hbd 2 (lorentzG2 c) (-5) (fun t ht => (hC t ht).2.1) (by push_cast; linarith)
  push_cast at b1 b2
  have b3 := intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_lorentzY_tail h1 hc) tendsto_id
  have hlim := (((b1.sub_const (besselY (ν + 1) 1 * lorentzG1 c 1)).sub
    (b2.sub_const (besselY (ν + 2) 1 * lorentzG2 c 1))).add b3).const_add
      (∫ t in Ioc (0 : ℝ) 1, lorentzY ν c t)
  have hval : (∫ t in Ioc (0 : ℝ) 1, lorentzY ν c t) + (0 - besselY (ν + 1) 1 * lorentzG1 c 1 -
      (0 - besselY (ν + 2) 1 * lorentzG2 c 1) +
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t * lorentzD2 c t) =
      lorentzYValue c ν := by rw [lorentzYValue]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hsub : uIcc 1 R ⊆ Ioi 0 := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact one_pos.trans_le ht.1
  have i1 : IntervalIntegrable (lorentzY ν c) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (integrableOn_lorentzY_head h0 hc)
  have i2 : IntervalIntegrable (lorentzY ν c) volume 1 R :=
    ((continuousOn_lorentzY ν hc).mono hsub).intervalIntegrable
  have hG2c : ContinuousOn (fun t : ℝ => (t : ℂ) * lorentzG2 c t) (Ioi 0) := fun t ht =>
    (continuous_ofReal.continuousAt.mul (hasDerivAt_lorentzG2 hc ht).continuousAt).continuousWithinAt
  have p1 := integral_one_besselY_by_parts ν (fun t ht => hasDerivAt_lorentzG1 hc ht) hG2c hR
  have p2 := integral_one_besselY_by_parts (ν + 1) (fun t ht => hasDerivAt_lorentzG2 hc ht)
    (continuousOn_lorentzD2 hc) hR
  rw [show ν + 1 + 1 = ν + 2 by ring] at p2
  have e1 : ∫ t in (1 : ℝ)..R, lorentzY ν c t =
      ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (ν + 1) * besselY ν t * lorentzG1 c t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h0' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt (hsub ht))
    rw [lorentzY, lorentzG1, cpow_add _ _ h0', cpow_one, mul_inv]; field_simp
  have e2 : ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (ν + 1) * besselY (ν + 1) t * (t * lorentzG2 c t) =
      ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (ν + 2) * besselY (ν + 1) t * lorentzG2 c t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h0' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt (hsub ht))
    rw [show ν + 2 = (ν + 1) + 1 by ring, cpow_add (ν + 1) 1 h0', cpow_one]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_of_le zero_le_one, e1, p1, e2, p2]
  simp only [id]
  ring

/-! ### Holomorphy in `ν` -/

/-- The derivative in a parameter is a.e. strongly measurable. -/
theorem aestronglyMeasurable_param_deriv {μ : Measure ℝ} {F F' : ℂ → ℝ → ℂ} (z : ℂ)
    (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ t ∂μ, HasDerivAt (fun z => F z t) (F' z t) z) : AEStronglyMeasurable (F' z) μ := by
  set h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hh
  have hh0 : ∀ n, h n ≠ 0 := fun n => ofReal_ne_zero.2 (by positivity)
  have hl : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hh0⟩
    have h2 := (continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ofReal_zero] at h2
    exact h2
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n t => (h n)⁻¹ • (F (z + h n) t - F z t))
    (fun n => (((hm (z + h n)).sub (hm z)).const_smul (h n)⁻¹).congr
      (Eventually.of_forall fun _ => rfl)) ?_
  filter_upwards [hd] with t ht using ht.tendsto_slope_zero.comp hl

theorem differentiableOn_lorentzYValue {c : ℂ} (hc : 0 < c.re) :
    DifferentiableOn ℂ (lorentzYValue c) {ν | -(1 / 2) < ν.re ∧ ν.re < 5 / 2} := by
  set S : Set ℂ := {ν | -(1 / 2) < ν.re ∧ ν.re < 5 / 2} with hS
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hYd : ∀ (k : ℂ) (t : ℝ), 0 < t →
      Differentiable ℂ fun ν : ℂ => (t : ℂ) ^ (ν + k) * besselY (ν + k) t := fun k t ht => by
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    exact (((differentiable_id.add_const k).const_cpow (Or.inl htc)).mul
      ((dlmf_10_2_3_entire_nu htc).comp (differentiable_id.add_const k)))
  -- the integral over `(0, 1]`
  have hH : DifferentiableOn ℂ (fun ν => ∫ t in Ioc (0 : ℝ) 1, lorentzY ν c t) S := by
    have hm : ∀ ν : ℂ, AEStronglyMeasurable (lorentzY ν c) (volume.restrict (Ioc 0 1)) := fun ν =>
      ((continuousOn_lorentzY ν hc).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    have hd : ∀ ν : ℂ, ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun ν => lorentzY ν c t)
        (deriv (fun ν => lorentzY ν c t) ν) ν := fun ν t ht => by
      have h := hYd 0 t ht.1
      simp only [add_zero] at h
      exact ((h.mul_const _) ν).hasDerivAt
    refine differentiableOn_integral_of_holo (F := fun ν (t : ℝ) => lorentzY ν c t)
      (F' := fun ν t => deriv (fun ν => lorentzY ν c t) ν) (fun ν _ => hm ν)
      (fun ν _ => aestronglyMeasurable_param_deriv (F := fun ν t => lorentzY ν c t)
        (F' := fun ν t => deriv (fun ν => lorentzY ν c t) ν) ν hm
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hd ν t ht)) ?_
    intro ν₀ hν₀
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hSo ν₀ hν₀
    obtain ⟨C, hC0, hC⟩ := exists_norm_lorentz_inv_le hc
    have hr : (2 * ν₀.re - 1) / 2 < 2 * ν₀.re := by linarith [hν₀.1]
    obtain ⟨δ, K, hδ, hK0, hK⟩ := exists_cpow_besselY_head_bound ν₀ hr
    refine ⟨min r0 δ / 2, by positivity, (Metric.ball_subset_ball (by
      have := min_le_left r0 δ; linarith [lt_min hr0 hδ])).trans hball,
      fun t => K * (1 + t ^ ((2 * ν₀.re - 1) / 2)) * C, ?_, ?_, ?_⟩
    · have h1 : IntegrableOn (fun t : ℝ => t ^ ((2 * ν₀.re - 1) / 2)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith [hν₀.1]))
      have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
        integrableOn_const (by simp)
      exact ((h2.add h1).const_mul K).mul_const C
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht ν _ using hd ν t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht ν hν
      have hνδ : ‖ν - ν₀‖ ≤ δ := by
        rw [mem_closedBall_iff_norm] at hν
        linarith [min_le_right r0 δ]
      have hq : ‖((t : ℂ) ^ 2 + c ^ 2)⁻¹‖ ≤ C := (hC t).trans (mul_le_of_le_one_right hC0
        (inv_le_one_of_one_le₀ (by nlinarith)))
      have hp : 0 < t ^ ((2 * ν₀.re - 1) / 2) := Real.rpow_pos_of_pos ht.1 _
      rw [lorentzY, norm_mul]
      exact mul_le_mul (hK ν hνδ t ht) hq (norm_nonneg _) (by positivity)
  -- the integral over `(1, ∞)`
  have hT : DifferentiableOn ℂ (fun ν => ∫ t in Ioi (1 : ℝ),
      (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t * lorentzD2 c t) S := by
    have hm : ∀ ν : ℂ, AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t *
        lorentzD2 c t) (volume.restrict (Ioi 1)) := fun ν =>
      (((continuousOn_cpow_mul_besselY (ν + 2) (ν + 2)).mul (continuousOn_lorentzD2 hc)).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    have hd : ∀ ν : ℂ, ∀ t ∈ Ioi (1 : ℝ), HasDerivAt (fun ν => (t : ℂ) ^ (ν + 2) *
        besselY (ν + 2) t * lorentzD2 c t) (deriv (fun ν => (t : ℂ) ^ (ν + 2) *
          besselY (ν + 2) t * lorentzD2 c t) ν) ν := fun ν t ht =>
      (((hYd 2 t (one_pos.trans ht)).mul_const _) ν).hasDerivAt
    refine differentiableOn_integral_of_holo (F := fun ν (t : ℝ) => (t : ℂ) ^ (ν + 2) *
        besselY (ν + 2) t * lorentzD2 c t)
      (F' := fun ν t => deriv (fun ν => (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t * lorentzD2 c t) ν)
      (fun ν _ => hm ν) (fun ν _ => aestronglyMeasurable_param_deriv
        (F := fun ν t => (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t * lorentzD2 c t)
        (F' := fun ν t => deriv (fun ν => (t : ℂ) ^ (ν + 2) * besselY (ν + 2) t *
          lorentzD2 c t) ν) ν hm
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hd ν t ht)) ?_
    intro ν₀ hν₀
    obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hSo ν₀ hν₀
    obtain ⟨C, hC0, hC⟩ := exists_lorentzG_bounds hc
    obtain ⟨δ, K, hδ, hK0, hK⟩ := exists_cpow_besselY_tail_bound (ν₀ + 2) (r := ν₀.re + 5 / 2)
      (by rw [add_re]; norm_num)
    refine ⟨min r0 δ / 2, by positivity, (Metric.ball_subset_ball (by
      have := min_le_left r0 δ; linarith [lt_min hr0 hδ])).trans hball,
      fun t => K * C * t ^ (ν₀.re + 5 / 2 + -6),
      (integrableOn_Ioi_rpow_of_lt (by linarith [hν₀.2]) one_pos).const_mul _, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ν _ using hd ν t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ν hν
      have ht0 : 0 < t := one_pos.trans ht
      have hνδ : ‖ν + 2 - (ν₀ + 2)‖ ≤ δ := by
        rw [mem_closedBall_iff_norm] at hν
        rw [add_sub_add_right_eq_sub]
        linarith [min_le_right r0 δ]
      rw [norm_mul, Real.rpow_add ht0]
      calc _ ≤ K * t ^ (ν₀.re + 5 / 2) * (C * t ^ (-6 : ℝ)) :=
            mul_le_mul (hK _ hνδ t (le_of_lt ht)) (hC t (le_of_lt ht)).2.2
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hY1 : ∀ k : ℂ, Differentiable ℂ fun ν : ℂ => besselY (ν + k) 1 := fun k =>
    (dlmf_10_2_3_entire_nu one_ne_zero).comp (differentiable_id.add_const k)
  exact ((hH.sub ((hY1 1).mul_const _).differentiableOn).add
    ((hY1 2).mul_const _).differentiableOn).add hT

theorem lorentzYValue_eq {ν c : ℂ} (h0 : -(1 / 2) < ν.re) (h1 : ν.re < 5 / 2) (hc : 0 < c.re) :
    lorentzYValue c ν = -c ^ (ν - 1) * besselK ν c := by
  set S : Set ℂ := {ν | -(1 / 2) < ν.re ∧ ν.re < 5 / 2} with hS
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hSc : IsPreconnected S :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hc0 : c ≠ 0 := by intro e; rw [e, zero_re] at hc; exact lt_irrefl _ hc
  have hR : Differentiable ℂ fun ν : ℂ => -c ^ (ν - 1) * besselK ν c :=
    ((differentiable_id.sub_const 1).const_cpow (Or.inl hc0)).neg.mul (differentiable_besselK_nu hc)
  have e4 : ((1 / 4 : ℝ) : ℂ).re = 1 / 4 := ofReal_re _
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_lorentzYValue hc).analyticOnNhd hSo) (hR.differentiableOn.analyticOnNhd hSo)
    hSc (z₀ := ((1 / 4 : ℝ) : ℂ)) ⟨by rw [e4]; norm_num, by rw [e4]; norm_num⟩ ?_ ⟨h0, h1⟩
  have hU : IsOpen {ν : ℂ | 0 < ν.re ∧ ν.re < 1 / 2} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  filter_upwards [hU.mem_nhds (⟨by rw [e4]; norm_num, by rw [e4]; norm_num⟩ :
    ((1 / 4 : ℝ) : ℂ) ∈ {ν : ℂ | 0 < ν.re ∧ ν.re < 1 / 2})] with ν hν
  rw [← integral_lorentzY_strip hν.1 hν.2 hc]
  -- absolute convergence on `(0, ∞)` for these `ν`
  have hint : IntegrableOn (lorentzY ν c) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine (integrableOn_lorentzY_head (by linarith [hν.1]) hc).union ?_
    obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_rpow ν
    obtain ⟨C, hC0, hC⟩ := exists_norm_lorentz_inv_le hc
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := ν.re + -(1 / 2) + -2)
      (by linarith [hν.2]) one_pos).const_mul (K * C)) (((continuousOn_lorentzY ν hc).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := one_pos.trans ht
    have hq : (1 + t ^ 2)⁻¹ ≤ t ^ (-2 : ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
      exact inv_anti₀ (by positivity) (by linarith)
    rw [lorentzY, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, Real.rpow_add ht0,
      Real.rpow_add ht0]
    calc _ ≤ t ^ ν.re * (K * t ^ (-(1 / 2) : ℝ)) * (C * t ^ (-2 : ℝ)) := by
          gcongr
          · exact hK t (le_of_lt ht)
          · exact (hC t).trans (mul_le_mul_of_nonneg_left hq hC0)
      _ = _ := by ring
  exact tendsto_nhds_unique (tendsto_integral_lorentzY (by linarith [hν.1]) (by linarith [hν.2]) hc)
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)

/-! ### DLMF 10.22.47 -/

/-- **DLMF 10.22.47**: for `a > 0`, `ℜb > 0`, `−½ < ℜν < 5/2`,
`∫₀^∞ t^νY_ν(at)/(t² + b²)dt = −b^{ν−1}K_ν(ab)` (the limit of `∫₀^R`). -/
theorem dlmf_10_22_47 {ν b : ℂ} {a : ℝ} (ha : 0 < a) (hb : 0 < b.re) (h0 : -(1 / 2) < ν.re)
    (h1 : ν.re < 5 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ ν * besselY ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2)) atTop
      (𝓝 (-b ^ (ν - 1) * besselK ν (a * b))) := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hab : 0 < ((a : ℂ) * b).re := by rw [re_ofReal_mul]; positivity
  have h := ((tendsto_integral_lorentzY h0 h1 hab).comp (tendsto_id.const_mul_atTop ha)).const_mul
    ((a : ℂ) ^ (1 - ν))
  have hval : (a : ℂ) ^ (1 - ν) * lorentzYValue (a * b) ν = -b ^ (ν - 1) * besselK ν (a * b) := by
    have : (a : ℂ) ^ (1 - ν) * (a : ℂ) ^ (ν - 1) = 1 := by
      rw [← cpow_add _ _ hac, show 1 - ν + (ν - 1) = 0 by ring, cpow_zero]
    rw [lorentzYValue_eq h0 h1 hab, ofReal_pos_mul_cpow ha]
    linear_combination (-b ^ (ν - 1) * besselK ν (a * b)) * this
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
    (fun s : ℝ => lorentzY ν (a * b) s) ha.ne'
  rw [mul_zero] at hsub
  simp only [Function.comp, id]
  have e : ∀ t ∈ uIoc 0 R, lorentzY ν (a * b) (a * t) = (a : ℂ) ^ (ν - 2) *
      ((t : ℂ) ^ ν * besselY ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2)) := fun t _ => by
    have e2 : (((a * t : ℝ) : ℂ)) ^ 2 + ((a : ℂ) * b) ^ 2 =
        (a : ℂ) ^ 2 * ((t : ℂ) ^ 2 + b ^ 2) := by push_cast; ring
    have e3 : (a : ℂ) ^ (ν - 2) = (a : ℂ) ^ ν * ((a : ℂ) ^ 2)⁻¹ := by
      rw [cpow_sub _ _ hac, cpow_ofNat, div_eq_mul_inv]
    rw [lorentzY, e2, e3, ofReal_mul, ofReal_pos_mul_cpow ha, mul_inv]
    ring
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall e),
    intervalIntegral.integral_const_mul, real_smul] at hsub
  have hpow : (a : ℂ) ^ (1 - ν) * ((a : ℂ) * (a : ℂ) ^ (ν - 2)) = 1 := by
    have h2 : (a : ℂ) * (a : ℂ) ^ (ν - 2) = (a : ℂ) ^ (ν - 1) := by
      rw [show ν - 1 = 1 + (ν - 2) by ring, cpow_add _ _ hac, cpow_one]
    rw [h2, ← cpow_add _ _ hac, show 1 - ν + (ν - 1) = 0 by ring, cpow_zero]
  have h4 : ∫ s in (0 : ℝ)..(a * R), lorentzY ν (a * b) s = (a : ℂ) *
      ((a : ℂ) ^ (ν - 2) * ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ ν * besselY ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2)) := by
    rw [hsub]; push_cast; field_simp
  rw [h4]
  linear_combination (∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ ν * besselY ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2)) * hpow

end Azurite.DLMF
