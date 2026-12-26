/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter10.Section22OrthInf
public import Azurite.Texts.DLMF.Chapter10.Section22Pow

@[expose] public section

/-!
# DLMF §10.22(iv): Mellin transforms of `J_ν`

**10.22.43** in the strip `ℜμ < −½` of absolute convergence comes from
`Γ(s)t^{−2s} = ∫₀^∞ u^{s−1}e^{−ut²}du`, Fubini, and 10.22.51; one integration by parts
(`∫₀^R t^μJ_ν = R^μJ_{ν+1}(R) + (ν + 1 − μ)∫₀^R t^{μ−1}J_{ν+1}`) extends it to `ℜμ < ½`, where the
integral converges conditionally and is stated as the limit of `∫₀^R`. **10.22.41** is `μ = 0`;
**10.22.45** follows by parts.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Absolute convergence -/

theorem continuousOn_cpow_mul_besselJ (μ ν : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ μ * besselJ ν t) (Ioi 0) := fun _ ht =>
  ((hasDerivAt_cpow_ofReal μ ht).continuousAt.mul
    (continuousAt_besselJ_ofReal ν ht)).continuousWithinAt

/-- A function continuous on `(0, ∞)` that is `O(t^{−1/2})` at `∞` has `t^μf(t)` integrable on
`(x, ∞)` when `ℜμ < −½`. -/
theorem integrableOn_Ioi_cpow_mul_of_decay {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {K : ℝ}
    (_hK0 : 0 ≤ K) (hK : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * t ^ (-(1 / 2) : ℝ)) {μ : ℂ}
    (hμ : μ.re < -(1 / 2)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * f t) (Ioi x) := by
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ μ * f t) (Ioi 0) := fun t ht =>
    ((hasDerivAt_cpow_ofReal μ ht).continuousAt.continuousWithinAt).mul (hf t ht)
  have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * f t) (Ioi 1) := by
    have hg : IntegrableOn (fun t : ℝ => K * t ^ (μ.re - 1 / 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine Integrable.mono' hg ((hc.mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := one_pos.trans ht
    rw [norm_mul, norm_cpow_ofReal_pos ht0, sub_eq_add_neg, Real.rpow_add ht0]
    calc _ ≤ t ^ μ.re * (K * t ^ (-(1 / 2) : ℝ)) := by gcongr; exact hK t (le_of_lt ht)
      _ = _ := by ring
  rcases le_total 1 x with h | h
  · exact h1.mono_set (Ioi_subset_Ioi h)
  · rw [← Ioc_union_Ioi_eq_Ioi h]
    refine IntegrableOn.union ?_ h1
    exact ((hc.mono fun t (ht : t ∈ Icc x 1) => lt_of_lt_of_le hx ht.1).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- `t^μJ_ν(t)` is integrable on `(0, ∞)` for `ℜ(μ + ν) > −1`, `ℜμ < −½`. -/
theorem integrableOn_cpow_mul_besselJ {μ ν : ℂ} (h : -1 < (μ + ν).re) (hμ : μ.re < -(1 / 2)) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * besselJ ν t) (Ioi 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow ν
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegrable_cpow_mul_besselJ h zero_le_one)).union
    (integrableOn_Ioi_cpow_mul_of_decay (fun t ht =>
      (continuousAt_besselJ_ofReal ν ht).continuousWithinAt) hK0 hK hμ one_pos)

/-! ### The strip of absolute convergence -/

/-- `∫₀^∞ u^{−w−1}e^{−1/(4u)}du = Γ(w)4^w`. -/
theorem integral_cpow_mul_cexp_neg_inv {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (-w - 1) * cexp (-(1 / (4 * u))) = Gamma w * 4 ^ w := by
  have h := integral_comp_rpow_Ioi (fun v : ℝ => (v : ℂ) ^ (w - 1) * cexp (-(1 / 4 * v)))
    (p := -1) (by norm_num)
  rw [integral_cpow_mul_cexp_neg hw (z := 1 / 4) (by norm_num), one_div,
    inv_cpow _ _ (by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne), cpow_neg, inv_inv] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
  have e1 : ((u ^ (-1 : ℝ) : ℝ) : ℂ) = (u : ℂ)⁻¹ := by rw [Real.rpow_neg_one, ofReal_inv]
  have e2 : (((u : ℂ))⁻¹) ^ (w - 1) = (u : ℂ) ^ (1 - w) := by
    rw [inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (le_of_lt hu)]; exact Real.pi_pos.ne),
      ← cpow_neg]; congr 1; ring
  have e3 : ((u ^ (-1 - 1 : ℝ) : ℝ) : ℂ) = (u : ℂ) ^ (-2 : ℂ) := by
    rw [ofReal_cpow (le_of_lt hu)]; norm_num
  simp only [real_smul]
  rw [e1, e2, abs_neg, abs_one, one_mul, e3, ← mul_assoc, ← cpow_add _ _ hu0,
    show (-2 : ℂ) + (1 - w) = -w - 1 by ring]
  congr 2
  field_simp

/-- **10.22.43** in the strip of absolute convergence `−1 − ℜν < ℜμ < −½`. -/
theorem integral_cpow_mul_besselJ_strip {μ ν : ℂ} (h : -1 < (μ + ν).re) (hμ : μ.re < -(1 / 2)) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * besselJ ν t =
      2 ^ μ * Gamma ((ν + μ + 1) / 2) / Gamma ((ν - μ + 1) / 2) := by
  rw [add_re] at h
  set s := (ν - μ + 1) / 2 with hs
  set w := (ν + μ + 1) / 2 with hw
  have hsre : s.re = (ν.re - μ.re + 1) / 2 := by
    rw [hs, show (ν - μ + 1) / 2 = ((1 / 2 : ℝ) : ℂ) * (ν - μ + 1) by push_cast; ring,
      re_ofReal_mul]; simp; ring
  have hwre : w.re = (ν.re + μ.re + 1) / 2 := by
    rw [hw, show (ν + μ + 1) / 2 = ((1 / 2 : ℝ) : ℂ) * (ν + μ + 1) by push_cast; ring,
      re_ofReal_mul]; simp; ring
  have hs0 : 0 < s.re := by rw [hsre]; linarith
  have hw0 : 0 < w.re := by rw [hwre]; linarith
  have hν : -1 < ν.re := by linarith
  set f : ℝ → ℝ → ℂ := fun t u =>
    (t : ℂ) ^ (ν + 1) * besselJ ν t * ((u : ℂ) ^ (s - 1) * cexp (-((t : ℂ) ^ 2 * u))) with hf
  have hpow : ∀ t : ℝ, 0 < t → ((t : ℂ) ^ 2) ^ (-s) = (t : ℂ) ^ (-(2 * s)) := fun t ht => by
    rw [sq_cpow (by simpa using ht)]; congr 1; ring
  -- integrability on the product
  have hnorm : ∀ t : ℝ, 0 < t → ∀ u : ℝ, 0 < u → ‖f t u‖ =
      ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ * (u ^ (s.re - 1) * Real.exp (-(t ^ 2 * u))) := by
    intro t ht u hu
    simp only [hf]
    rw [norm_mul, norm_mul ((u : ℂ) ^ (s - 1)), norm_cpow_ofReal_pos hu, norm_exp, ← ofReal_pow,
      ← ofReal_mul, ← ofReal_neg, ofReal_re]
    simp
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (ν + 1) * besselJ ν p.1)
          (Ioi 0 ×ˢ Ioi 0) :=
        (continuousOn_cpow_mul_besselJ (ν + 1) ν).comp continuousOn_fst fun p hp => hp.1
      have c2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (s - 1)) (Ioi 0 ×ˢ Ioi 0) :=
        ContinuousOn.comp (g := fun u : ℝ => (u : ℂ) ^ (s - 1)) (t := Ioi 0)
          (fun u hu => (hasDerivAt_cpow_ofReal (s - 1) hu).continuousAt.continuousWithinAt)
          continuousOn_snd fun p hp => hp.2
      exact c1.mul (c2.mul (by fun_prop))
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht2 : 0 < ((t : ℂ) ^ 2).re := by rw [← ofReal_pow, ofReal_re]; exact pow_pos ht 2
      have h1 := Real.GammaIntegral_convergent hs0
      have h2 : IntegrableOn (fun u : ℝ => u ^ (s.re - 1) * Real.exp (-(t ^ 2) * u ^ (1 : ℝ)))
          (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (pow_pos ht 2)
      refine Integrable.mono' (h2.const_mul ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
        exact (continuousAt_const.mul ((hasDerivAt_cpow_ofReal (s - 1) hu).continuousAt.mul
          (by fun_prop : ContinuousAt (fun u : ℝ => cexp (-((t : ℂ) ^ 2 * u))) u))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Function.uncurry_apply_pair, hnorm t ht u hu, Real.rpow_one, neg_mul]
    · have hint : IntegrableOn (fun t : ℝ => Real.Gamma s.re * ‖(t : ℂ) ^ μ * besselJ ν t‖)
          (Ioi 0) := (integrableOn_cpow_mul_besselJ (by rw [add_re]; exact h) hμ).norm.const_mul _
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have e : ∫ u in Ioi (0 : ℝ), ‖Function.uncurry f (t, u)‖ =
          ∫ u in Ioi (0 : ℝ), ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ *
            (u ^ (s.re - 1) * Real.exp (-(t ^ 2 * u))) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => hnorm t ht u hu
      rw [e, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (pow_pos ht 2),
        norm_mul, norm_mul, norm_cpow_ofReal_pos ht, norm_cpow_ofReal_pos ht]
      have e2 : (1 / t ^ 2) ^ s.re = t ^ (-(2 * s.re)) := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt ht),
          ← Real.rpow_mul (le_of_lt ht)]
        congr 1; push_cast; ring
      have e3 : t ^ μ.re = t ^ (ν + 1).re * t ^ (-(2 * s.re)) := by
        rw [← Real.rpow_add ht]; congr 1; rw [hsre]; simp; ring
      rw [e2, e3]; ring
  have hswap := integral_integral_swap hfi
  -- the `u`-integral first
  have hL : ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f t u =
      Gamma s * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * besselJ ν t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht2 : 0 < ((t : ℂ) ^ 2).re := by rw [← ofReal_pow, ofReal_re]; exact pow_pos ht 2
    simp only [hf]
    rw [integral_const_mul, integral_cpow_mul_cexp_neg hs0 ht2, hpow t ht,
      show (t : ℂ) ^ μ = (t : ℂ) ^ (ν + 1) * (t : ℂ) ^ (-(2 * s)) by
        rw [← cpow_add _ _ (ofReal_ne_zero.2 (ne_of_gt ht))]; congr 1; rw [hs]; ring]
    ring
  -- the `t`-integral first
  have hR : ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f t u = 2 ^ μ * Gamma w := by
    have e : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f t u =
        ((2 : ℂ) ^ (ν + 1))⁻¹ * ((u : ℂ) ^ (-w - 1) * cexp (-(1 / (4 * u)))) := fun u hu => by
      have hp : ((√u : ℝ) : ℂ) ^ 2 = u := by rw [← ofReal_pow, Real.sq_sqrt (le_of_lt hu)]
      have h51 := dlmf_10_22_51 (p := ((√u : ℝ) : ℂ)) hν (by rw [hp, ofReal_re]; exact hu) 1
      rw [hp] at h51
      have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
      calc _ = ∫ t in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) *
            (besselJ ν (1 * t) * cexp (-(u * (t : ℂ) ^ 2)) * (t : ℂ) ^ (ν + 1)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            simp only [hf]
            rw [one_mul, mul_comm ((t : ℂ) ^ 2)]; ring
        _ = _ := by
            rw [integral_const_mul, h51, one_cpow,
              show (2 : ℂ) * u = ((2 : ℝ) : ℂ) * u by push_cast; rfl, ofReal_pos_mul_cpow two_pos,
              show -w - 1 = (s - 1) - (ν + 1) by rw [hs, hw]; ring, cpow_sub (s - 1) (ν + 1) hu0]
            push_cast
            rw [one_pow]
            field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_cpow_mul_cexp_neg_inv hw0]
    have h4 : (4 : ℂ) ^ w = (2 : ℂ) ^ (ν + 1) * 2 ^ μ := by
      rw [← cpow_add _ _ two_ne_zero, show (4 : ℂ) = 2 ^ 2 by norm_num, sq_cpow (by norm_num)]
      congr 1; rw [hw]; ring
    have h2 : (2 : ℂ) ^ (ν + 1) ≠ 0 := by simp [cpow_eq_zero_iff]
    rw [h4]; field_simp
  rw [hL, hR] at hswap
  rw [eq_div_iff (Gamma_ne_zero_of_re_pos hs0), ← hswap]; ring

/-! ### DLMF 10.22.43 and 10.22.41 -/

/-- `∫₀^R t^μJ_ν = R^μJ_{ν+1}(R) + (ν + 1 − μ)∫₀^R t^{μ−1}J_{ν+1}`. -/
theorem integral_cpow_mul_besselJ_by_parts {μ ν : ℂ} (h : -1 < (μ + ν).re) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ μ * besselJ ν t = (R : ℂ) ^ μ * besselJ (ν + 1) R +
      (ν + 1 - μ) * ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (μ - 1) * besselJ (ν + 1) t := by
  have h1 : 0 < (μ + (ν + 1)).re := by simp at h ⊢; linarith
  have hd : ∀ t ∈ Ioo 0 R, HasDerivAt (fun t : ℝ => (t : ℂ) ^ μ * besselJ (ν + 1) t)
      ((t : ℂ) ^ μ * besselJ ν t - (ν + 1 - μ) * ((t : ℂ) ^ (μ - 1) * besselJ (ν + 1) t)) t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    refine ((hasDerivAt_cpow_ofReal μ ht.1).mul
      (hasDerivAt_besselJ_ofReal_sub (ν + 1) ht.1)).congr_deriv ?_
    rw [cpow_sub _ _ ht0, cpow_one, add_sub_cancel_right]
    field_simp
    ring
  have i1 := intervalIntegrable_cpow_mul_besselJ h hR
  have i2 := (intervalIntegrable_cpow_mul_besselJ (μ := μ - 1) (ρ := ν + 1)
    (by simp at h ⊢; linarith) hR).const_mul (ν + 1 - μ)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (continuousOn_cpow_mul_besselJ_Icc h1 R) hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, ofReal_zero,
    cpow_mul_besselJ_zero h1, sub_zero] at this
  linear_combination this

/-- `t^μf(t) → 0` when `f = O(t^{−1/2})` and `ℜμ < ½`. -/
theorem tendsto_cpow_mul_of_decay {f : ℝ → ℂ} {K : ℝ}
    (hK : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ K * t ^ (-(1 / 2) : ℝ)) {μ : ℂ} (hμ : μ.re < 1 / 2) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ μ * f t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ => K * t ^ (-(1 / 2 - μ.re))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := one_pos.trans_le ht
    rw [norm_mul, norm_cpow_ofReal_pos ht0, show -(1 / 2 - μ.re) = μ.re + -(1 / 2) by ring,
      Real.rpow_add ht0]
    calc _ ≤ t ^ μ.re * (K * t ^ (-(1 / 2) : ℝ)) := by gcongr; exact hK t ht
      _ = _ := by ring
  · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - μ.re)).const_mul K

/-- **DLMF 10.22.43**: `∫₀^∞ t^μJ_ν(t)dt = 2^μΓ(½ν + ½μ + ½)/Γ(½ν − ½μ + ½)` for
`ℜ(μ + ν) > −1`, `ℜμ < ½` (the limit of `∫₀^R`; absolutely convergent for `ℜμ < −½`,
`integrableOn_cpow_mul_besselJ`). -/
theorem dlmf_10_22_43 {μ ν : ℂ} (h : -1 < (μ + ν).re) (hμ : μ.re < 1 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ μ * besselJ ν t) atTop
      (𝓝 (2 ^ μ * Gamma (1 / 2 * ν + 1 / 2 * μ + 1 / 2) / Gamma (1 / 2 * ν - 1 / 2 * μ + 1 / 2))) := by
  obtain ⟨K, -, hK⟩ := exists_norm_besselJ_le_rpow (ν + 1)
  have h' : -1 < ((μ - 1) + (ν + 1)).re := by simp at h ⊢; linarith
  have hμ' : (μ - 1).re < -(1 / 2) := by simp; linarith
  have h1 := tendsto_cpow_mul_of_decay hK hμ
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_cpow_mul_besselJ h' hμ')
    tendsto_id
  rw [integral_cpow_mul_besselJ_strip h' hμ'] at h2
  have h3 := h1.add (h2.const_mul (ν + 1 - μ))
  have hval : 0 + (ν + 1 - μ) * (2 ^ (μ - 1) * Gamma ((ν + 1 + (μ - 1) + 1) / 2) /
      Gamma ((ν + 1 - (μ - 1) + 1) / 2)) =
      2 ^ μ * Gamma (1 / 2 * ν + 1 / 2 * μ + 1 / 2) / Gamma (1 / 2 * ν - 1 / 2 * μ + 1 / 2) := by
    have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 2 * ν - 1 / 2 * μ + 1 / 2)
    rw [show (ν + 1 + (μ - 1) + 1) / 2 = 1 / 2 * ν + 1 / 2 * μ + 1 / 2 by ring,
      show (ν + 1 - (μ - 1) + 1) / 2 = 1 / 2 * ν - 1 / 2 * μ + 1 / 2 + 1 by ring,
      cpow_sub _ _ two_ne_zero, cpow_one, div_eq_mul_inv (2 ^ μ * _), hG]
    ring
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact (integral_cpow_mul_besselJ_by_parts h hR).symm

/-- **DLMF 10.22.41**: `∫₀^∞ J_ν(t)dt = 1` for `ℜν > −1`. -/
theorem dlmf_10_22_41 {ν : ℂ} (hν : -1 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ ν t) atTop (𝓝 1) := by
  have h := dlmf_10_22_43 (μ := 0) (ν := ν) (by simpa using hν) (by norm_num)
  have hG : Gamma (1 / 2 * ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [show 1 / 2 * ν + 1 / 2 = ((1 / 2 : ℝ) : ℂ) * (ν + 1) by push_cast; ring, re_ofReal_mul]
    simp; linarith)
  simp only [cpow_zero, one_mul, mul_zero, add_zero, sub_zero, div_self hG] at h
  exact h

/-! ### DLMF 10.22.45 -/

/-- `1 − J₀(t) = t²·g(t)` with `g` continuous. -/
theorem one_sub_besselJ_zero_eq (t : ℝ) : 1 - besselJ 0 (t : ℂ) =
    (t : ℂ) ^ 2 * (1 / 2 * pseries (pshift oneSubJ0Coeff) (1 / 4 * (t : ℂ) ^ 2)) := by
  by_cases ht : t = 0
  · subst ht; simp [besselJ_zero_zero]
  · have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    have h := qser1_oneSubJ0Coeff h0
    rw [eq_div_iff h0, qser1] at h
    rw [← h]; ring

/-- `‖1 − J₀(t)‖ ≤ Ct²` on `[0, x]`. -/
theorem exists_norm_one_sub_besselJ_zero_le (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc (0 : ℝ) x, ‖1 - besselJ 0 (t : ℂ)‖ ≤ C * t ^ 2 := by
  have hc : Continuous fun t : ℝ =>
      1 / 2 * pseries (pshift oneSubJ0Coeff) (1 / 4 * (t : ℂ) ^ 2) := by
    have h : Continuous (pseries (pshift oneSubJ0Coeff)) := continuous_iff_continuousAt.2 fun u =>
      (oneSubJ0Coeff_entire.shift.hasDerivAt u).continuousAt
    exact continuous_const.mul (h.comp (by fun_prop))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [one_sub_besselJ_zero_eq, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  gcongr
  exact (hC t ht).trans (le_max_left _ _)

/-- `t^c(1 − J₀(t))` is integrable on `[0, x]` for `ℜc > −3`. -/
theorem integrableOn_cpow_mul_one_sub_besselJ_zero {c : ℂ} (hc : -3 < c.re) (x : ℝ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ c * (1 - besselJ 0 t)) (Ioc 0 x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Ioc_eq_empty (not_lt.2 hx)]; exact integrableOn_empty
  obtain ⟨C, hC0, hC⟩ := exists_norm_one_sub_besselJ_zero_le x
  have hg : IntegrableOn (fun t : ℝ => C * t ^ (c.re + 2)) (Ioc 0 x) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  refine Integrable.mono' hg (ContinuousOn.aestronglyMeasurable (fun t ht =>
    ((hasDerivAt_cpow_ofReal c ht.1).continuousAt.mul (continuousAt_const.sub
      (continuousAt_besselJ_ofReal 0 ht.1))).continuousWithinAt) measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 := ht.1
  rw [norm_mul, norm_cpow_ofReal_pos ht.1, Real.rpow_add ht.1, Real.rpow_two]
  calc _ ≤ t ^ c.re * (C * t ^ 2) := by gcongr; exact hC t ⟨ht.1.le, ht.2⟩
    _ = _ := by ring

theorem integrableOn_one_sub_besselJ_zero {μ : ℂ} (h1 : 1 < μ.re) (h3 : μ.re < 3) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-μ) * (1 - besselJ 0 t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (integrableOn_cpow_mul_one_sub_besselJ_zero (by simp; linarith) 1).union ?_
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow 0
  have hg : IntegrableOn (fun t : ℝ => (1 + K) * t ^ (-μ.re)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine Integrable.mono' hg (ContinuousOn.aestronglyMeasurable (fun t ht =>
    ((hasDerivAt_cpow_ofReal (-μ) (one_pos.trans ht)).continuousAt.mul (continuousAt_const.sub
      (continuousAt_besselJ_ofReal 0 (one_pos.trans ht)))).continuousWithinAt)
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := one_pos.trans ht
  rw [norm_mul, norm_cpow_ofReal_pos ht0, neg_re, mul_comm]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  have h4 := hK t (le_of_lt ht)
  have h5 : t ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) (by norm_num)
  nlinarith

/-- **DLMF 10.22.45**: `∫₀^∞ (1 − J₀(t))t^{−μ}dt = −π sec(½μπ)/(2^μΓ²(½μ + ½))`, `1 < ℜμ < 3`
(absolutely convergent, `integrableOn_one_sub_besselJ_zero`). -/
theorem dlmf_10_22_45 {μ : ℂ} (h1 : 1 < μ.re) (h3 : μ.re < 3) :
    ∫ t in Ioi (0 : ℝ), (1 - besselJ 0 t) / (t : ℂ) ^ μ =
      -(π / Complex.cos (1 / 2 * μ * π)) / (2 ^ μ * Gamma (1 / 2 * μ + 1 / 2) ^ 2) := by
  have hμ1 : 1 - μ ≠ 0 := by
    intro e; have := congrArg re e; simp at this; linarith
  have hcongr : ∫ t in Ioi (0 : ℝ), (1 - besselJ 0 t) / (t : ℂ) ^ μ =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-μ) * (1 - besselJ 0 t) := by
    congr 1; funext t; rw [cpow_neg]; ring
  have hlimI := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_one_sub_besselJ_zero h1 h3) tendsto_id
  have hlimJ := dlmf_10_22_43 (μ := 1 - μ) (ν := 1) (by simp; linarith) (by simp; linarith)
  -- by parts on `(0, R)`
  have hparts : ∀ R : ℝ, 0 < R → ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-μ) * (1 - besselJ 0 t) =
      (R : ℂ) ^ (1 - μ) * (1 - besselJ 0 R) / (1 - μ) -
        1 / (1 - μ) * ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (1 - μ) * besselJ 1 t := by
    intro R hR
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt
        (fun t : ℝ => (t : ℂ) ^ (1 - μ) * (1 - besselJ 0 t) / (1 - μ))
        ((t : ℂ) ^ (-μ) * (1 - besselJ 0 t) + 1 / (1 - μ) * ((t : ℂ) ^ (1 - μ) * besselJ 1 t)) t := by
      intro t ht
      have hJ : HasDerivAt (fun t : ℝ => 1 - besselJ 0 (t : ℂ)) (besselJ 1 t) t := by
        refine ((hasDerivAt_besselJ_ofReal_sub 0 ht).const_sub 1).congr_deriv ?_
        have := dlmf_10_4_1_J 1 (t : ℂ)
        rw [show (0 : ℂ) - 1 = -((1 : ℤ) : ℂ) by norm_num, this]; simp
      refine (((hasDerivAt_cpow_ofReal (1 - μ) ht).mul hJ).div_const (1 - μ)).congr_deriv ?_
      rw [show 1 - μ - 1 = -μ by ring]
      field_simp
    have i1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-μ) * (1 - besselJ 0 t)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        (integrableOn_cpow_mul_one_sub_besselJ_zero (by simp; linarith) R)
    have i2 := (intervalIntegrable_cpow_mul_besselJ (μ := 1 - μ) (ρ := 1)
      (by simp; linarith) hR.le).const_mul (1 / (1 - μ))
    have t0 : Tendsto (fun t : ℝ => (t : ℂ) ^ (1 - μ) * (1 - besselJ 0 t) / (1 - μ))
        (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C, hC0, hC⟩ := exists_norm_one_sub_besselJ_zero_le 1
      have : Tendsto (fun t : ℝ => (t : ℂ) ^ (1 - μ) * (1 - besselJ 0 t)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun t : ℝ => C * t ^ (3 - μ.re)) ?_ ?_
        · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
          have ht0 := ht.1
          rw [norm_mul, norm_cpow_ofReal_pos ht.1,
            show 3 - μ.re = (1 - μ).re + 2 by simp; ring, Real.rpow_add ht.1, Real.rpow_two]
          calc _ ≤ t ^ (1 - μ).re * (C * t ^ 2) := by gcongr; exact hC t ⟨ht.1.le, ht.2⟩
            _ = _ := by ring
        · have h0 : Tendsto (fun t : ℝ => C * t ^ (3 - μ.re)) (𝓝 0) (𝓝 (C * 0 ^ (3 - μ.re))) :=
            ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).tendsto 0).const_mul C
          rw [Real.zero_rpow (by linarith), mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
      simpa using this.div_const (1 - μ)
    have tR := (hd R hR).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR
      (fun t ht => hd t ht.1) (i1.add i2) t0 tR
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, sub_zero] at this
    linear_combination this
  -- the boundary term
  have hbd : Tendsto (fun R : ℝ => (R : ℂ) ^ (1 - μ) * (1 - besselJ 0 R) / (1 - μ)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun R : ℝ => (R : ℂ) ^ (1 - μ)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2
        ((tendsto_rpow_neg_atTop (by linarith : 0 < μ.re - 1)).congr' ?_)
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [norm_cpow_ofReal_pos ht]; congr 1; simp
    have a2 := (a1.mul ((tendsto_besselJ_ofReal_atTop 0).const_sub 1)).div_const (1 - μ)
    simpa using a2
  have hlim2 := hbd.sub (hlimJ.const_mul (1 / (1 - μ)))
  have heq := tendsto_nhds_unique hlimI (hlim2.congr' (by
    filter_upwards [eventually_gt_atTop 0] with R hR using (hparts R hR).symm))
  rw [hcongr, heq]
  -- the constant
  have hr := Complex.Gamma_mul_Gamma_one_sub (1 / 2 * μ + 1 / 2)
  rw [show 1 - (1 / 2 * μ + 1 / 2) = 1 / 2 - 1 / 2 * μ by ring,
    show (π : ℂ) * (1 / 2 * μ + 1 / 2) = 1 / 2 * μ * π + π / 2 by ring, Complex.sin_add_pi_div_two] at hr
  have hG : Gamma (1 / 2 * μ + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [show 1 / 2 * μ + 1 / 2 = ((1 / 2 : ℝ) : ℂ) * (μ + 1) by push_cast; ring, re_ofReal_mul]
    simp; linarith)
  have hG2 := Complex.Gamma_add_one (1 / 2 - 1 / 2 * μ) (by
    intro e; exact hμ1 (by linear_combination 2 * e))
  have h2 : (2 : ℂ) ^ μ ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [show (1 / 2 : ℂ) * 1 + 1 / 2 * (1 - μ) + 1 / 2 = 1 / 2 - 1 / 2 * μ + 1 by ring, hG2,
    show (1 / 2 : ℂ) * 1 - 1 / 2 * (1 - μ) + 1 / 2 = 1 / 2 * μ + 1 / 2 by ring,
    cpow_sub _ _ two_ne_zero, cpow_one, ← hr]
  field_simp
  ring

end Azurite.DLMF
