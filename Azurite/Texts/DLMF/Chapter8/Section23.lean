/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Asymp
public import Azurite.Texts.DLMF.Chapter8.Section17
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Beta

@[expose] public section

/-!
# DLMF §8.23: Statistical applications

§8.23 has no equations; its statements are made precise here with Mathlib's distributions.

* "`P(a, x)` and `Q(a, x)` are the probability integrals of the gamma distribution":
  `cdf_gammaMeasure` (`P(a, rx)`, rate `r`), `dlmf_8_23_gamma` (as `P`, `Q`).
* "Particular forms are the chi-square distribution functions": `chiSquaredPDFReal` (the density
  `x^{ν/2−1}e^{−x/2}/(2^{ν/2}Γ(ν/2))`) is the gamma density with shape `ν/2`, rate `1/2`
  (`chiSquaredPDFReal_eq`), so the distribution function is `P(ν/2, x/2)` (`dlmf_8_23_chiSquared`).
* "`I_x(a, b)` plays a similar role for the beta distribution": `dlmf_8_23_beta`.
* "The Erlang loss function can be expressed in terms of the reciprocal of `Q(a, x)`":
  `erlangB n ρ = (ρⁿ/n!)/∑_{k≤n} ρᵏ/k!` (`erlangB`), and
  `erlangB n ρ = ρⁿe^{−ρ}/(n! Q(n + 1, ρ))` (`dlmf_8_23_erlang`).
-/

open Complex Filter Topology Set MeasureTheory ProbabilityTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `∫_0^x t^{a−1}e^{−rt} dt = r^{−a} γ(a, rx)`, `r > 0`, `x ≥ 0`. -/
theorem integral_rpow_mul_exp_neg_mul_eq {a r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-(r * t)) =
      r ^ (-a) * incGammaLowerR a (r * x) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ => u ^ (a - 1) * Real.exp (-u)) (c := r) hr.ne' (a := 0) (b := x)
  simp only [mul_zero] at hsub
  have e : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-(r * t)) =
      r ^ (1 - a) * ∫ t in (0 : ℝ)..x, (r * t) ^ (a - 1) * Real.exp (-(r * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    rw [Real.mul_rpow hr.le ht.1, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr]
    simp
  rw [e, hsub, incGammaLowerR, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
  ring_nf

/-- The density vanishes off a set where the integrand is the given formula. -/
theorem setIntegral_Iic_eq_Ioo {f g : ℝ → ℝ} {x : ℝ} (hf0 : ∀ t < 0, f t = 0)
    (hfg : ∀ t ∈ Ioo 0 x, f t = g t) :
    ∫ t in Iic x, f t = ∫ t in Ioo 0 x, g t := by
  have hnull : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 ∧ t ≠ x := by
    have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
      rw [ae_iff]; simp
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [h0, h1] with t h0 h1 using ⟨h0, h1⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hfg]
  have hsub : Ioo (0 : ℝ) x ⊆ Iic x := fun t ht => le_of_lt ht.2
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := f)
    measurableSet_Iic.nullMeasurableSet hsub ?_)
  filter_upwards [hnull] with t ht hmem
  have htx' : t ≤ x := hmem.1
  have hnot : t ∉ Ioo 0 x := hmem.2
  rcases lt_trichotomy t 0 with h | h | h
  · exact hf0 t h
  · exact absurd h ht.1
  · exact absurd ⟨h, lt_of_le_of_ne htx' ht.2⟩ hnot

/-! ### The gamma distribution -/

/-- The distribution function of the gamma distribution with shape `a`, rate `r`:
`F(x) = γ(a, rx)/Γ(a) = P(a, rx)`, `x ≥ 0`. -/
theorem cdf_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    cdf (gammaMeasure a r) x = incGammaLowerR a (r * x) / Real.Gamma a := by
  rw [cdf_gammaMeasure_eq_integral ha hr,
    setIntegral_Iic_eq_Ioo (g := fun t => r ^ a / Real.Gamma a * (t ^ (a - 1) *
      Real.exp (-(r * t)))) (fun t ht => by simp [gammaPDFReal, not_le.2 ht])
      (fun t ht => by simp [gammaPDFReal, ht.1.le]; ring),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_const_mul, integral_rpow_mul_exp_neg_mul_eq hr hx]
  have h1 : r ^ a * r ^ (-a) = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  calc r ^ a / Real.Gamma a * (r ^ (-a) * incGammaLowerR a (r * x))
      = r ^ a * r ^ (-a) * incGammaLowerR a (r * x) / Real.Gamma a := by ring
    _ = _ := by rw [h1, one_mul]

/-- **§8.23**: `P(a, x)` and `Q(a, x)` are the probability integrals of the gamma distribution:
`F(x) = P(a, rx)`, `1 − F(x) = Q(a, rx)` (shape `a`, rate `r`, `x > 0`). -/
theorem dlmf_8_23_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (cdf (gammaMeasure a r) x : ℂ) = incGammaP a ((r * x : ℝ) : ℂ) ∧
      ((1 - cdf (gammaMeasure a r) x : ℝ) : ℂ) = incGammaQ a ((r * x : ℝ) : ℂ) := by
  have hrx : 0 < r * x := mul_pos hr hx
  have hP : (cdf (gammaMeasure a r) x : ℂ) = incGammaP a ((r * x : ℝ) : ℂ) := by
    rw [cdf_gammaMeasure ha hr hx.le, incGammaP, incGammaLower_ofReal a hrx, Complex.Gamma_ofReal,
      ofReal_div]
  refine ⟨hP, ?_⟩
  have h := dlmf_8_2_5 (a := (a : ℂ)) (by simpa using ha) (z := ((r * x : ℝ) : ℂ))
    (ofReal_mem_slitPlane.2 hrx)
  rw [ofReal_sub, ofReal_one, hP]
  linear_combination -h

/-! ### The chi-square distribution -/

/-- The density of the chi-square distribution with `ν` degrees of freedom:
`x^{ν/2−1}e^{−x/2}/(2^{ν/2}Γ(ν/2))` for `x ≥ 0`. -/
noncomputable def chiSquaredPDFReal (ν x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (ν / 2 - 1) * Real.exp (-(x / 2)) / (2 ^ (ν / 2) * Real.Gamma (ν / 2)) else 0

/-- The chi-square density is the gamma density with shape `ν/2` and rate `1/2`. -/
theorem chiSquaredPDFReal_eq (ν x : ℝ) : chiSquaredPDFReal ν x = gammaPDFReal (ν / 2) (1 / 2) x := by
  unfold chiSquaredPDFReal gammaPDFReal
  split_ifs
  · rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
    field_simp
  · rfl

/-- **§8.23**: the chi-square distribution function is `P(ν/2, x/2)`:
`∫_{−∞}^x` of the chi-square density `= P(ν/2, x/2)`, `ν > 0`, `x > 0`. -/
theorem dlmf_8_23_chiSquared {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    ((∫ t in Iic x, chiSquaredPDFReal ν t : ℝ) : ℂ) = incGammaP (ν / 2) ((x / 2 : ℝ) : ℂ) := by
  have h := (dlmf_8_23_gamma (a := ν / 2) (r := 1 / 2) (by positivity) (by norm_num) hx).1
  rw [cdf_gammaMeasure_eq_integral (by positivity) (by norm_num)] at h
  simp only [chiSquaredPDFReal_eq]
  rw [h]
  push_cast
  ring_nf

/-! ### The beta distribution -/

theorem betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) : 0 ≤ betaPDFReal α β x := by
  unfold betaPDFReal
  split_ifs with h
  · have := beta_pos hα hβ
    have h1 := Real.rpow_nonneg h.1.le (α - 1)
    have h2 := Real.rpow_nonneg (sub_nonneg.2 h.2.le) (β - 1)
    positivity
  · exact le_rfl

theorem cdf_betaMeasure_eq_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (betaMeasure α β) x = ∫ t in Iic x, betaPDFReal α β t := by
  have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_real, betaMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic]
  refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
  · exact ae_of_all _ fun t => betaPDFReal_nonneg hα hβ t
  · exact (measurable_betaPDFReal α β).aestronglyMeasurable

/-- **§8.23**: `I_x(a, b)` is the distribution function of the beta distribution, `0 ≤ x ≤ 1`. -/
theorem dlmf_8_23_beta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cdf (betaMeasure α β) x = regIncBeta α β x := by
  rw [cdf_betaMeasure_eq_integral hα hβ,
    setIntegral_Iic_eq_Ioo (g := fun t => 1 / beta α β * (t ^ (α - 1) * (1 - t) ^ (β - 1)))
      (fun t ht => by simp [betaPDFReal, not_lt.2 ht.le])
      (fun t ht => by
        simp [betaPDFReal, ht.1, lt_of_lt_of_le ht.2 hx1]; ring),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx0,
    intervalIntegral.integral_const_mul, regIncBeta, incBeta, betaR, beta]
  ring

/-! ### The Erlang loss function -/

/-- Erlang's loss function `B(n, ρ) = (ρⁿ/n!)/∑_{k=0}^n ρᵏ/k!`. -/
noncomputable def erlangB (n : ℕ) (ρ : ℝ) : ℝ :=
  ρ ^ n / n ! / ∑ k ∈ Finset.range (n + 1), ρ ^ k / k !

/-- **§8.23**: the Erlang loss function in terms of the reciprocal of `Q`:
`B(n, ρ) = ρⁿe^{−ρ}/(n! Q(n + 1, ρ))`, `ρ ≥ 0`. -/
theorem dlmf_8_23_erlang (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (erlangB n ρ : ℂ) = (ρ : ℂ) ^ n * cexp (-(ρ : ℂ)) / (n ! * incGammaQ ((n : ℂ) + 1) ρ) := by
  have hS : (0 : ℝ) < ∑ k ∈ Finset.range (n + 1), ρ ^ k / k ! :=
    Finset.sum_pos' (fun k _ => by positivity) ⟨0, by simp, by simp⟩
  have hS' : (expPartialSum n ρ : ℂ) = ((∑ k ∈ Finset.range (n + 1), ρ ^ k / k ! : ℝ) : ℂ) := by
    rw [expPartialSum]; push_cast; rfl
  have hE : cexp (-(ρ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hS0 : ((∑ k ∈ Finset.range (n + 1), ρ ^ k / k ! : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 hS.ne'
  rw [dlmf_8_4_10, hS', erlangB]
  push_cast
  field_simp

end Azurite.DLMF
