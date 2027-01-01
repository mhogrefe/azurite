/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section13AZeros

@[expose] public section

/-!
# DLMF §8.13(iii): the integral `∫₀^∞ e^{aσ − x e^σ} dσ` as a function of `a`

For `x > 0`, `Γ(a, x) = x^a ∫₀^∞ e^{aσ − x e^σ} dσ` (DLMF 8.6.7), so

`γ*(a, x) = x^{−a} − K(a, x)/Γ(a)`, `K(a, x) = ∫₀^∞ e^{aσ − x e^σ} dσ` (`gStar_eq_kM`).

* `kM j x a = ∫₀^∞ σʲ e^{aσ − x e^σ} dσ`, `integrableOn_kM`, `kM_pos`;
* `hasDerivAt_kM`: `∂ₐ kM j = kM (j + 1)` (differentiation under the integral sign);
* **`kM_two_le`**: `kM 2 ≤ 7 kM 0` for `a ≤ −1`: the curvature of `ln K` in `a` is at most `7`;
* `continuous_rG`, `continuous_gStar_param` (`x > 0`).
-/

open Complex Finset Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Integrability -/

/-- `e^{−y} ≤ N!/yᴺ`. -/
theorem exp_neg_le_factorial_div {y : ℝ} (hy : 0 < y) (N : ℕ) :
    Real.exp (-y) ≤ N ! / y ^ N := by
  have h := Real.pow_div_factorial_le_exp y hy.le N
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- `σᵖ e^{bσ − x e^σ}` is integrable on `(0, ∞)` for `x > 0`. -/
theorem integrableOn_kM_integrand (p : ℕ) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun σ : ℝ => σ ^ p * Real.exp (b * σ - x * Real.exp σ)) (Ioi 0) := by
  set N : ℕ := ⌈b⌉₊ + 1 with hN
  have hbN : b + 1 ≤ N := by
    have := Nat.le_ceil b
    rw [hN]; push_cast; linarith
  have hG := Real.GammaIntegral_convergent (s := (p : ℝ) + 1) (by positivity)
  refine Integrable.mono' (hG.const_mul ((N ! : ℝ) / x ^ N)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
  have hσ0 : (0 : ℝ) < σ := hσ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_sub_cancel_right, Real.rpow_natCast]
  have h1 := exp_neg_le_factorial_div (mul_pos hx (Real.exp_pos σ)) N
  have h2 : Real.exp (b * σ) * ((N ! : ℝ) / (x * Real.exp σ) ^ N) ≤
      (N ! : ℝ) / x ^ N * Real.exp (-σ) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    have h3 : Real.exp (b * σ) / Real.exp (N * σ) ≤ Real.exp (-σ) := by
      rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (b * σ) * ((N ! : ℝ) / (x ^ N * Real.exp (N * σ)))
        = (N ! : ℝ) / x ^ N * (Real.exp (b * σ) / Real.exp (N * σ)) := by
          field_simp
      _ ≤ _ := by gcongr
  calc σ ^ p * Real.exp (b * σ - x * Real.exp σ)
      = σ ^ p * (Real.exp (b * σ) * Real.exp (-(x * Real.exp σ))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ σ ^ p * (Real.exp (b * σ) * ((N ! : ℝ) / (x * Real.exp σ) ^ N)) := by gcongr
    _ ≤ σ ^ p * ((N ! : ℝ) / x ^ N * Real.exp (-σ)) := by gcongr
    _ = (N ! : ℝ) / x ^ N * (Real.exp (-σ) * σ ^ p) := by ring

/-- `kM j x a = ∫₀^∞ σʲ e^{aσ − x e^σ} dσ`. -/
noncomputable def kM (j : ℕ) (x a : ℝ) : ℝ :=
  ∫ σ in Ioi (0 : ℝ), σ ^ j * Real.exp (a * σ - x * Real.exp σ)

theorem hasDerivAt_kM (j : ℕ) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (kM j x) (kM (j + 1) x a) a := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun a σ => σ ^ j * Real.exp (a * σ - x * Real.exp σ))
    (F' := fun a σ => σ ^ (j + 1) * Real.exp (a * σ - x * Real.exp σ))
    (bound := fun σ => σ ^ (j + 1) * Real.exp ((a + 1) * σ - x * Real.exp σ))
    (x₀ := a) (s := Metric.ball a 1) (Metric.ball_mem_nhds a one_pos)
    (Eventually.of_forall fun b => by fun_prop)
    (integrableOn_kM_integrand j a hx) (by fun_prop)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ b hb
      have hσ0 : (0 : ℝ) < σ := hσ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hb' : b < a + 1 := by
        have := (Metric.mem_ball.mp hb); rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      gcongr)
    (integrableOn_kM_integrand (j + 1) (a + 1) hx)
    (by
      filter_upwards with σ b _
      have := ((hasDerivAt_id b).mul_const σ).sub_const (x * Real.exp σ)
      have h2 := (this.exp).const_mul (σ ^ j)
      refine h2.congr_deriv ?_
      simp only [id, one_mul]
      ring)
  exact h.2

theorem continuous_kM (j : ℕ) {x : ℝ} (hx : 0 < x) : Continuous (kM j x) :=
  continuous_iff_continuousAt.mpr fun a => (hasDerivAt_kM j hx a).continuousAt

/-! ### Splitting at `σ = 1` -/

theorem kM_split (j : ℕ) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    kM j x a = (∫ σ in Ioc (0 : ℝ) 1, σ ^ j * Real.exp (a * σ - x * Real.exp σ)) +
      ∫ σ in Ioi (1 : ℝ), σ ^ j * Real.exp (a * σ - x * Real.exp σ) := by
  rw [kM, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hI := integrableOn_kM_integrand j a hx
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Set.Ioi_subset_Ioi zero_le_one))

/-- On `(0, 1]` the integrand of `kM 0` is at least `e^{a − x e}` (`a ≤ 0`). -/
theorem kM_zero_ge {x a : ℝ} (hx : 0 < x) (ha : a ≤ 0) :
    Real.exp (a - x * Real.exp 1) ≤ kM 0 x a := by
  have hI := integrableOn_kM_integrand 0 a hx
  rw [kM_split 0 hx a]
  have h2 : 0 ≤ ∫ σ in Ioi (1 : ℝ), σ ^ 0 * Real.exp (a * σ - x * Real.exp σ) :=
    setIntegral_nonneg measurableSet_Ioi fun σ _ => by positivity
  have h1 : Real.exp (a - x * Real.exp 1) ≤
      ∫ σ in Ioc (0 : ℝ) 1, σ ^ 0 * Real.exp (a * σ - x * Real.exp σ) := by
    have hc : ∫ σ in Ioc (0 : ℝ) 1, Real.exp (a - x * Real.exp 1) =
        Real.exp (a - x * Real.exp 1) := by simp
    rw [← hc]
    refine setIntegral_mono_on (by simp) (hI.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun σ hσ => ?_
    rw [pow_zero, one_mul]
    refine Real.exp_le_exp.mpr ?_
    have h3 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.mpr hσ.2
    have h4 : a ≤ a * σ := by nlinarith [hσ.1, hσ.2]
    nlinarith
  linarith

/-- `∫₀^∞ σ² e^{−σ} dσ = 2`. -/
theorem integral_sq_mul_exp_neg : ∫ σ in Ioi (0 : ℝ), σ ^ 2 * Real.exp (-σ) = 2 := by
  have h := Real.Gamma_eq_integral (s := 3) (by norm_num)
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] at h
  norm_num at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  ring

/-- **The curvature bound**: `kM 2 ≤ 7 kM 0` for `a ≤ −1`. -/
theorem kM_two_le {x a : ℝ} (hx : 0 < x) (ha : a ≤ -1) : kM 2 x a ≤ 7 * kM 0 x a := by
  have hI0 := integrableOn_kM_integrand 0 a hx
  have hI2 := integrableOn_kM_integrand 2 a hx
  have hlow := kM_zero_ge hx (by linarith : a ≤ 0)
  -- on `(0, 1]`
  have h1 : ∫ σ in Ioc (0 : ℝ) 1, σ ^ 2 * Real.exp (a * σ - x * Real.exp σ) ≤
      ∫ σ in Ioc (0 : ℝ) 1, σ ^ 0 * Real.exp (a * σ - x * Real.exp σ) := by
    refine setIntegral_mono_on (hI2.mono_set Ioc_subset_Ioi_self)
      (hI0.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun σ hσ => ?_
    have : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
    rw [pow_zero]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have h1' : ∫ σ in Ioc (0 : ℝ) 1, σ ^ 0 * Real.exp (a * σ - x * Real.exp σ) ≤ kM 0 x a := by
    rw [kM_split 0 hx a]
    have : 0 ≤ ∫ σ in Ioi (1 : ℝ), σ ^ 0 * Real.exp (a * σ - x * Real.exp σ) :=
      setIntegral_nonneg measurableSet_Ioi fun σ _ => by positivity
    linarith
  -- on `(1, ∞)`
  set c := Real.exp (a + 1 - x * Real.exp 1) with hc
  have hG : IntegrableOn (fun σ : ℝ => σ ^ 2 * Real.exp (-σ)) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := 3) (by norm_num)
    refine this.congr_fun (fun σ hσ => ?_) measurableSet_Ioi
    have hσ0 : (0 : ℝ) < σ := hσ
    simp only
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have h2 : ∫ σ in Ioi (1 : ℝ), σ ^ 2 * Real.exp (a * σ - x * Real.exp σ) ≤ c * 2 := by
    have hle : ∫ σ in Ioi (1 : ℝ), σ ^ 2 * Real.exp (a * σ - x * Real.exp σ) ≤
        ∫ σ in Ioi (1 : ℝ), c * (σ ^ 2 * Real.exp (-σ)) := by
      refine setIntegral_mono_on (hI2.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        ((hG.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul c) measurableSet_Ioi
        fun σ hσ => ?_
      have hσ1 : (1 : ℝ) < σ := hσ
      rw [hc, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h3 : Real.exp 1 ≤ Real.exp σ := Real.exp_le_exp.mpr hσ1.le
      have h4 : (a + 1) * σ ≤ a + 1 := by nlinarith
      nlinarith
    refine hle.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_sq_mul_exp_neg]
    exact setIntegral_mono_set hG
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ; positivity)
      (Set.Ioi_subset_Ioi zero_le_one).eventuallySubset
  -- `c ≤ e · kM 0`
  have h3 : c * 2 ≤ 6 * kM 0 x a := by
    have he := Real.exp_one_lt_d9
    have hc' : c = Real.exp 1 * Real.exp (a - x * Real.exp 1) := by
      rw [hc, ← Real.exp_add]; ring_nf
    rw [hc']
    have : 0 ≤ Real.exp (a - x * Real.exp 1) := (Real.exp_pos _).le
    nlinarith
  rw [kM_split 2 hx a]
  linarith

theorem kM_pos (j : ℕ) {x : ℝ} (hx : 0 < x) (a : ℝ) : 0 < kM j x a := by
  rw [kM_split j hx a]
  have h2 : 0 ≤ ∫ σ in Ioi (1 : ℝ), σ ^ j * Real.exp (a * σ - x * Real.exp σ) :=
    setIntegral_nonneg measurableSet_Ioi fun σ hσ => by
      have : (0 : ℝ) ≤ σ := by have : (1 : ℝ) < σ := hσ; linarith
      positivity
  have h1 : 0 < ∫ σ in Ioc (0 : ℝ) 1, σ ^ j * Real.exp (a * σ - x * Real.exp σ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun σ hσ => ?_) one_pos
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · have : 0 < σ := hσ.1
      positivity
  linarith

/-! ### `γ*` in terms of `K` -/

theorem continuous_rG : Continuous rG := by
  have h : rG = fun s : ℝ => ((Gamma (s : ℂ))⁻¹).re := by
    funext s
    rw [← ofReal_rG, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)

/-- **`γ*(a, x) = x^{−a} − K(a, x)/Γ(a)`** for `x > 0`. -/
theorem gStar_eq_kM (a : ℝ) {x : ℝ} (hx : 0 < x) : gStar a x = x ^ (-a) - rG a * kM 0 x a := by
  apply Complex.ofReal_injective
  rw [gStar_eq_incGammaStarCont a hx, incGammaStarCont, dlmf_8_6_7 (a : ℂ) (by simpa using hx)]
  have hint : ∫ σ in Ioi (0 : ℝ), cexp ((a : ℂ) * σ - (x : ℂ) * Real.exp σ) =
      ((kM 0 x a : ℝ) : ℂ) := by
    rw [kM, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    simp only [pow_zero, one_mul]
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have hc : (x : ℂ) ^ (-(a : ℂ)) = ((x ^ (-a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; rfl
  have hc2 : (x : ℂ) ^ (a : ℂ) = ((x ^ a : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]
  have hxa : x ^ (-a) * x ^ a = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  rw [hint, hc, hc2, ← ofReal_rG]
  push_cast
  linear_combination (-(((rG a : ℝ) : ℂ) * ((kM 0 x a : ℝ) : ℂ))) *
    (by exact_mod_cast hxa : ((x ^ (-a) : ℝ) : ℂ) * ((x ^ a : ℝ) : ℂ) = 1)

/-- `γ*(·, x)` is continuous in `a` for `x > 0`. -/
theorem continuous_gStar_param {x : ℝ} (hx : 0 < x) : Continuous fun a => gStar a x := by
  have h : (fun a => gStar a x) = fun a => x ^ (-a) - rG a * kM 0 x a :=
    funext fun a => gStar_eq_kM a hx
  rw [h]
  exact (continuous_const.rpow continuous_neg fun _ => Or.inl hx.ne').sub
    (continuous_rG.mul (continuous_kM 0 hx))

end Azurite.DLMF
