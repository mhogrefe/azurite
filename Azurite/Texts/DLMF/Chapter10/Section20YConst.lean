/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20YAsymp
public import Azurite.Texts.DLMF.Chapter10.Section20YBi
public import Azurite.Texts.DLMF.Chapter10.Section20JConst

@[expose] public section

/-!
# `Y_ν(νz)`: DLMF 10.20.5

The Bi-type `§2.8` solution `W₂` (error integrated from `ζ = −∞`, `dlmf_2_8_23_lower`) satisfies
`(−ζ)^{1/4}W₂ + π^{−1/2}ν^{−1/6}sin(νξ − π/4) → 0` as `ζ → −∞`. Writing `W₂ = aW_J + bW_Y`
(`W(W_J, W_Y) = −2/π`) and comparing with `besselWJ_atBot`, `besselWY_atBot` gives `a = 0` and
`W_Y = −√2ν^{−1/3}W₂` **exactly**.
-/

open Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Generalities -/

/-- `∫_{−∞}^x f → 0` as `x → −∞` for integrable `f`. -/
theorem tendsto_setIntegral_Iic_atBot {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun x => ∫ v in Iic x, f v) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atBot) (μ := volume)
    (F := fun x v => (Iic x).indicator f v) (f := fun _ => (0 : ℝ)) (fun v => ‖f v‖)
    (Eventually.of_forall fun x => (hf.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun v => norm_indicator_le_norm_self f v)
    hf.norm
    (ae_of_all _ fun v => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_lt_atBot v] with x hx
      rw [indicator_of_notMem (by simpa using hx)]))
  simp only [integral_zero] at h
  refine h.congr fun x => ?_
  rw [integral_indicator measurableSet_Iic]

/-- A solution of `w″ = Pw` (`P` continuous) with `w(x₀) = w′(x₀) = 0` vanishes. -/
theorem ode_zero {P w w' : ℝ → ℝ} (hP : Continuous P) (h : ∀ x, HasDerivAt w (w' x) x)
    (h' : ∀ x, HasDerivAt w' (P x * w x) x) {x₀ : ℝ} (h0 : w x₀ = 0) (h1 : w' x₀ = 0) (x : ℝ) :
    w x = 0 := by
  rcases le_total x₀ x with hx | hx
  · obtain ⟨K, hK⟩ := (isCompact_Icc (a := x₀) (b := x)).exists_bound_of_continuousOn
      hP.continuousOn
    exact ode2_eq_zero_Icc (fun t ht => by simpa using hK t ht) (fun t _ => h t)
      (fun t _ => h' t) h0 h1 x ⟨hx, le_rfl⟩
  · obtain ⟨K, hK⟩ := (isCompact_Icc (a := -x₀) (b := -x)).exists_bound_of_continuousOn
      (hP.comp continuous_neg).continuousOn
    have := ode2_eq_zero_Icc (W := fun s => P (-s)) (w := fun s => w (-s))
      (w' := fun s => -w' (-s)) (fun t ht => by simpa using hK t ht)
      (fun s _ => ((h (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
      (fun s _ => ((h' (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring))
      (by simpa using h0) (by simp [h1]) (-x) ⟨by linarith, le_rfl⟩
    simpa using this

/-- Two solutions with nonzero Wronskian span the solutions. -/
theorem ode_span {P w₁ w₁' w₂ w₂' w w' : ℝ → ℝ} (hP : Continuous P)
    (h₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (h₁' : ∀ x, HasDerivAt w₁' (P x * w₁ x) x)
    (h₂ : ∀ x, HasDerivAt w₂ (w₂' x) x) (h₂' : ∀ x, HasDerivAt w₂' (P x * w₂ x) x)
    (h : ∀ x, HasDerivAt w (w' x) x) (h' : ∀ x, HasDerivAt w' (P x * w x) x) {x₀ : ℝ}
    (hW : w₁ x₀ * w₂' x₀ - w₁' x₀ * w₂ x₀ ≠ 0) :
    ∃ a b : ℝ, ∀ x, w x = a * w₁ x + b * w₂ x := by
  set W := w₁ x₀ * w₂' x₀ - w₁' x₀ * w₂ x₀
  set a := (w x₀ * w₂' x₀ - w' x₀ * w₂ x₀) / W
  set b := (w₁ x₀ * w' x₀ - w₁' x₀ * w x₀) / W
  refine ⟨a, b, fun x => ?_⟩
  have hW' : w₂' x₀ * w₁ x₀ - w₂ x₀ * w₁' x₀ ≠ 0 := by
    intro h0; apply hW; linear_combination h0
  have hD := ode_zero (w := fun t => w t - a * w₁ t - b * w₂ t)
    (w' := fun t => w' t - a * w₁' t - b * w₂' t) hP
    (fun t => ((h t).sub ((h₁ t).const_mul a)).sub ((h₂ t).const_mul b))
    (fun t => (((h' t).sub ((h₁' t).const_mul a)).sub ((h₂' t).const_mul b)).congr_deriv
      (by ring))
    (x₀ := x₀) (by simp only [a, b, W]; field_simp; ring)
    (by simp only [a, b, W]; field_simp; ring) x
  linarith

/-- A value `v ≥ φ(M)` is attained on `(−∞, M]` when `φ → ∞` at `−∞`. -/
theorem exists_eq_of_tendsto_atBot {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Tendsto φ atBot atTop)
    {M v : ℝ} (hv : φ M ≤ v) : ∃ ζ ≤ M, φ ζ = v := by
  obtain ⟨ζ₁, h₁', h₁⟩ := ((hφ.eventually (eventually_ge_atTop v)).and
    (eventually_le_atBot M)).exists
  obtain ⟨ζ, hζ, hφζ⟩ := intermediate_value_Icc' h₁ hφc.continuousOn ⟨hv, h₁'⟩
  exact ⟨ζ, hζ.2, hφζ⟩

/-- If `α cos φ + β sin φ → 0` along `φ → ∞` (continuous), then `α = β = 0`. -/
theorem trig_limit_zero {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Tendsto φ atBot atTop) {α β : ℝ}
    (h : Tendsto (fun ζ => α * Real.cos (φ ζ) + β * Real.sin (φ ζ)) atBot (𝓝 0)) :
    α = 0 ∧ β = 0 := by
  have key : ∀ c : ℝ, (∀ m : ℕ, α * Real.cos (c + 2 * π * m) + β * Real.sin (c + 2 * π * m) =
      α * Real.cos c + β * Real.sin c) →
      α * Real.cos c + β * Real.sin c = 0 := by
    intro c hc
    by_contra hne
    have hpos : 0 < |α * Real.cos c + β * Real.sin c| := abs_pos.2 hne
    obtain ⟨M, hM⟩ := eventually_atBot.1 (h.eventually (Metric.ball_mem_nhds 0 hpos))
    obtain ⟨m, hm⟩ := exists_nat_ge ((φ M - c) / (2 * π))
    have hv : φ M ≤ c + 2 * π * m := by
      rw [div_le_iff₀ (by positivity)] at hm; linarith
    obtain ⟨ζ, hζ, hφζ⟩ := exists_eq_of_tendsto_atBot hφc hφ hv
    have := hM ζ hζ
    simp only [dist_zero_right, Real.norm_eq_abs] at this
    rw [hφζ, hc m] at this
    exact lt_irrefl _ this
  have hper : ∀ c : ℝ, ∀ m : ℕ, α * Real.cos (c + 2 * π * m) + β * Real.sin (c + 2 * π * m) =
      α * Real.cos c + β * Real.sin c := fun c m => by
    rw [show 2 * π * (m : ℝ) = (m : ℕ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi]
  have h0 := key 0 (hper 0)
  have h1 := key (π / 2) (hper (π / 2))
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-! ### The Bi-type solution for Bessel's data -/

/-- **DLMF 2.8.23 for Bessel's equation in `ζ`**, with the lower-end error bound. -/
theorem bessel_W2 {n : ℕ} (hn : 1 ≤ n) :
    ∃ C C' : ℝ, ∀ u : ℝ, 1 ≤ u → ∃ W W' : ℝ → ℝ, ∀ x, HasDerivAt W (W' x) x ∧
      HasDerivAt W' ((u ^ 2 * x + unifPsiL x) * W x) x ∧
      |W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA unifAc u n x +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB unifBc u n x)| ≤
        C / u ^ (2 * n - 1) * eBi (u ^ (2 / 3 : ℝ) * x) ∧
      |W' x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) *
            (sumA (fun s => deriv (unifAc s)) u n x + u ^ (4 / 3 : ℝ) * x * sumB unifBc u n x) +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) *
            (u ^ (2 / 3 : ℝ) * sumA unifAc u n x + sumB (fun s => deriv (unifBc s)) u n x))| ≤
        C * u ^ (2 / 3 : ℝ) / u ^ (2 * n - 1) * envBiD (u ^ (2 / 3 : ℝ) * x) ∧
      |W x - (Airy.Bi (u ^ (2 / 3 : ℝ) * x) * sumA unifAc u n x +
          Airy.BiD (u ^ (2 / 3 : ℝ) * x) * sumB unifBc u n x)| ≤
        C' * (∫ v in Iic x, |unifPsiL v * unifAc (n - 1) v - deriv (deriv (unifAc (n - 1))) v| /
          Real.sqrt |v|) * eBi (u ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨C, C', hC⟩ := (caseIIData_unif n).dlmf_2_8_23_lower hn isOpen_univ ordConnected_univ
    univ_nonempty contDiff_unifPsiL.continuous.continuousOn
    ((contDiff_unifAc (n - 1)).iterate_deriv 2).continuous.continuousOn integrable_unifPsiL
    (integrable_unifG (n - 1))
  refine ⟨C, C', fun u hu => ?_⟩
  obtain ⟨W, W', h⟩ := hC u hu
  refine ⟨W, W', fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x (mem_univ x)
  rw [univ_inter] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### `W₂` as `ζ → −∞` -/

theorem tendsto_sqrt_neg_zpow {m : ℤ} (hm : m < 0) :
    Tendsto (fun ζ : ℝ => √(-ζ) ^ m) atBot (𝓝 0) := by
  have h1 : Tendsto (fun ζ : ℝ => √(-ζ)) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop
  exact (tendsto_zpow_atTop_zero hm).comp h1


section W2

variable {ν : ℝ} (hν : 1 ≤ ν)
include hν

theorem scaled_quarter {ζ : ℝ} (hζ : ζ < 0) :
    (ν ^ (2 / 3 : ℝ) * -ζ) ^ (1 / 4 : ℝ) = ν ^ (1 / 6 : ℝ) * (-ζ) ^ (1 / 4 : ℝ) := by
  have hν0 : 0 < ν := by linarith
  rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul hν0.le]; norm_num

theorem scaled_xi {ζ : ℝ} (hζ : ζ < 0) :
    2 / 3 * (ν ^ (2 / 3 : ℝ) * -ζ) ^ (3 / 2 : ℝ) = ν * unifXiN ζ := by
  have hν0 : 0 < ν := by linarith
  rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul hν0.le, unifXiN]; norm_num
  ring

theorem nu_sixth_cancel : ν ^ (-(1 / 6 : ℝ)) * ν ^ (1 / 6 : ℝ) = 1 := by
  have hν0 : 0 < ν := by linarith
  rw [← Real.rpow_add hν0]; norm_num

/-- The leading term. -/
theorem W2_lead : Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) +
    (√π)⁻¹ * ν ^ (-(1 / 6 : ℝ)) * Real.sin (ν * unifXiN ζ - π / 4)) atBot (𝓝 0) := by
  have hν0 : 0 < ν := by linarith
  have hs : Tendsto (fun ζ : ℝ => ν ^ (2 / 3 : ℝ) * -ζ) atBot atTop :=
    tendsto_neg_atBot_atTop.const_mul_atTop (by positivity)
  have h := (airyBi_neg_asymp.comp hs).const_mul ((√π)⁻¹ * ν ^ (-(1 / 6 : ℝ)))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with ζ hζ
  simp only [Function.comp_apply]
  rw [scaled_quarter hν hζ, scaled_xi hν hζ, show -(ν ^ (2 / 3 : ℝ) * -ζ) = ν ^ (2 / 3 : ℝ) * ζ by
    ring]
  have hπ : (√π)⁻¹ * √π = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hc := nu_sixth_cancel hν
  linear_combination (-ζ) ^ (1 / 4 : ℝ) * Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) *
    (ν ^ (-(1 / 6 : ℝ)) * ν ^ (1 / 6 : ℝ) * hπ + hc)

theorem W2_bi_bound {ζ : ℝ} (hζ : ζ < 0) :
    |(-ζ) ^ (1 / 4 : ℝ) * Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ)| ≤ ν ^ (-(1 / 6 : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  set s := ν ^ (2 / 3 : ℝ) * -ζ
  have hs : 0 < s := mul_pos (by positivity) (by linarith)
  have hB : |Airy.Bi (-s)| ≤ airyM (-s) := by
    rw [airyM]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Airy.Ai (-s))])
  have hM := rpow_mul_airyM_neg_le hs
  have e : -s = ν ^ (2 / 3 : ℝ) * ζ := by simp only [s]; ring
  rw [← e, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hq : (-ζ) ^ (1 / 4 : ℝ) = ν ^ (-(1 / 6 : ℝ)) * s ^ (1 / 4 : ℝ) := by
    rw [scaled_quarter hν hζ, ← mul_assoc, nu_sixth_cancel hν, one_mul]
  rw [hq]
  have h6 : 0 ≤ ν ^ (-(1 / 6 : ℝ)) := by positivity
  calc ν ^ (-(1 / 6 : ℝ)) * s ^ (1 / 4 : ℝ) * |Airy.Bi (-s)|
      ≤ ν ^ (-(1 / 6 : ℝ)) * (s ^ (1 / 4 : ℝ) * airyM (-s)) := by
        rw [mul_assoc]; gcongr
    _ ≤ ν ^ (-(1 / 6 : ℝ)) * 1 := by gcongr
    _ = _ := mul_one _

theorem W2_env_bound {ζ : ℝ} (hζ : ζ ≤ -1) :
    (-ζ) ^ (1 / 4 : ℝ) * eBi (ν ^ (2 / 3 : ℝ) * ζ) ≤ ν ^ (-(1 / 6 : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  have hζ0 : ζ < 0 := by linarith
  set s := ν ^ (2 / 3 : ℝ) * -ζ
  have hs : 0 < s := mul_pos (by positivity) (by linarith)
  have hs1 : 1 ≤ s := by
    have := Real.one_le_rpow hν (show (0 : ℝ) ≤ 2 / 3 by norm_num); nlinarith
  have e : -s = ν ^ (2 / 3 : ℝ) * ζ := by simp only [s]; ring
  rw [← e, eBi_of_le (by linarith [airyC_gt])]
  have hM := rpow_mul_airyM_neg_le hs
  have hq : (-ζ) ^ (1 / 4 : ℝ) = ν ^ (-(1 / 6 : ℝ)) * s ^ (1 / 4 : ℝ) := by
    rw [scaled_quarter hν hζ0, ← mul_assoc, nu_sixth_cancel hν, one_mul]
  rw [hq, mul_assoc]
  have h6 : 0 ≤ ν ^ (-(1 / 6 : ℝ)) := by positivity
  calc ν ^ (-(1 / 6 : ℝ)) * (s ^ (1 / 4 : ℝ) * airyM (-s)) ≤ ν ^ (-(1 / 6 : ℝ)) * 1 := by gcongr
    _ = _ := mul_one _

theorem W2_biD_bound {ζ : ℝ} (hζ : ζ ≤ -1) :
    |(-ζ) ^ (1 / 4 : ℝ) * Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ)| ≤ 2 * ν ^ (1 / 6 : ℝ) * √(-ζ) := by
  have hν0 : 0 < ν := by linarith
  have hζ0 : ζ < 0 := by linarith
  set s := ν ^ (2 / 3 : ℝ) * -ζ
  have hs1 : 1 ≤ s := by
    have := Real.one_le_rpow hν (show (0 : ℝ) ≤ 2 / 3 by norm_num); nlinarith
  have e : -s = ν ^ (2 / 3 : ℝ) * ζ := by simp only [s]; ring
  rw [← e, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hD := abs_airyBiD_neg_le hs1
  rw [scaled_quarter hν hζ0] at hD
  have hq : (-ζ) ^ (1 / 4 : ℝ) * (-ζ) ^ (1 / 4 : ℝ) = √(-ζ) := by
    rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
  calc (-ζ) ^ (1 / 4 : ℝ) * |Airy.BiD (-s)| ≤
      (-ζ) ^ (1 / 4 : ℝ) * (2 * (ν ^ (1 / 6 : ℝ) * (-ζ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg (by linarith) _)
    _ = 2 * ν ^ (1 / 6 : ℝ) * ((-ζ) ^ (1 / 4 : ℝ) * (-ζ) ^ (1 / 4 : ℝ)) := by ring
    _ = _ := by rw [hq]

theorem W2_sumA {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ζ => sumA unifAc ν n ζ - 1) atBot (𝓝 0) := by
  have hν0 : 0 < ν := by linarith
  have e : ∀ ζ, sumA unifAc ν n ζ - 1 =
      ∑ k ∈ Finset.range (n - 1), unifAc (k + 1) ζ / ν ^ (2 * (k + 1)) := by
    intro ζ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sumA, Finset.sum_range_succ', unifAc_zero]
    simp
  simp_rw [e]
  rw [show (0 : ℝ) = ∑ k ∈ Finset.range (n - 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ => ?_
  obtain ⟨C, hC⟩ := unifAc_neg_bound (Nat.succ_pos k)
  have h := ((tendsto_sqrt_neg_zpow (m := -3) (by norm_num)).const_mul C).div_const
    (ν ^ (2 * (k + 1)))
  rw [mul_zero, zero_div] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_le_atBot (-1)] with ζ hζ
  rw [norm_norm, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hν0 _)]
  exact div_le_div_of_nonneg_right (hC ζ hζ) (pow_pos hν0 _).le

theorem W2_sumB (n : ℕ) :
    Tendsto (fun ζ => √(-ζ) * sumB unifBc ν n ζ) atBot (𝓝 0) := by
  have hν0 : 0 < ν := by linarith
  simp_rw [sumB, Finset.mul_sum]
  rw [show (0 : ℝ) = ∑ k ∈ Finset.range (n - 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ => ?_
  obtain ⟨C, hC⟩ := unifBc_neg_bound k
  have hd : 0 < ν ^ (2 * k) * ν ^ (4 / 3 : ℝ) := by positivity
  have h := ((tendsto_sqrt_neg_zpow (m := -3) (by norm_num)).const_mul C).div_const
    (ν ^ (2 * k) * ν ^ (4 / 3 : ℝ))
  rw [mul_zero, zero_div] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_le_atBot (-1)] with ζ hζ
  have hs : 0 < √(-ζ) := Real.sqrt_pos.2 (by linarith)
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd, abs_of_pos hs]
  have e : √(-ζ) * (C * √(-ζ) ^ (-4 : ℤ)) = C * √(-ζ) ^ (-3 : ℤ) := by
    rw [show (-4 : ℤ) = -3 + -1 by norm_num, zpow_add₀ hs.ne', zpow_neg_one]
    field_simp
  calc √(-ζ) * (|unifBc k ζ| / (ν ^ (2 * k) * ν ^ (4 / 3 : ℝ)))
      ≤ √(-ζ) * (C * √(-ζ) ^ (-4 : ℤ) / (ν ^ (2 * k) * ν ^ (4 / 3 : ℝ))) := by
        gcongr; exact hC ζ hζ
    _ = _ := by rw [← mul_div_assoc, e]

/-- **`(−ζ)^{1/4}W₂ + π^{−1/2}ν^{−1/6}sin(νξ − π/4) → 0`.** -/
theorem W2_atBot {n : ℕ} (hn : 1 ≤ n) {W : ℝ → ℝ} {C' : ℝ}
    (hW : ∀ x, |W x - (Airy.Bi (ν ^ (2 / 3 : ℝ) * x) * sumA unifAc ν n x +
          Airy.BiD (ν ^ (2 / 3 : ℝ) * x) * sumB unifBc ν n x)| ≤
        C' * (∫ v in Iic x, |unifPsiL v * unifAc (n - 1) v - deriv (deriv (unifAc (n - 1))) v| /
          Real.sqrt |v|) * eBi (ν ^ (2 / 3 : ℝ) * x)) :
    Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * W ζ +
      (√π)⁻¹ * ν ^ (-(1 / 6 : ℝ)) * Real.sin (ν * unifXiN ζ - π / 4)) atBot (𝓝 0) := by
  set Φ := fun x => ∫ v in Iic x, |unifPsiL v * unifAc (n - 1) v -
    deriv (deriv (unifAc (n - 1))) v| / Real.sqrt |v|
  have hΦ : Tendsto Φ atBot (𝓝 0) := tendsto_setIntegral_Iic_atBot (integrableOn_univ.mp (integrable_unifG (n - 1)))
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x =>
    integral_nonneg fun v => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  -- the four pieces
  have t1 := W2_lead hν
  have t2 : Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) *
      (sumA unifAc ν n ζ - 1)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (W2_sumA hν hn).norm.const_mul (ν ^ (-(1 / 6 : ℝ)))
    rw [norm_zero, mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_lt_atBot 0] with ζ hζ
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (W2_bi_bound hν hζ) (norm_nonneg _)
  have t3 : Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) *
      sumB unifBc ν n ζ) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (W2_sumB hν n).norm.const_mul (2 * ν ^ (1 / 6 : ℝ))
    rw [norm_zero, mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_le_atBot (-1)] with ζ hζ
    have hs := Real.sqrt_nonneg (-ζ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul _ (sumB unifBc ν n ζ),
      abs_mul (√(-ζ)), abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_right (W2_biD_bound hν hζ) (abs_nonneg _)).trans_eq (by ring)
  have t4 : Tendsto (fun ζ => (-ζ) ^ (1 / 4 : ℝ) * (W ζ -
      (Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * sumA unifAc ν n ζ +
        Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * sumB unifBc ν n ζ))) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (hΦ.const_mul (|C'| * ν ^ (-(1 / 6 : ℝ))))
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_le_atBot (-1)] with ζ hζ
    have hq : 0 ≤ (-ζ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hE := W2_env_bound hν hζ
    have hB := (eBi_pos (ν ^ (2 / 3 : ℝ) * ζ)).le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq]
    calc (-ζ) ^ (1 / 4 : ℝ) * |W ζ - (Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * sumA unifAc ν n ζ +
          Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * sumB unifBc ν n ζ)|
        ≤ (-ζ) ^ (1 / 4 : ℝ) * (|C'| * Φ ζ * eBi (ν ^ (2 / 3 : ℝ) * ζ)) := by
          gcongr
          refine (hW ζ).trans ?_
          gcongr
          exact le_abs_self _
      _ = |C'| * Φ ζ * ((-ζ) ^ (1 / 4 : ℝ) * eBi (ν ^ (2 / 3 : ℝ) * ζ)) := by ring
      _ ≤ |C'| * Φ ζ * ν ^ (-(1 / 6 : ℝ)) := by
          have := hΦ0 ζ; gcongr
      _ = |C'| * ν ^ (-(1 / 6 : ℝ)) * Φ ζ := by ring
  have := ((t1.add t2).add t3).add t4
  simp only [add_zero] at this
  refine this.congr fun ζ => ?_
  ring

end W2

/-! ### The identification and 10.20.5 -/

theorem tendsto_phase_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun ζ => ν * unifXiN ζ - π / 4) atBot atTop := by
  have h : Tendsto (fun ζ : ℝ => (-ζ) ^ (3 / 2 : ℝ)) atBot atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
  have h2 := h.const_mul_atTop (show 0 < ν * (2 / 3) by positivity)
  refine tendsto_atTop_add_const_right _ (-(π / 4)) h2 |>.congr fun ζ => ?_
  simp only [unifXiN]; ring

theorem continuous_phase (ν : ℝ) : Continuous fun ζ => ν * unifXiN ζ - π / 4 := by
  unfold unifXiN
  exact (continuous_const.mul (continuous_const.mul
    ((Real.continuous_rpow_const (by norm_num)).comp continuous_neg))).sub continuous_const

theorem ratio_K {ν : ℝ} (hν : 0 < ν) :
    √(2 / (π * ν)) / ((√π)⁻¹ * ν ^ (-(1 / 6 : ℝ))) = √2 * ν ^ (-(1 / 3 : ℝ)) := by
  have hπ := Real.pi_pos
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have e1 : (ν ^ (-(1 / 6 : ℝ))) ^ 2 = ν ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  have e2 : (ν ^ (-(1 / 3 : ℝ))) ^ 2 * ν = ν ^ (-(1 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_add_one hν.ne',
      ← Real.rpow_add hν]; norm_num
  have e3 : ν ^ (-(1 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ) = ν ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hν]; norm_num
  have e4 : ν ^ (-(1 / 3 : ℝ)) * ν ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hν]; norm_num
  rw [div_pow, mul_pow, mul_pow, inv_pow, e1, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hπ.le, Real.sq_sqrt (by norm_num)]
  have h3 : 0 < ν ^ (-(1 / 3 : ℝ)) := by positivity
  field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ hν.ne']

/-- **`W_Y = −√2 ν^{−1/3} W₂` exactly**, `W₂` the Bi-type `§2.8` solution. -/
theorem besselWY_eq {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ, ∀ ν : ℝ, 1 ≤ ν → ∃ W W' : ℝ → ℝ,
    (∀ x, besselWY ν x = -(√2 * ν ^ (-(1 / 3 : ℝ))) * W x) ∧
    (∀ x, |W x - (Airy.Bi (ν ^ (2 / 3 : ℝ) * x) * sumA unifAc ν n x +
          Airy.BiD (ν ^ (2 / 3 : ℝ) * x) * sumB unifBc ν n x)| ≤
        C / ν ^ (2 * n - 1) * eBi (ν ^ (2 / 3 : ℝ) * x)) ∧
    (∀ x, HasDerivAt W (W' x) x) ∧
    ∀ x, |W' x - (Airy.Bi (ν ^ (2 / 3 : ℝ) * x) *
            (sumA (fun s => deriv (unifAc s)) ν n x + ν ^ (4 / 3 : ℝ) * x * sumB unifBc ν n x) +
          Airy.BiD (ν ^ (2 / 3 : ℝ) * x) *
            (ν ^ (2 / 3 : ℝ) * sumA unifAc ν n x + sumB (fun s => deriv (unifBc s)) ν n x))| ≤
        C * ν ^ (2 / 3 : ℝ) / ν ^ (2 * n - 1) * envBiD (ν ^ (2 / 3 : ℝ) * x) := by
  obtain ⟨C, C', hC⟩ := bessel_W2 hn
  refine ⟨C, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨W, W', h⟩ := hC ν hν
  refine ⟨W, W', fun x => ?_, fun x => (h x).2.2.1, fun x => (h x).1, fun x => (h x).2.2.2.1⟩
  have hP : Continuous fun x => ν ^ 2 * x + unifPsiL x :=
    (continuous_const.mul continuous_id).add contDiff_unifPsiL.continuous
  have hWr := besselWJ_WY_wronskian hν0 0
  obtain ⟨a, b, hab⟩ := ode_span hP (fun x => (besselWJ_ode hν0 x).1)
    (fun x => (besselWJ_ode hν0 x).2) (fun x => (besselWY_ode hν0 x).1)
    (fun x => (besselWY_ode hν0 x).2) (fun x => (h x).1) (fun x => (h x).2.1) (x₀ := 0)
    (by rw [hWr]; exact neg_ne_zero.2 (div_ne_zero two_ne_zero Real.pi_ne_zero))
  set K := √(2 / (π * ν))
  set K' := (√π)⁻¹ * ν ^ (-(1 / 6 : ℝ))
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hK' : 0 < K' := by positivity
  have L2 := W2_atBot hν hn (fun x => (h x).2.2.2.2)
  have LJ := besselWJ_atBot hν0
  have LY := besselWY_atBot hν0
  have hlim : Tendsto (fun ζ => (a * K) * Real.cos (ν * unifXiN ζ - π / 4) +
      (b * K + K') * Real.sin (ν * unifXiN ζ - π / 4)) atBot (𝓝 0) := by
    have := (L2.sub (LJ.const_mul a)).sub (LY.const_mul b)
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun ζ => ?_
    rw [hab ζ]; ring
  obtain ⟨h1, h2⟩ := trig_limit_zero (continuous_phase ν) (tendsto_phase_atTop hν0) hlim
  have ha : a = 0 := by
    have : a * K = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hK.ne'
  have hb : b = -(K' / K) := by field_simp; linarith
  have hx := hab x
  rw [ha, hb, zero_mul, zero_add] at hx
  rw [← ratio_K hν0]
  simp only [K, K'] at hx ⊢
  have hK0 : √(2 / (π * ν)) ≠ 0 := hK.ne'
  have hK'0 : (√π)⁻¹ * ν ^ (-(1 / 6 : ℝ)) ≠ 0 := hK'.ne'
  rw [hx]
  field_simp

/-- `Y_ν(νz) = q(ζ)^{1/2} W_Y(ζ)` at `ζ = ζ(z)`. -/
theorem besselYs_eq {ν : ℝ} {z : ℝ} (hz : 0 < z) :
    besselYs ν z = unifQ (unifZeta z) ^ (1 / 2 : ℝ) * besselWY ν (unifZeta z) := by
  rw [besselWY, liouvilleW, unifZOf_unifZeta hz, ← mul_assoc, ← Real.rpow_add (unifQ_pos _)]
  norm_num

/-- **DLMF 10.20.5**, in the form 2.8.16:
`Y_ν(νz) = −√2 q^{1/2} ν^{−1/3}[Bi(ν^{2/3}ζ)(∑_{k<n} A_kν^{−2k} + η₁) +
Bi′(ν^{2/3}ζ)(∑_{k<n−1} B_kν^{−2k−4/3} + η₂)]`, `|η_i| ≤ Cν^{1−2n}` uniformly for `z > 0`,
`q = (ζ/(1 − z²))^{1/2}`. -/
theorem dlmf_10_20_5_q {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ, ∀ ν ≥ 1, ∀ z : ℝ, 0 < z →
    ∃ η₁ η₂ : ℝ, besselYr ν (ν * z) = -(√2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) *
      ν ^ (-(1 / 3 : ℝ)) *
        (Airy.Bi (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumA unifAc ν n (unifZeta z) + η₁) +
          Airy.BiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumB unifBc ν n (unifZeta z) + η₂))) ∧
      |η₁| ≤ C / ν ^ (2 * n - 1) ∧ |η₂| ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C, hC⟩ := besselWY_eq hn
  refine ⟨decompC * C, fun ν hν z hz => ?_⟩
  obtain ⟨W, -, hWY, hW, -, -⟩ := hC ν hν
  set ζ := unifZeta z
  obtain ⟨η₁, η₂, he, hη₁, hη₂⟩ := exists_decomp_Bi (hW ζ)
  refine ⟨η₁, η₂, ?_, hη₁.trans_eq (by ring), hη₂.trans_eq (by ring)⟩
  have hY : besselYr ν (ν * z) = besselYs ν z := rfl
  rw [hY, besselYs_eq hz, hWY]
  have : W ζ = Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * sumA unifAc ν n ζ +
      Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * sumB unifBc ν n ζ +
      (Airy.Bi (ν ^ (2 / 3 : ℝ) * ζ) * η₁ + Airy.BiD (ν ^ (2 / 3 : ℝ) * ζ) * η₂) := by
    rw [← he]; ring
  rw [this]; ring

/-- **DLMF 10.20.5** (`z ≠ 1`): `Y_ν(νz) ∼ −(4ζ/(1 − z²))^{1/4}(Bi(ν^{2/3}ζ)/ν^{1/3} ∑ A_k/ν^{2k} +
Bi′(ν^{2/3}ζ)/ν^{5/3} ∑ B_k/ν^{2k})` uniformly for `z > 0`. -/
theorem dlmf_10_20_5 {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ, ∀ ν ≥ 1, ∀ z : ℝ, 0 < z → z ≠ 1 →
    ∃ η₁ η₂ : ℝ, besselYr ν (ν * z) = -((4 * unifZeta z / (1 - z ^ 2)) ^ (1 / 4 : ℝ) *
      ν ^ (-(1 / 3 : ℝ)) *
        (Airy.Bi (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumA unifAc ν n (unifZeta z) + η₁) +
          Airy.BiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * (sumB unifBc ν n (unifZeta z) + η₂))) ∧
      |η₁| ≤ C / ν ^ (2 * n - 1) ∧ |η₂| ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C, h⟩ := dlmf_10_20_5_q hn
  refine ⟨C, fun ν hν z hz h1 => ?_⟩
  rw [dlmf_10_20_4_pref hz h1]
  exact h ν hν z hz

end Azurite.DLMF
