/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Joint
public import Azurite.Texts.DLMF.Chapter8.Section12Main
public import Azurite.Texts.DLMF.Chapter3.Section5ComplexGaussExample

@[expose] public section

/-!
# DLMF §10.19(i): limiting forms for large order

* 10.19.1: `J_ν(z) ∼ (2πν)^{−1/2}(ez/(2ν))^ν` as `ν → ∞` (real), `z ≠ 0` fixed. From the series:
  `Γ(ν+1)E_ν(z) = 1 + O(1/ν)` (`norm_besselG_sub_one_le`), and Stirling `Γ*(ν) → 1`.
* 10.19.2: `Y_ν(z) ∼ −iH⁽¹⁾_ν(z) ∼ iH⁽²⁾_ν(z) ∼ −(2/(πν))^{1/2}(ez/(2ν))^{−ν}`. The cross-product
  10.5.2 `J_{μ+1}Y_μ − J_μY_{μ+1} = 2/(πz)` telescopes `Y_μ/J_μ` in steps of `1`, the last term
  `2/(πzJ_{ν−1}J_ν)` dominating (`J_{μ+1}/J_{μ−1} = O(1/μ²)`); the starting value `Y_{ν₀}/J_{ν₀}`,
  `ν₀ ∈ [N, N+1]`, is bounded by continuity in `ν`.
-/

open Complex Filter Topology Set Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The series for large order -/

/-- `G_μ(z) = Γ(μ+1)E_μ(z) = Γ(μ+1)(½z)^{−μ}J_μ(z)`. -/
noncomputable def besselG (μ : ℝ) (z : ℂ) : ℂ := Gamma ((μ : ℂ) + 1) * besselE μ z

/-- `|Γ(μ+1)c_k(μ)| ≤ 1/(k!(μ+1)^k)` for `μ > −1`. -/
theorem norm_Gamma_mul_besselC_le {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    ‖Gamma ((μ : ℂ) + 1) * besselC μ k‖ ≤ 1 / (k ! * (μ + 1) ^ k) := by
  induction k with
  | zero =>
    have hΓ : Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    simp [besselC, hΓ]
  | succ k ih =>
    have hr := besselC_rec (μ : ℂ) k
    have hne : ((k + 1 : ℕ) : ℂ) * ((μ : ℂ) + (k + 1 : ℕ)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) ?_
      exact_mod_cast (show (μ + (k + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    have e : besselC μ (k + 1) = -besselC μ k / (((k + 1 : ℕ) : ℂ) * ((μ : ℂ) + (k + 1 : ℕ))) := by
      rw [eq_div_iff hne, ← hr]; ring
    have hn : ‖((k + 1 : ℕ) : ℂ) * ((μ : ℂ) + (k + 1 : ℕ))‖ = (k + 1) * (μ + (k + 1)) := by
      rw [show ((k + 1 : ℕ) : ℂ) * ((μ : ℂ) + (k + 1 : ℕ)) =
        (((k + 1 : ℝ) * (μ + (k + 1)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [e, mul_div_assoc', norm_div, mul_neg, norm_neg, hn, div_le_iff₀ (by positivity)]
    refine ih.trans ?_
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have h2 : 0 < (μ + 1) ^ k := by positivity
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos this h2]

theorem hasSum_pow_div_factorial (t : ℝ) : HasSum (fun k : ℕ => t ^ k / k !) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

/-- `|Γ(μ+1)E_μ(z) − 1| ≤ (w/(μ+1))e^w`, `w = |z|²/4`, for `μ ≥ 0`. -/
theorem norm_besselG_sub_one_le {μ : ℝ} (hμ : 0 ≤ μ) (z : ℂ) :
    ‖besselG μ z - 1‖ ≤ ‖z‖ ^ 2 / 4 / (μ + 1) * Real.exp (‖z‖ ^ 2 / 4) := by
  set u : ℂ := 1 / 4 * z ^ 2
  set t : ℝ := ‖z‖ ^ 2 / 4 / (μ + 1)
  have hu : ‖u‖ = ‖z‖ ^ 2 / 4 := by simp [u, norm_pow]; ring
  have hs : HasSum (fun k => Gamma ((μ : ℂ) + 1) * besselC μ k * u ^ k) (besselG μ z) := by
    have := ((besselC_entire (μ : ℂ)).summable u).hasSum.mul_left (Gamma ((μ : ℂ) + 1))
    rw [besselG]
    convert this using 1
    · funext k; ring
    · rfl
  have hs1 := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, pow_zero, mul_one] at hs1
  have h0 : Gamma ((μ : ℂ) + 1) * besselC μ 0 = 1 := by
    have hΓ : Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    simp [besselC, hΓ]
  rw [h0] at hs1
  have ht : 0 ≤ t := by positivity
  have hg : HasSum (fun k : ℕ => t * (t ^ k / k !)) (t * Real.exp t) :=
    (hasSum_pow_div_factorial t).mul_left t
  have hb := hs1.norm_le_of_bounded hg fun k => by
    rw [norm_mul, norm_pow, hu]
    refine (mul_le_mul_of_nonneg_right (norm_Gamma_mul_besselC_le hμ (k + 1)) (by positivity)).trans ?_
    rw [Nat.factorial_succ]
    push_cast
    have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hμ1 : 0 < μ + 1 := by linarith
    rw [show t * (t ^ k / (Nat.factorial k : ℝ)) = t ^ (k + 1) / (Nat.factorial k : ℝ) by ring]
    simp only [t, div_pow]
    rw [div_div, one_div_mul_eq_div]
    have : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hq : 0 < (μ + 1) ^ (k + 1) * (k ! : ℝ) := by positivity
    refine div_le_div_of_nonneg_left (by positivity) hq ?_
    nlinarith
  refine hb.trans ?_
  gcongr
  simp only [t]
  exact div_le_self (by positivity) (by linarith)

theorem besselJ_eq_besselG (μ : ℝ) (hμ : 0 ≤ μ) (z : ℂ) :
    besselJ μ z = (1 / 2 * z) ^ (μ : ℂ) * besselG μ z / Gamma ((μ : ℂ) + 1) := by
  have hΓ : Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [besselJ_eq_mul_besselE, besselG]
  field_simp

/-- `G_μ(z) → 1` as `μ → ∞`. -/
theorem tendsto_besselG (z : ℂ) : Tendsto (fun μ : ℝ => besselG μ z) atTop (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (g := fun μ => ‖z‖ ^ 2 / 4 / (μ + 1) * Real.exp (‖z‖ ^ 2 / 4)) ?_ ?_)
  · filter_upwards [eventually_ge_atTop 0] with μ hμ
    exact norm_besselG_sub_one_le hμ z
  · have := ((tendsto_const_nhds (x := ‖z‖ ^ 2 / 4)).div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_id)).mul_const (Real.exp (‖z‖ ^ 2 / 4))
    simpa using this

/-- Stirling on the real line: `Γ*(ν) → 1`. -/
theorem tendsto_gammaStarR : Tendsto gammaStarR atTop (𝓝 1) := by
  have h := tendsto_scaledGamma (δ := π) Real.pi_pos le_rfl
  have hmap : Tendsto (fun ν : ℝ => (ν : ℂ)) atTop
      (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π))) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · exact tendsto_norm_atTop_iff_cobounded.1 (by
        simpa using tendsto_abs_atTop_atTop)
    · filter_upwards [eventually_gt_atTop 0] with ν hν
      refine ⟨by exact_mod_cast hν.ne', ?_⟩
      simp [Complex.arg_ofReal_of_nonneg hν.le]
  have h2 := (Complex.continuous_re.tendsto _).comp (h.comp hmap)
  simp only [Function.comp_def, one_re] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  rw [scaledGamma_ofReal hν, ofReal_re]

/-- `Γ(ν+1)(e/ν)^ν/√(2πν) = Γ*(ν)`. -/
theorem Gamma_add_one_mul_eq_gammaStarR {ν : ℝ} (hν : 0 < ν) :
    Real.Gamma (ν + 1) * (Real.exp 1 / ν) ^ ν / Real.sqrt (2 * π * ν) = gammaStarR ν := by
  have hπ := Real.pi_pos
  rw [gammaStarR, Real.Gamma_add_one hν.ne', Real.div_rpow (Real.exp_pos 1).le hν.le,
    Real.exp_one_rpow, Real.rpow_sub hν, Real.rpow_div_two_eq_sqrt _ hν.le, Real.rpow_one,
    Real.exp_neg, Real.sqrt_mul (by positivity) ν]
  · have h1 : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
    have h2 : 0 < ν ^ ν := Real.rpow_pos_of_pos hν ν
    have h3 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
    have h4 := Real.sq_sqrt hν.le
    field_simp
    nlinarith [Real.exp_pos ν]

/-- **DLMF 10.19.1**: `J_ν(z) ∼ (2πν)^{−1/2}(ez/(2ν))^ν` as `ν → ∞` through positive reals,
`z ≠ 0` fixed. -/
theorem dlmf_10_19_1 {z : ℂ} (hz : z ≠ 0) :
    (fun ν : ℝ => besselJ ν z) ~[atTop]
      fun ν => (1 / Real.sqrt (2 * π * ν) : ℂ) * ((Real.exp 1 : ℂ) * z / (2 * ν)) ^ (ν : ℂ) := by
  refine isEquivalent_of_tendsto_one ?_
  have hG := (tendsto_besselG z).div (Complex.continuous_ofReal.tendsto _ |>.comp
    tendsto_gammaStarR) (by simp)
  simp only [Function.comp_def, ofReal_one, div_one] at hG
  refine hG.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  have hπ := Real.pi_pos
  have hz2 : (1 / 2 * z) ≠ 0 := by simpa using hz
  have hp : (1 / 2 * z) ^ (ν : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz2 h.1
  have hΓ : Gamma ((ν : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have e1 : (Real.exp 1 : ℂ) * z / (2 * ν) = ((Real.exp 1 / ν : ℝ) : ℂ) * (1 / 2 * z) := by
    have : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    push_cast; field_simp
  have hs : 0 < Real.sqrt (2 * π * ν) := Real.sqrt_pos.2 (by positivity)
  have hstar := Gamma_add_one_mul_eq_gammaStarR hν
  have hΓr : Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  show besselG ν z / (gammaStarR ν : ℂ) = besselJ ν z / ((1 / Real.sqrt (2 * π * ν) : ℂ) *
    ((Real.exp 1 : ℂ) * z / (2 * ν)) ^ (ν : ℂ))
  rw [besselJ_eq_besselG ν hν.le, e1, ofReal_mul_cpow_of_pos (by positivity) hz2,
    ← Complex.ofReal_cpow (by positivity), ← hstar, hΓr]
  have hgs : (Real.Gamma (ν + 1) : ℂ) ≠ 0 := by rw [← hΓr]; exact hΓ
  have hs' : (Real.sqrt (2 * π * ν) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hr : (((Real.exp 1 / ν) ^ ν : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity) ν).ne'
  have d1 : (Real.Gamma (ν + 1) : ℂ) * (((Real.exp 1 / ν) ^ ν : ℝ) : ℂ) /
      (Real.sqrt (2 * π * ν) : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero hgs hr) hs'
  have d2 : (Real.Gamma (ν + 1) : ℂ) * (1 / (Real.sqrt (2 * π * ν) : ℂ) *
      ((((Real.exp 1 / ν) ^ ν : ℝ) : ℂ) * (1 / 2 * z) ^ (ν : ℂ))) ≠ 0 :=
    mul_ne_zero hgs (mul_ne_zero (one_div_ne_zero hs') (mul_ne_zero hr hp))
  rw [div_div, Complex.ofReal_div, Complex.ofReal_mul, div_eq_div_iff d1 d2]
  field_simp

/-! ### 10.19.2 -/

theorem norm_besselJ_le_of_large {μ : ℝ} (hμ : 0 ≤ μ) (z : ℂ) :
    ‖besselJ μ z‖ = (‖z‖ / 2) ^ μ * ‖besselG μ z‖ / Real.Gamma (μ + 1) := by
  rw [besselJ_eq_besselG μ hμ, norm_div, norm_mul, norm_cpow_real,
    show Gamma ((μ : ℂ) + 1) = (Real.Gamma (μ + 1) : ℂ) by rw [← Complex.Gamma_ofReal]; push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
  simp [norm_mul]
  ring_nf

/-- `J_μ(z) → 0` as `μ → ∞`. -/
theorem tendsto_besselJ_order (z : ℂ) : Tendsto (fun μ : ℝ => besselJ μ z) atTop (𝓝 0) := by
  set r := ‖z‖ / 2
  have hπ := Real.pi_pos
  have hG := tendsto_besselG z
  have hS := tendsto_gammaStarR
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : ∀ᶠ μ : ℝ in atTop, ‖besselJ μ z‖ ≤ 4 * (1 / 2) ^ μ := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * r * Real.exp 1)),
      (hG.norm.eventually (ge_mem_nhds (show ‖(1 : ℂ)‖ < 2 by norm_num))),
      hS.eventually (le_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with μ hμ hGμ hSμ
    have hμ0 : 0 < μ := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hμ)
    have hΓ := Gamma_add_one_mul_eq_gammaStarR hμ0
    have hsq : 1 ≤ Real.sqrt (2 * π * μ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by nlinarith [le_trans (le_max_left _ _) hμ, Real.pi_gt_three])
    have he : 0 < (Real.exp 1 / μ) ^ μ := Real.rpow_pos_of_pos (by positivity) μ
    have hΓp : Real.Gamma (μ + 1) = gammaStarR μ * Real.sqrt (2 * π * μ) / (Real.exp 1 / μ) ^ μ := by
      rw [← hΓ]; field_simp
    rw [norm_besselJ_le_of_large hμ0.le, hΓp]
    have hrμ : r * Real.exp 1 / μ ≤ 1 / 2 := by
      rw [div_le_iff₀ hμ0]; linarith [le_trans (le_max_right _ _) hμ]
    have hpow : r ^ μ * (Real.exp 1 / μ) ^ μ ≤ (1 / 2) ^ μ := by
      rw [← Real.mul_rpow (by positivity) (by positivity), show r * (Real.exp 1 / μ) =
        r * Real.exp 1 / μ by ring]
      exact Real.rpow_le_rpow (by positivity) hrμ hμ0.le
    have h2 : 0 < gammaStarR μ * Real.sqrt (2 * π * μ) :=
      mul_pos (gammaStarR_pos hμ0) (by positivity)
    rw [div_div_eq_mul_div, div_le_iff₀ h2]
    have : 2 ≤ 4 * (gammaStarR μ * Real.sqrt (2 * π * μ)) := by nlinarith
    calc r ^ μ * ‖besselG μ z‖ * (Real.exp 1 / μ) ^ μ
        = ‖besselG μ z‖ * (r ^ μ * (Real.exp 1 / μ) ^ μ) := by ring
      _ ≤ 2 * (1 / 2) ^ μ := by gcongr
      _ ≤ 4 * (1 / 2) ^ μ * (gammaStarR μ * Real.sqrt (2 * π * μ)) := by
          nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num) μ]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  simpa using (tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)).const_mul 4

/-- Two-step ratio: `|J_{μ+2}| ≤ (3|z|²/4)/(μ+1)² · |J_μ|` once `|G − 1| ≤ ½`. -/
theorem norm_besselJ_add_two_le {μ : ℝ} (hμ : 0 ≤ μ) {z : ℂ}
    (h0 : ‖besselG μ z - 1‖ ≤ 1 / 2) (h2 : ‖besselG (μ + 2) z - 1‖ ≤ 1 / 2) :
    ‖besselJ (μ + 2 : ℝ) z‖ ≤ 3 * ‖z‖ ^ 2 / 4 / (μ + 1) ^ 2 * ‖besselJ μ z‖ := by
  rw [norm_besselJ_le_of_large (by linarith), norm_besselJ_le_of_large hμ]
  have hg0 : 1 / 2 ≤ ‖besselG μ z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - besselG μ z)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  have hg2 : ‖besselG (μ + 2) z‖ ≤ 3 / 2 := by
    have := norm_le_insert' (besselG (μ + 2) z) 1
    have := norm_sub_le (besselG (μ + 2) z - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at this; linarith
  have hΓ0 := Real.Gamma_pos_of_pos (show 0 < μ + 1 by linarith)
  have hΓ : Real.Gamma (μ + 2 + 1) = (μ + 2) * (μ + 1) * Real.Gamma (μ + 1) := by
    rw [Real.Gamma_add_one (by linarith), show μ + 2 = μ + 1 + 1 by ring,
      Real.Gamma_add_one (by linarith)]; ring
  rw [hΓ, Real.rpow_add' (by positivity : 0 ≤ ‖z‖ / 2) (by linarith : μ + 2 ≠ 0), Real.rpow_two]
  · have hr : 0 ≤ (‖z‖ / 2) ^ μ := by positivity
    rw [div_le_iff₀ (by positivity)]
    field_simp
    have hP : 0 ≤ ‖z‖ ^ 2 * (‖z‖ / 2) ^ μ := by positivity
    have hin : ‖besselG (μ + 2) z‖ * (μ + 1) ≤ 3 * ‖besselG μ z‖ * (μ + 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hin hP]

theorem sum_le_two_mul_last {b : ℕ → ℝ} (M : ℕ) (hb : ∀ j < M, b j ≤ b (j + 1) / 2)
    (h0 : ∀ j, 0 ≤ b j) : ∑ j ∈ Finset.range (M + 1), b j ≤ 2 * b M := by
  induction M with
  | zero => simp; linarith [h0 0]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj => hb j (by omega)
    have h2 := hb M (by omega)
    linarith

/-- `a_μ = 2/(πzJ_μJ_{μ+1})`, the steps of `Y_μ/J_μ`. -/
noncomputable def besselYStep (z : ℂ) (μ : ℝ) : ℂ :=
  2 / (π * z * besselJ (μ : ℂ) z * besselJ ((μ + 1 : ℝ) : ℂ) z)

/-- `Y_{μ₀+m}/J_{μ₀+m} = Y_{μ₀}/J_{μ₀} − ∑_{j<m} a_{μ₀+j}` (10.5.2 telescoped). -/
theorem besselY_div_besselJ_telescope {z : ℂ} (hz : z ≠ 0) {μ₀ : ℝ}
    (hJ : ∀ j : ℕ, besselJ ((μ₀ + j : ℝ) : ℂ) z ≠ 0) (m : ℕ) :
    besselY ((μ₀ + m : ℝ) : ℂ) z / besselJ ((μ₀ + m : ℝ) : ℂ) z =
      besselY (μ₀ : ℂ) z / besselJ (μ₀ : ℂ) z -
        ∑ j ∈ Finset.range m, besselYStep z (μ₀ + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    have hc := dlmf_10_5_2_cross ((μ₀ + m : ℝ) : ℂ) hz
    have e : ((μ₀ + m : ℝ) : ℂ) + 1 = ((μ₀ + (m + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [e] at hc
    have h1 := hJ m
    have h2 := hJ (m + 1)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [besselYStep]
    rw [show ((μ₀ + m + 1 : ℝ) : ℂ) = ((μ₀ + (m + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring]
    have hz' : z ≠ 0 := hz
    have hc' : (besselJ ((μ₀ + (m + 1 : ℕ) : ℝ) : ℂ) z * besselY ((μ₀ + m : ℝ) : ℂ) z -
        besselJ ((μ₀ + m : ℝ) : ℂ) z * besselY ((μ₀ + (m + 1 : ℕ) : ℝ) : ℂ) z) * (π * z) = 2 := by
      rw [hc]; field_simp
    field_simp
    linear_combination (-1 : ℂ) * hc'

theorem besselG_ne_zero {μ : ℝ} {z : ℂ} (h : ‖besselG μ z - 1‖ ≤ 1 / 2) : besselG μ z ≠ 0 := by
  intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h; linarith

theorem besselJ_ne_zero_of {μ : ℝ} (hμ : 0 ≤ μ) {z : ℂ} (hz : z ≠ 0)
    (h : ‖besselG μ z - 1‖ ≤ 1 / 2) : besselJ μ z ≠ 0 := by
  have hΓ : Gamma ((μ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [besselJ_eq_besselG μ hμ]
  refine div_ne_zero (mul_ne_zero ?_ (besselG_ne_zero h)) hΓ
  rw [Ne, cpow_eq_zero_iff]; exact fun h' => by simp [hz] at h'

/-- The core of 10.19.2: `Y_ν(z) · πzJ_{ν−1}(z)/2 → −1`. -/
theorem tendsto_besselY_mul_besselJ_pred {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν : ℝ => besselY ν z * (π * z * besselJ ((ν - 1 : ℝ) : ℂ) z) / 2) atTop
      (𝓝 (-1)) := by
  set K := 3 * ‖z‖ ^ 2 / 4
  have hπ := Real.pi_pos
  have hK : Tendsto (fun μ : ℝ => K / (μ + 1) ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := K)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  have hev : ∀ᶠ μ : ℝ in atTop, 0 ≤ μ ∧ ‖besselG μ z - 1‖ ≤ 1 / 2 ∧ K / (μ + 1) ^ 2 ≤ 1 / 2 :=
    (eventually_ge_atTop 0).and
      (((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_besselG z)).eventually
        (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
        (hK.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hJne : ∀ μ : ℝ, T ≤ μ → besselJ μ z ≠ 0 := fun μ hμ =>
    besselJ_ne_zero_of (hT μ hμ).1 hz (hT μ hμ).2.1
  have hratio : ∀ μ : ℝ, T ≤ μ →
      ‖besselYStep z μ‖ ≤ K / (μ + 1) ^ 2 * ‖besselYStep z (μ + 1)‖ := by
    intro μ hμ
    have h2 := norm_besselJ_add_two_le (hT μ hμ).1 (hT μ hμ).2.1 (hT (μ + 2) (by linarith)).2.1
    have a0 := norm_pos_iff.2 (hJne μ hμ)
    have a1 := norm_pos_iff.2 (hJne (μ + 1) (by linarith))
    have a2 := norm_pos_iff.2 (hJne (μ + 2) (by linarith))
    have hz0 := norm_pos_iff.2 hz
    simp only [besselYStep, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le,
      Complex.norm_ofNat]
    rw [show ((μ + 1 + 1 : ℝ) : ℂ) = ((μ + 2 : ℝ) : ℂ) by push_cast; ring]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : 0 ≤ K / (μ + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (π * ‖z‖ * ‖besselJ ((μ + 1 : ℝ) : ℂ) z‖)
      by positivity)
    nlinarith
  have hcont : ContinuousOn (fun μ : ℝ => besselY μ z / besselJ μ z) (Icc T (T + 1)) := by
    have hY : Continuous fun μ : ℝ => besselY μ z :=
      (dlmf_10_2_3_entire_nu hz).continuous.comp continuous_ofReal
    have hJ : Continuous fun μ : ℝ => besselJ μ z :=
      (dlmf_10_2_2_entire_nu hz).continuous.comp continuous_ofReal
    exact hY.continuousOn.div hJ.continuousOn fun μ hμ => hJne μ hμ.1
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  -- the bound
  have hbound : ∀ ν : ℝ, T + 2 ≤ ν →
      ‖besselY ν z * (π * z * besselJ ((ν - 1 : ℝ) : ℂ) z) / 2 - -1‖ ≤
        Q * (π * ‖z‖ * ‖besselJ ((ν - 1 : ℝ) : ℂ) z‖ * ‖besselJ ν z‖ / 2) +
          2 * (K / (ν - 1) ^ 2) := by
    intro ν hν
    set m := ⌊ν - T⌋₊
    set μ₀ := ν - m
    have hm2 : 2 ≤ m := Nat.le_floor (by push_cast; linarith)
    have hμ₀ : T ≤ μ₀ ∧ μ₀ ≤ T + 1 := by
      have h1 := Nat.floor_le (show 0 ≤ ν - T by linarith)
      have h2 := Nat.lt_floor_add_one (ν - T)
      simp only [μ₀]; constructor <;> linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm2
    have hJ' : ∀ j : ℕ, besselJ ((μ₀ + j : ℝ) : ℂ) z ≠ 0 := fun j =>
      hJne _ (by linarith [hμ₀.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have htel := besselY_div_besselJ_telescope hz hJ' m
    have hνm : μ₀ + m = ν := by simp only [μ₀]; ring
    rw [hνm, hk, Finset.sum_range_succ] at htel
    have hν1 : μ₀ + ((k + 1 : ℕ) : ℝ) = ν - 1 := by
      have : (m : ℝ) = k + 2 := by rw [hk]; push_cast; ring
      simp only [μ₀]; push_cast; linarith
    set q0 := besselY (μ₀ : ℂ) z / besselJ (μ₀ : ℂ) z
    set R := ∑ j ∈ Finset.range (k + 1), besselYStep z (μ₀ + j)
    set L := besselYStep z (μ₀ + ((k + 1 : ℕ) : ℝ))
    have hJν := hJne ν (by linarith)
    have hJν1 := hJne (ν - 1) (by linarith)
    set P := π * z * besselJ ((ν - 1 : ℝ) : ℂ) z * besselJ ν z / 2
    have hLP : L * P = 1 := by
      simp only [L, P, besselYStep, hν1, show ν - 1 + 1 = ν by ring]
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    have hY : besselY ν z = besselJ ν z * (q0 - (R + L)) := by
      rw [← htel]; field_simp
    have he : besselY ν z * (π * z * besselJ ((ν - 1 : ℝ) : ℂ) z) / 2 - -1 = (q0 - R) * P := by
      rw [hY]; linear_combination (-1 : ℂ) * hLP
    rw [he, norm_mul]
    have hPn : ‖P‖ = π * ‖z‖ * ‖besselJ ((ν - 1 : ℝ) : ℂ) z‖ * ‖besselJ ν z‖ / 2 := by
      simp only [P, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le,
        Complex.norm_ofNat]
    have hq0 : ‖q0‖ ≤ Q := hQ μ₀ ⟨hμ₀.1, hμ₀.2⟩
    -- the geometric tail
    have hgeom : ‖R‖ ≤ 2 * ‖besselYStep z (μ₀ + k)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_two_mul_last (b := fun j => ‖besselYStep z (μ₀ + j)‖)
        k (fun j hj => ?_) fun _ => norm_nonneg _)
      have hμj : T ≤ μ₀ + j := by linarith [hμ₀.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have := hratio _ hμj
      have hh := (hT (μ₀ + j) hμj).2.2
      have e : μ₀ + ((j + 1 : ℕ) : ℝ) = μ₀ + j + 1 := by push_cast; ring
      simp only [e]
      nlinarith [norm_nonneg (besselYStep z (μ₀ + j + 1))]
    have hlast : ‖besselYStep z (μ₀ + k)‖ ≤ K / (ν - 1) ^ 2 * ‖L‖ := by
      have hμk : T ≤ μ₀ + k := by linarith [hμ₀.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have := hratio _ hμk
      have e1 : μ₀ + k + 1 = ν - 1 := by rw [← hν1]; push_cast; ring
      rw [e1] at this
      simpa only [L, hν1] using this
    have hLPn : ‖L‖ * ‖P‖ = 1 := by rw [← norm_mul, hLP, norm_one]
    have hPn0 : 0 ≤ ‖P‖ := norm_nonneg _
    calc ‖q0 - R‖ * ‖P‖ ≤ (‖q0‖ + ‖R‖) * ‖P‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (Q + 2 * (K / (ν - 1) ^ 2 * ‖L‖)) * ‖P‖ := by gcongr; linarith
      _ = Q * ‖P‖ + 2 * (K / (ν - 1) ^ 2) * (‖L‖ * ‖P‖) := by ring
      _ = _ := by rw [hLPn, hPn]; ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ((eventually_ge_atTop (T + 2)).mono hbound) ?_)
  have hJ1 := (tendsto_besselJ_order z).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have hJ0 := tendsto_besselJ_order z
  have h1 : Tendsto (fun ν : ℝ => Q * (π * ‖z‖ * ‖besselJ ((ν - 1 : ℝ) : ℂ) z‖ *
      ‖besselJ ν z‖ / 2)) atTop (𝓝 (Q * (π * ‖z‖ * 0 * 0 / 2))) := by
    refine Tendsto.const_mul _ (Tendsto.div_const (Tendsto.mul (Tendsto.const_mul _ ?_) ?_) _)
    · simpa [Function.comp_def, sub_eq_add_neg] using hJ1.norm
    · simpa using hJ0.norm
  have h2 : Tendsto (fun ν : ℝ => 2 * (K / (ν - 1) ^ 2)) atTop (𝓝 (2 * 0)) := by
    refine Tendsto.const_mul _ ((tendsto_const_nhds (x := K)).div_atTop ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  simpa using h1.add h2

/-- DLMF's right-hand side of 10.19.2: `−(2/(πν))^{1/2}(ez/(2ν))^{−ν}`. -/
noncomputable def besselYLargeOrder (z : ℂ) (ν : ℝ) : ℂ :=
  -(Real.sqrt (2 / (π * ν)) : ℂ) * ((Real.exp 1 : ℂ) * z / (2 * ν)) ^ (-(ν : ℂ))

/-- `R_ν(z) · πzJ_{ν−1}(z)/2 = −G_{ν−1}(z)/Γ*(ν)`. -/
theorem besselYLargeOrder_mul_eq {z : ℂ} (hz : z ≠ 0) {ν : ℝ} (hν : 1 ≤ ν) :
    besselYLargeOrder z ν * (π * z * besselJ ((ν - 1 : ℝ) : ℂ) z) / 2 =
      -(besselG (ν - 1) z / (gammaStarR ν : ℂ)) := by
  have hν0 : 0 < ν := by linarith
  have hπ := Real.pi_pos
  have hz2 : (1 / 2 * z) ≠ 0 := by simpa using hz
  have hstar := Gamma_add_one_mul_eq_gammaStarR hν0
  have hgs := gammaStarR_pos hν0
  have hΓν : Real.Gamma (ν + 1) = ν * Real.Gamma ν := Real.Gamma_add_one hν0.ne'
  have hΓpos := Real.Gamma_pos_of_pos hν0
  have hsq : Real.sqrt (2 * π * ν) = ν * π * Real.sqrt (2 / (π * ν)) := by
    rw [show ν * π * Real.sqrt (2 / (π * ν)) = Real.sqrt ((ν * π) ^ 2 * (2 / (π * ν))) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    congr 1; field_simp
  have e1 : (Real.exp 1 : ℂ) * z / (2 * ν) = ((Real.exp 1 / ν : ℝ) : ℂ) * (1 / 2 * z) := by
    have : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
    push_cast; field_simp
  have hpow : (1 / 2 * z) ^ ((ν - 1 : ℝ) : ℂ) = (1 / 2 * z) ^ (ν : ℂ) / (1 / 2 * z) := by
    rw [show ((ν - 1 : ℝ) : ℂ) = (ν : ℂ) - 1 by push_cast; ring, Complex.cpow_sub _ _ hz2,
      Complex.cpow_one]
  have hp : (1 / 2 * z) ^ (ν : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hz2 h.1
  have hΓc : Gamma (((ν - 1 : ℝ) : ℂ) + 1) = (Real.Gamma ν : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; ring_nf
  have he : 0 < (Real.exp 1 / ν) ^ ν := Real.rpow_pos_of_pos (by positivity) ν
  rw [besselYLargeOrder, besselJ_eq_besselG (ν - 1) (by linarith), hΓc, hpow, e1,
    ofReal_mul_cpow_of_pos (by positivity) hz2, Complex.cpow_neg, Complex.cpow_neg,
    ← Complex.ofReal_cpow (by positivity), ← hstar, hΓν]
  have hs1 : (Real.sqrt (2 * π * ν) : ℂ) = (ν : ℂ) * π * (Real.sqrt (2 / (π * ν)) : ℂ) := by
    rw [hsq]; push_cast; ring
  have hsqp : 0 < Real.sqrt (2 / (π * ν)) := Real.sqrt_pos.2 (by positivity)
  have c1 : (Real.sqrt (2 / (π * ν)) : ℂ) ≠ 0 := by exact_mod_cast hsqp.ne'
  have c2 : (((Real.exp 1 / ν) ^ ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have c3 : (Real.Gamma ν : ℂ) ≠ 0 := by exact_mod_cast hΓpos.ne'
  have c4 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
  have c5 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  rw [hs1]
  field_simp
  ring_nf
  have hp' : (z * (1 / 2)) ^ (ν : ℂ) ≠ 0 := by rwa [mul_comm]
  rw [mul_right_comm, mul_inv_cancel₀ hp', one_mul]

/-- **DLMF 10.19.2**: `Y_ν(z) ∼ −iH⁽¹⁾_ν(z) ∼ iH⁽²⁾_ν(z) ∼ −(2/(πν))^{1/2}(ez/(2ν))^{−ν}` as
`ν → ∞` through positive reals, `z ≠ 0` fixed. -/
theorem dlmf_10_19_2 {z : ℂ} (hz : z ≠ 0) :
    (fun ν : ℝ => besselY ν z) ~[atTop] besselYLargeOrder z ∧
      (fun ν : ℝ => -I * hankelH1 ν z) ~[atTop] besselYLargeOrder z ∧
      (fun ν : ℝ => I * hankelH2 ν z) ~[atTop] besselYLargeOrder z := by
  set P : ℝ → ℂ := fun ν => π * z * besselJ ((ν - 1 : ℝ) : ℂ) z / 2
  have hD : Tendsto (fun ν : ℝ => besselYLargeOrder z ν * P ν) atTop (𝓝 (-1)) := by
    have h := ((tendsto_besselG z).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).div
      (Complex.continuous_ofReal.tendsto _ |>.comp tendsto_gammaStarR) (by simp)
    have h' := h.neg
    simp only [Function.comp_def, ofReal_one, div_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ν hν
    simp only [Pi.div_apply, id, P]
    rw [← sub_eq_add_neg, ← mul_div_assoc, besselYLargeOrder_mul_eq hz hν]
  have hY : Tendsto (fun ν : ℝ => besselY ν z * P ν) atTop (𝓝 (-1)) := by
    refine (tendsto_besselY_mul_besselJ_pred hz).congr fun ν => ?_
    simp only [P]; ring
  have hJ : Tendsto (fun ν : ℝ => besselJ ν z * P ν) atTop (𝓝 0) := by
    have h1 := (tendsto_besselJ_order z).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have h2 := (tendsto_besselJ_order z).mul ((h1.const_mul ((π : ℂ) * z)).div_const 2)
    simp only [mul_zero, zero_div] at h2
    refine h2.congr fun ν => ?_
    simp only [Function.comp_def, P, sub_eq_add_neg, id]
  -- ratios
  have hPne : ∀ᶠ ν in atTop, besselYLargeOrder z ν * P ν ≠ 0 :=
    hD.eventually_ne (by norm_num)
  have key : ∀ f : ℝ → ℂ, Tendsto (fun ν => f ν * P ν) atTop (𝓝 (-1)) →
      f ~[atTop] besselYLargeOrder z := by
    intro f hf
    refine isEquivalent_of_tendsto_one ?_
    have := hf.div hD (by norm_num)
    rw [neg_div_neg_eq, div_one] at this
    refine this.congr' ?_
    filter_upwards [hPne] with ν hν
    have hP : P ν ≠ 0 := right_ne_zero_of_mul hν
    simp only [Pi.div_apply]
    field_simp
  refine ⟨key _ hY, key _ ?_, key _ ?_⟩
  · have := hY.sub (hJ.const_mul I)
    rw [mul_zero, sub_zero] at this
    refine this.congr fun ν => ?_
    simp only [hankelH1]; ring_nf; rw [I_sq]; ring
  · have := hY.add (hJ.const_mul I)
    rw [mul_zero, add_zero] at this
    refine this.congr fun ν => ?_
    simp only [hankelH2]; ring_nf; rw [I_sq]; ring

end Azurite.DLMF
