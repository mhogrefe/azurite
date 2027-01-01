/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxErr
public import Azurite.Texts.DLMF.Chapter9.Section7Bi
public import Azurite.Texts.DLMF.Chapter9.Section11

@[expose] public section

/-!
# The boundary terms at the real end of the path

On `u ≥ 0`: `Bi(u) ≥ c(1 + u)^{−1/4}e^{ξ(u)}` (`airyBi_lower`, from 9.7.7 with `n = 1` for large `u`
and compactness), hence `env Ai(u) ≤ C(1 + u)^{−1/4}e^{−ξ}` and, through the Wronskian
`AiBi′ − Ai′Bi = 1/π`, `env Ai′(u) ≤ 2|Ai′(u)| + 1/(πBi(u)) ≤ C(1 + u)^{1/4}e^{−ξ}`
(`eAi_le_weight`, `envAiD_le_weight`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem mem_sector_ofReal {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ∈ closedSectorDLMF 0 (π / 3 - π / 6) := by
  refine ⟨ofReal_ne_zero.2 hu.ne', ?_⟩
  simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    Complex.arg_ofReal_of_nonneg hu.le, abs_zero]
  linarith [Real.pi_pos]

/-- **`Bi(u) ≥ c(1 + u)^{−1/4}e^{ξ(u)}`** for `u ≥ 0`. -/
theorem airyBi_lower : ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 ≤ u →
    c * (1 + u) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta (u : ℂ)).re ≤ Airy.Bi u := by
  set s := Real.sin (π / 6 / 2)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  set k := airyU 1 / (s ^ 3 * Real.sqrt s)
  have hk : 0 ≤ k := by
    have : 0 ≤ airyU 1 := by simp [airyU]; norm_num
    positivity
  set u₀ := (3 * k + 1) ^ (2 / 3 : ℝ)
  have hu₀ : 0 ≤ u₀ := by positivity
  -- compact part
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u₀)).exists_isMinOn
    ⟨0, le_rfl, hu₀⟩ continuous_airyBi.continuousOn
  have hb₀ : 0 < Airy.Bi m := airyBi_pos_of_ge_c (by linarith [airyC_lt, hm.1])
  set E₀ := Real.exp (2 / 3 * u₀ ^ (3 / 2 : ℝ))
  have hE₀ : 0 < E₀ := Real.exp_pos _
  refine ⟨min (1 / (2 * Real.sqrt π)) (Airy.Bi m / E₀), lt_min (by positivity) (by positivity),
    fun u hu => ?_⟩
  have hre := re_airyZeta_ofReal hu
  have hw : (1 + u) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hBi0 : 0 < Airy.Bi u := airyBi_pos_of_ge_c (by linarith [airyC_lt])
  rcases le_or_gt u u₀ with h | h
  · -- `u ≤ u₀`
    have h1 : Airy.Bi m ≤ Airy.Bi u := by have := hmin ⟨hu, h⟩; simpa using this
    have h2 : Real.exp (airyZeta (u : ℂ)).re ≤ E₀ := by
      rw [hre]; show Real.exp _ ≤ Real.exp (2 / 3 * u₀ ^ (3 / 2 : ℝ)); gcongr
    calc min (1 / (2 * Real.sqrt π)) (Airy.Bi m / E₀) * (1 + u) ^ (-(1 / 4 : ℝ)) *
          Real.exp (airyZeta (u : ℂ)).re ≤ Airy.Bi m / E₀ * 1 * E₀ := by
          gcongr
          · exact min_le_right _ _
      _ = Airy.Bi m := by field_simp
      _ ≤ Airy.Bi u := h1
  · -- `u > u₀`: 9.7.7 with `n = 1`
    have hu0 : 0 < u := lt_of_le_of_lt hu₀ h
    have hb := dlmf_9_7_7 (δ := π / 6) (by positivity) (by linarith [Real.pi_pos]) 1
      (mem_sector_ofReal hu0)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, pow_one,
      mul_one] at hb
    rw [show (airyU 0 : ℂ) = 1 by simp [airyU]] at hb
    have hξ : ‖airyZeta (u : ℂ)‖ = 2 / 3 * u ^ (3 / 2 : ℝ) := by
      rw [norm_airyZeta_eq, Complex.norm_real, Real.norm_of_nonneg hu]
    have hu32 : 3 * k + 1 < u ^ (3 / 2 : ℝ) := by
      have : u₀ ^ (3 / 2 : ℝ) = 3 * k + 1 := by
        simp only [u₀]; rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [← this]; exact Real.rpow_lt_rpow hu₀ h (by norm_num)
    have hξpos : 0 < ‖airyZeta (u : ℂ)‖ := by rw [hξ]; linarith
    have hkl : airyU 1 / (‖airyZeta (u : ℂ)‖ * s ^ 3 * Real.sqrt s) ≤ 1 / 2 := by
      rw [show airyU 1 / (‖airyZeta (u : ℂ)‖ * s ^ 3 * Real.sqrt s) = k / ‖airyZeta (u : ℂ)‖ by
        simp only [k]; field_simp]
      rw [div_le_iff₀ hξpos, hξ]; linarith
    have hX := (norm_sub_norm_le (1 : ℂ) _).trans ((norm_sub_rev _ _).le.trans (hb.trans hkl))
    rw [norm_one] at hX
    have hnorm : ‖(Real.sqrt π : ℂ) * (u : ℂ) ^ (1 / 4 : ℂ) * cexp (-airyZeta (u : ℂ)) *
        airyBi (u : ℂ)‖ = Real.sqrt π * u ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta (u : ℂ)).re) *
          Airy.Bi u := by
      rw [norm_mul, norm_mul, norm_mul, cx_norm_cpow_quarter, Complex.norm_exp, neg_re,
        airyBi_ofReal]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hBi0]
    rw [hnorm] at hX
    have hsπ : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have hu4 : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have hu4' : u ^ (1 / 4 : ℝ) ≤ (1 + u) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hu (by linarith) (by norm_num)
    have hinv : (1 + u) ^ (-(1 / 4 : ℝ)) = ((1 + u) ^ (1 / 4 : ℝ))⁻¹ :=
      Real.rpow_neg (by linarith) _
    have hE := Real.exp_pos (airyZeta (u : ℂ)).re
    have hEe : Real.exp (-(airyZeta (u : ℂ)).re) * Real.exp (airyZeta (u : ℂ)).re = 1 := by
      rw [← Real.exp_add]; simp
    have key : 1 / 2 * Real.exp (airyZeta (u : ℂ)).re ≤
        Real.sqrt π * u ^ (1 / 4 : ℝ) * Airy.Bi u := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ Real.sqrt π * u ^ (1 / 4 : ℝ) *
        Real.exp (-(airyZeta (u : ℂ)).re) * Airy.Bi u) hE.le
      calc 1 / 2 * Real.exp (airyZeta (u : ℂ)).re ≤ Real.sqrt π * u ^ (1 / 4 : ℝ) *
            Real.exp (-(airyZeta (u : ℂ)).re) * Airy.Bi u * Real.exp (airyZeta (u : ℂ)).re := this
        _ = Real.sqrt π * u ^ (1 / 4 : ℝ) * Airy.Bi u *
            (Real.exp (-(airyZeta (u : ℂ)).re) * Real.exp (airyZeta (u : ℂ)).re) := by ring
        _ = _ := by rw [hEe, mul_one]
    have hpos : 0 < (1 + u) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    calc min (1 / (2 * Real.sqrt π)) (Airy.Bi m / E₀) * (1 + u) ^ (-(1 / 4 : ℝ)) *
          Real.exp (airyZeta (u : ℂ)).re ≤
        1 / (2 * Real.sqrt π) * (u ^ (1 / 4 : ℝ))⁻¹ * Real.exp (airyZeta (u : ℂ)).re := by
          rw [hinv]
          gcongr
          · exact min_le_left _ _
      _ ≤ Airy.Bi u := by
          rw [show 1 / (2 * Real.sqrt π) * (u ^ (1 / 4 : ℝ))⁻¹ * Real.exp (airyZeta (u : ℂ)).re =
            (1 / 2 * Real.exp (airyZeta (u : ℂ)).re) / (Real.sqrt π * u ^ (1 / 4 : ℝ)) by
              field_simp]
          rw [div_le_iff₀ (by positivity)]; linarith


theorem norm_ofReal_nonneg {u : ℝ} (hu : 0 ≤ u) : ‖(u : ℂ)‖ = u := by
  rw [Complex.norm_real, Real.norm_of_nonneg hu]

/-- **`env Ai(u) ≤ C(1 + u)^{−1/4}e^{−ξ(u)}`** for `u ≥ 0`. -/
theorem eAi_le_weight : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
    eAi u ≤ C * (1 + u) ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta (u : ℂ)).re) := by
  obtain ⟨C₁, hC₁, h₁⟩ := airyAi_weighted
  refine ⟨Real.sqrt 2 * C₁, by positivity, fun u hu => ?_⟩
  have hA := h₁ (u : ℂ)
  rw [airyAi_ofReal, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_nonneg hu] at hA
  rw [eAi_of_gt (by linarith [airyC_lt])]
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA) (Real.sqrt_nonneg 2)
  linarith [this, show Real.sqrt 2 * (C₁ * (1 + u) ^ (-(1 / 4 : ℝ)) *
    Real.exp (-(airyZeta (u : ℂ)).re)) = Real.sqrt 2 * C₁ * (1 + u) ^ (-(1 / 4 : ℝ)) *
    Real.exp (-(airyZeta (u : ℂ)).re) by ring]

/-- **`env Ai′(u) ≤ C(1 + u)^{1/4}e^{−ξ(u)}`** for `u ≥ 0`. -/
theorem envAiD_le_weight : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
    envAiD u ≤ C * (1 + u) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta (u : ℂ)).re) := by
  obtain ⟨CD, hCD, hD⟩ := airyAiD_weighted
  obtain ⟨c, hc, hBi⟩ := airyBi_lower
  refine ⟨2 * CD + 1 / (π * c), by positivity, fun u hu => ?_⟩
  have hgt : airyC < u := by linarith [airyC_lt]
  have hA0 := airyAi_pos_of_ge_c hgt.le
  have hB0 := airyBi_pos_of_ge_c hgt.le
  have hAD := hD (u : ℂ)
  rw [airyAiD_ofReal, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_nonneg hu] at hAD
  -- `env Ai′ ≤ 2|Ai′| + 1/(πBi)`
  have hW := airy_wronskian_real u
  have henv : envAiD u ≤ 2 * |Airy.AiD u| + 1 / (π * Airy.Bi u) := by
    unfold envAiD
    rw [eAi_of_gt hgt, eBi_of_gt hgt, mul_div_mul_left _ _ (Real.sqrt_pos.2 two_pos).ne']
    have : |Airy.BiD u| * (Airy.Ai u / Airy.Bi u) ≤ |Airy.AiD u| + 1 / (π * Airy.Bi u) := by
      rw [mul_div_assoc', div_le_iff₀ hB0]
      rw [show |Airy.BiD u| * Airy.Ai u = |Airy.Ai u * Airy.BiD u| by
        rw [abs_mul, abs_of_pos hA0]; ring]
      rw [show Airy.Ai u * Airy.BiD u = 1 / π + Airy.AiD u * Airy.Bi u by linarith]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / π), abs_mul, abs_of_pos hB0]
      field_simp
      nlinarith [abs_nonneg (Airy.AiD u)]
    linarith
  -- `1/Bi ≤ c⁻¹(1 + u)^{1/4}e^{−ξ}`
  have hw4 : 0 < (1 + u) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hneg : (1 + u) ^ (-(1 / 4 : ℝ)) = ((1 + u) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg (by linarith) _
  have hb := hBi u hu
  rw [hneg] at hb
  have hEe : Real.exp (-(airyZeta (u : ℂ)).re) * Real.exp (airyZeta (u : ℂ)).re = 1 := by
    rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (airyZeta (u : ℂ)).re
  have hinvB : 1 / (π * Airy.Bi u) ≤ 1 / (π * c) * (1 + u) ^ (1 / 4 : ℝ) *
      Real.exp (-(airyZeta (u : ℂ)).re) := by
    rw [div_le_iff₀ (by positivity)]
    have : c * ((1 + u) ^ (1 / 4 : ℝ))⁻¹ * Real.exp (airyZeta (u : ℂ)).re *
        ((1 + u) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta (u : ℂ)).re)) = c := by
      field_simp; linear_combination hEe
    calc (1 : ℝ) = 1 / (π * c) * (π * c) := by field_simp
      _ = 1 / (π * c) * (π * (c * ((1 + u) ^ (1 / 4 : ℝ))⁻¹ * Real.exp (airyZeta (u : ℂ)).re *
          ((1 + u) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta (u : ℂ)).re)))) := by rw [this]
      _ ≤ 1 / (π * c) * (π * (Airy.Bi u *
          ((1 + u) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta (u : ℂ)).re)))) := by gcongr
      _ = _ := by ring
  nlinarith [abs_nonneg (Airy.AiD u)]

/-! ### Real values of the approximant -/

/-- On `(0, ∞)` the holomorphic `B_k` is the real `C^∞` one. -/
theorem ucBh_ofReal (k : ℕ) {x : ℝ} (hx : 0 < x) : ucBh k x = (unifBc k (unifZeta x) : ℂ) := by
  have hd := (differentiableOn_ucBh k).continuousOn
  -- both sides are continuous on `(0, ∞)` and agree off `1`
  have hcont1 : ContinuousOn (fun y : ℝ => ucBh k y) (Ioi 0) :=
    hd.comp Complex.continuous_ofReal.continuousOn fun y hy => Or.inl (by simpa using hy)
  have hcont2 : ContinuousOn (fun y : ℝ => (unifBc k (unifZeta y) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((contDiff_unifBc k).continuous.comp_continuousOn (contDiffOn_unifZeta (n := 0)).continuousOn)
  have heq : ∀ y : ℝ, 0 < y → y ≠ 1 → ucBh k y = (unifBc k (unifZeta y) : ℂ) := fun y hy hy1 => by
    rw [ucBh_eq (Or.inl (by simpa using hy)) (by exact_mod_cast hy1), ucB, ucFun_ofReal _ hy hy1,
      unifBc_eq (unifZeta_ne_zero_of_ne_one hy hy1), unifB]
  rcases eq_or_ne x 1 with rfl | hx1
  · have h1 := (hcont1.continuousAt (Ioi_mem_nhds one_pos)).tendsto
    have h2 := (hcont2.continuousAt (Ioi_mem_nhds one_pos)).tendsto
    refine tendsto_nhds_unique (h1.mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ)))
      ((h2.mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds]
      with y hy1 hy0
    exact (heq y hy0 hy1).symm
  · exact heq x hx hx1


theorem dOp_ucAh_ofReal (k : ℕ) {x : ℝ} (hx : 0 < x) :
    dOp (ucAh k) x = ((deriv (unifAc k) (unifZeta x) : ℝ) : ℂ) :=
  dOp_ofReal (differentiableOn_ucAh k) hx
    (by filter_upwards [eventually_gt_nhds hx] with y hy using ucAh_ofReal k hy)
    ((contDiff_unifAc k).differentiable (by simp) _).hasDerivAt

theorem dOp_ucBh_ofReal (k : ℕ) {x : ℝ} (hx : 0 < x) :
    dOp (ucBh k) x = ((deriv (unifBc k) (unifZeta x) : ℝ) : ℂ) :=
  dOp_ofReal (differentiableOn_ucBh k) hx
    (by filter_upwards [eventually_gt_nhds hx] with y hy using ucBh_ofReal k hy)
    ((contDiff_unifBc k).differentiable (by simp) _).hasDerivAt

theorem cN_sq {ν : ℝ} (hν : 0 < ν) : cN ν ^ 2 = ((ν ^ (4 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [cN, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num

theorem cN_mul_zetaCut_ofReal {ν x : ℝ} (hx : 0 < x) :
    cN ν * zetaCut x = ((ν ^ (2 / 3 : ℝ) * unifZeta x : ℝ) : ℂ) := by
  rw [cN, zetaCut_ofReal hx]; push_cast; ring

theorem sumAc_ofReal {ν : ℝ} (hν : 0 < ν) {A : ℕ → ℂ → ℂ} {Ar : ℕ → ℝ → ℝ} (n : ℕ) {x : ℝ}
    (hA : ∀ s, A s x = (Ar s (unifZeta x) : ℂ)) :
    sumAc A (cN ν) n x = (sumA Ar ν n (unifZeta x) : ℂ) := by
  simp only [sumAc, sumA, cN_cube hν, hA]
  push_cast
  refine Finset.sum_congr rfl fun s _ => by rw [← pow_mul]

theorem sumBc_ofReal {ν : ℝ} (hν : 0 < ν) {B : ℕ → ℂ → ℂ} {Br : ℕ → ℝ → ℝ} (n : ℕ) {x : ℝ}
    (hB : ∀ s, B s x = (Br s (unifZeta x) : ℂ)) :
    sumBc B (cN ν) n x = (sumB Br ν n (unifZeta x) : ℂ) := by
  simp only [sumBc, sumB, cN_cube hν, cN_sq hν, hB]
  push_cast
  refine Finset.sum_congr rfl fun s _ => by rw [← pow_mul]

/-- **`W_n` on `(0, ∞)`** is the real truncated expansion. -/
theorem apprW_ofReal {ν : ℝ} (hν : 0 < ν) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    apprW ν n x = ((Airy.Ai (ν ^ (2 / 3 : ℝ) * unifZeta x) * sumA unifAc ν n (unifZeta x) +
      Airy.AiD (ν ^ (2 / 3 : ℝ) * unifZeta x) * sumB unifBc ν n (unifZeta x) : ℝ) : ℂ) := by
  rw [apprW, cN_mul_zetaCut_ofReal hx, airyAi_ofReal, airyAiD_ofReal,
    sumAc_ofReal hν n (fun s => ucAh_ofReal s hx), sumBc_ofReal hν n (fun s => ucBh_ofReal s hx)]
  push_cast; ring

/-- **`DW_n` on `(0, ∞)`** is the real derivative of the truncated expansion. -/
theorem apprW1_ofReal {ν : ℝ} (hν : 0 < ν) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    apprW1 ν n x = ((Airy.Ai (ν ^ (2 / 3 : ℝ) * unifZeta x) *
        (sumA (fun s => deriv (unifAc s)) ν n (unifZeta x) +
          ν ^ (4 / 3 : ℝ) * unifZeta x * sumB unifBc ν n (unifZeta x)) +
      Airy.AiD (ν ^ (2 / 3 : ℝ) * unifZeta x) *
        (ν ^ (2 / 3 : ℝ) * sumA unifAc ν n (unifZeta x) +
          sumB (fun s => deriv (unifBc s)) ν n (unifZeta x)) : ℝ) : ℂ) := by
  rw [apprW1, cN_mul_zetaCut_ofReal hx, airyAi_ofReal, airyAiD_ofReal,
    sumAc_ofReal hν n (fun s => dOp_ucAh_ofReal s hx), sumAc_ofReal hν n (fun s => ucAh_ofReal s hx),
    sumBc_ofReal hν n (fun s => ucBh_ofReal s hx),
    sumBc_ofReal hν n (fun s => dOp_ucBh_ofReal s hx), cN_sq hν, zetaCut_ofReal hx]
  simp only [cN]
  push_cast; ring

/-! ### The boundary terms -/

theorem besselYc_dOp_ofReal {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    dOp (besselYc ν) x = (besselWJd ν (unifZeta x) : ℂ) :=
  dOp_ofReal (differentiableOn_besselYc hν) hx
    (by filter_upwards [eventually_gt_nhds hx] with y hy using besselYc_ofReal hν hy)
    (besselWJ_ode hν _).1

theorem norm_cxW {ν : ℝ} (hν : 0 < ν) : ‖cxW ν‖ = ν ^ (2 / 3 : ℝ) / (2 * π) := by
  rw [cxW, norm_div, norm_mul, cN, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show (-(π * I / 6)) = ((-(π / 6) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_omegaA : ‖omegaA‖ = 1 := cx_norm_cexp_two_pi_third

/-- **The boundary Wronskians at the real end `x ∈ (0, 1)` are `O(ν^{1−2n})`**, with
`Λ = √2ν^{−1/3}(1 + δ)` and `δ` from `besselWJ_eq`; the `B`-term includes `F(x)^{−2ν}`. -/
theorem cx_boundary_terms {n : ℕ} (hn : 1 ≤ n) : ∃ Cβ Cδ ν₀ : ℝ, 0 ≤ Cβ ∧ 1 ≤ ν₀ ∧
    ∀ ν ≥ ν₀, ∃ δ : ℝ, |δ| ≤ Cδ / ν ^ (2 * n - 1) ∧ |δ| ≤ 1 / 2 ∧ ∀ x : ℝ, 0 < x → x < 1 →
      ‖(errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) : ℝ) : ℂ) x *
            (cN ν * omegaA * airyAiD (cN ν * zetaCut x * omegaA)) -
          errE1 ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) : ℝ) : ℂ) x *
            airyAi (cN ν * zetaCut x * omegaA)) / cxW ν‖ ≤ Cβ / ν ^ (2 * n - 1) ∧
      ‖(errE1 ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) : ℝ) : ℂ) x * airyAi (cN ν * zetaCut x) -
          errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) : ℝ) : ℂ) x *
            (cN ν * airyAiD (cN ν * zetaCut x))) / cxW ν‖ * ((kapF x ^ ν)⁻¹) ^ 2 ≤
        Cβ / ν ^ (2 * n - 1) := by
  obtain ⟨C, ν₀, hC0, hν₀, hWJeq⟩ := besselWJ_eq hn
  obtain ⟨Ce, hCe, heW⟩ := eAi_le_weight
  obtain ⟨CD, hCD, hDW⟩ := envAiD_le_weight
  obtain ⟨C₁, hC₁, h₁⟩ := airyAi_weighted
  obtain ⟨CA, hCA, hAD⟩ := airyAiD_weighted
  obtain ⟨C₂, hC₂, h₂⟩ := airy_partner_weighted
  refine ⟨2 * π * C * (Ce * C₂ + CD * C₂ + CD * C₁ + Ce * CA), C, max ν₀ (2 * C + 1),
    by positivity, le_max_of_le_left hν₀, fun ν hν => ?_⟩
  have hν0' : ν₀ ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := hν₀.trans hν0'
  have hνpos : 0 < ν := by linarith
  obtain ⟨W, W', δ, hδ, hWJ, hb1, hWd, hb2⟩ := hWJeq ν hν0'
  set N := ν ^ (2 * n - 1)
  have hN : ν ≤ N := le_self_pow₀ hν1 (by omega)
  have hNpos : 0 < N := by linarith
  have hδ2 : |δ| ≤ 1 / 2 := by
    refine hδ.trans ?_
    have h2C : 2 * C + 1 ≤ ν := (le_max_right _ _).trans hν
    rw [div_le_iff₀ hNpos]; nlinarith
  refine ⟨δ, hδ, hδ2, fun x hx0 hx1 => ?_⟩
  set ζ₁ := unifZeta x
  have hζ₁ : 0 < ζ₁ := by
    have := strictAntiOn_unifZeta (show x ∈ Ioi (0 : ℝ) from hx0) (show (1 : ℝ) ∈ Ioi 0 from one_pos)
      hx1
    rwa [unifZeta_one] at this
  set c := ν ^ (2 / 3 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hνpos _
  set u := c * ζ₁
  have hu : 0 ≤ u := by positivity
  set Λr := √2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ)
  have hΛ : Λr ≠ 0 := by
    have : 0 < 1 + δ := by linarith [neg_abs_le δ]
    simp only [Λr]; positivity
  -- the real error and its derivative
  set e := W ζ₁ - (Airy.Ai u * sumA unifAc ν n ζ₁ + Airy.AiD u * sumB unifBc ν n ζ₁)
  set e₁ := W' ζ₁ - (Airy.Ai u * (sumA (fun s => deriv (unifAc s)) ν n ζ₁ +
      ν ^ (4 / 3 : ℝ) * ζ₁ * sumB unifBc ν n ζ₁) +
    Airy.AiD u * (c * sumA unifAc ν n ζ₁ + sumB (fun s => deriv (unifBc s)) ν n ζ₁))
  have hE : errE ν n (Λr : ℂ) x = (e : ℂ) := by
    rw [errE, besselYc_ofReal hνpos hx0, apprW_ofReal hνpos n hx0, hWJ,
      show ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) * W (unifZeta x) : ℝ) : ℂ) =
        (Λr : ℂ) * (W ζ₁ : ℂ) by simp only [Λr, ζ₁]; push_cast; ring,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hΛ)]
    simp only [e, u, c, ζ₁]
    push_cast; ring
  have hWd' : besselWJd ν ζ₁ = Λr * W' ζ₁ := by
    have h1 := (besselWJ_ode hνpos ζ₁).1
    have h2 : HasDerivAt (besselWJ ν) (Λr * W' ζ₁) ζ₁ := by
      have := (hWd ζ₁).const_mul Λr
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        simp only [Λr]; rw [hWJ])
    exact h1.unique h2
  have hE1 : errE1 ν n (Λr : ℂ) x = (e₁ : ℂ) := by
    rw [errE1, besselYc_dOp_ofReal hνpos hx0, apprW1_ofReal hνpos n hx0, hWd', ofReal_mul,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hΛ)]
    simp only [e₁, u, c, ζ₁]
    push_cast; ring
  have hu' : cN ν * zetaCut x = (u : ℂ) := cN_mul_zetaCut_ofReal hx0
  rw [hE, hE1, hu']
  -- weights
  set w := (1 + u) ^ (1 / 4 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos (by linarith) _
  have hwi : (1 + u) ^ (-(1 / 4 : ℝ)) = w⁻¹ := Real.rpow_neg (by linarith) _
  set E := Real.exp (airyZeta (u : ℂ)).re
  have hEp : 0 < E := Real.exp_pos _
  have hEi : Real.exp (-(airyZeta (u : ℂ)).re) = E⁻¹ := by rw [Real.exp_neg]
  have hnu : ‖(u : ℂ)‖ = u := norm_ofReal_nonneg hu
  have harg : arg (u : ℂ) ≤ 0 := by rw [Complex.arg_ofReal_of_nonneg hu]
  -- the six bounds
  have be : |e| ≤ C / N * (Ce * w⁻¹ * E⁻¹) := by
    refine (hb1 ζ₁).trans ?_
    have := heW u hu; rw [hwi, hEi] at this
    gcongr
  have be₁ : |e₁| ≤ C * c / N * (CD * w * E⁻¹) := by
    have := hb2 ζ₁
    simp only [e₁, c, u] at this ⊢
    refine this.trans ?_
    have h := hDW u hu; rw [hEi] at h
    gcongr
  have bP0 : ‖airyAi ((u : ℂ) * omegaA)‖ ≤ C₂ * w⁻¹ * E := by
    have := ((h₂ (u : ℂ)).1 harg).1; rw [hnu, hwi] at this; exact this
  have bP1 : ‖airyAiD ((u : ℂ) * omegaA)‖ ≤ C₂ * w * E := by
    have := ((h₂ (u : ℂ)).1 harg).2; rw [hnu] at this; exact this
  have bA0 : ‖airyAi (u : ℂ)‖ ≤ C₁ * w⁻¹ * E⁻¹ := by
    have := h₁ (u : ℂ); rw [hnu, hwi, hEi] at this; exact this
  have bA1 : ‖airyAiD (u : ℂ)‖ ≤ CA * w * E⁻¹ := by
    have := hAD (u : ℂ); rw [hnu, hEi] at this; exact this
  have hW : ‖cxW ν‖ = c / (2 * π) := norm_cxW hνpos
  have hcω : ‖cN ν * omegaA‖ = c := by
    rw [norm_mul, norm_omegaA, mul_one, cN, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcN : ‖cN ν‖ = c := by rw [cN, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hFx : kapF x ^ ν = E⁻¹ := by
    have := exp_neg_re_airyZeta_scaled hνpos (z := x) (Or.inr ⟨by simp, by simpa using hx0,
      by simpa using hx1⟩)
    rw [← this, ← hEi, ← hu']; rfl
  have hwE : w * w⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
  have hEE : E * E⁻¹ = 1 := mul_inv_cancel₀ hEp.ne'
  have hπ := Real.pi_pos
  constructor
  · rw [norm_div, hW, div_le_iff₀ (by positivity)]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcN, norm_omegaA, mul_one]
    have t1 : |e| * (c * ‖airyAiD ((u : ℂ) * omegaA)‖) ≤ C / N * Ce * C₂ * c := by
      calc |e| * (c * ‖airyAiD ((u : ℂ) * omegaA)‖) ≤ (C / N * (Ce * w⁻¹ * E⁻¹)) *
            (c * (C₂ * w * E)) := by gcongr
        _ = C / N * Ce * C₂ * c * (w * w⁻¹) * (E * E⁻¹) := by ring
        _ = _ := by rw [hwE, hEE]; ring
    have t2 : |e₁| * ‖airyAi ((u : ℂ) * omegaA)‖ ≤ C * c / N * CD * C₂ := by
      calc |e₁| * ‖airyAi ((u : ℂ) * omegaA)‖ ≤ (C * c / N * (CD * w * E⁻¹)) *
            (C₂ * w⁻¹ * E) := by gcongr
        _ = C * c / N * CD * C₂ * (w * w⁻¹) * (E * E⁻¹) := by ring
        _ = _ := by rw [hwE, hEE]; ring
    have hgoal : C / N * Ce * C₂ * c + C * c / N * CD * C₂ ≤
        2 * π * C * (Ce * C₂ + CD * C₂ + CD * C₁ + Ce * CA) / N * (c / (2 * π)) := by
      rw [show 2 * π * C * (Ce * C₂ + CD * C₂ + CD * C₁ + Ce * CA) / N * (c / (2 * π)) =
        C / N * c * (Ce * C₂ + CD * C₂ + CD * C₁ + Ce * CA) by field_simp]
      have : 0 ≤ C / N * c * (CD * C₁ + Ce * CA) := by positivity
      linarith [this, show C / N * c * (Ce * C₂ + CD * C₂ + CD * C₁ + Ce * CA) =
        C / N * Ce * C₂ * c + C * c / N * CD * C₂ + C / N * c * (CD * C₁ + Ce * CA) by ring]
    linarith
  · rw [norm_div, hW, hFx, inv_inv]
    have hB : ‖(e₁ : ℂ) * airyAi (u : ℂ) - (e : ℂ) * (cN ν * airyAiD (u : ℂ))‖ ≤
        C * c / N * CD * C₁ * E⁻¹ ^ 2 + C / N * Ce * CA * c * E⁻¹ ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcN]
      have t3 : |e₁| * ‖airyAi (u : ℂ)‖ ≤ C * c / N * CD * C₁ * E⁻¹ ^ 2 := by
        calc |e₁| * ‖airyAi (u : ℂ)‖ ≤ (C * c / N * (CD * w * E⁻¹)) * (C₁ * w⁻¹ * E⁻¹) := by
              gcongr
          _ = C * c / N * CD * C₁ * (w * w⁻¹) * E⁻¹ ^ 2 := by ring
          _ = _ := by rw [hwE]; ring
      have t4 : |e| * (c * ‖airyAiD (u : ℂ)‖) ≤ C / N * Ce * CA * c * E⁻¹ ^ 2 := by
        calc |e| * (c * ‖airyAiD (u : ℂ)‖) ≤ (C / N * (Ce * w⁻¹ * E⁻¹)) * (c * (CA * w * E⁻¹)) := by
              gcongr
          _ = C / N * Ce * CA * c * (w * w⁻¹) * E⁻¹ ^ 2 := by ring
          _ = _ := by rw [hwE]; ring
      linarith
    have hE2 : E⁻¹ ^ 2 * E ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hEp.ne', one_pow]
    calc ‖(e₁ : ℂ) * airyAi (u : ℂ) - (e : ℂ) * (cN ν * airyAiD (u : ℂ))‖ / (c / (2 * π)) * E ^ 2
        ≤ (C * c / N * CD * C₁ * E⁻¹ ^ 2 + C / N * Ce * CA * c * E⁻¹ ^ 2) / (c / (2 * π)) * E ^ 2 := by
          gcongr
      _ = 2 * π * C * (CD * C₁ + Ce * CA) / N * (E⁻¹ ^ 2 * E ^ 2) := by field_simp
      _ ≤ 2 * π * C * (Ce * C₂ + CD * C₂ + CD * C₁ + Ce * CA) / N := by
          rw [hE2, mul_one]; gcongr; linarith [mul_pos hCe hC₂, mul_pos hCD hC₂]

end Azurite.DLMF
