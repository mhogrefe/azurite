/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section40Prod
public import Azurite.Texts.DLMF.Chapter10.Section40Real
public import Azurite.Texts.DLMF.Chapter10.Section63

@[expose] public section

/-!
# DLMF §10.67: Kelvin functions, asymptotic expansions for large argument

Each expansion is stated for every truncation `n`, with a remainder `ρ`, `|ρ| ≤ C/xⁿ` for `x ≥ X`.

* **(i)** By 10.34.3, `ber_ν x + i bei_ν x = Φ(x) + (i/π)e^{2νπi}(ker_ν x + i kei_ν x)`, where `Φ` is a multiple of
  `K_ν(xe^{−3πi/4})`; so with the terms in `ker_ν`, `kei_ν` of 10.67.3–4, 10.67.7–8 included, the expansions are those of `K_ν`
  on the rays `ph z = ¼π`, `−¾π` (10.40.2, 10.40.4 on the logarithmic surface). `kelvin_small`: these terms are
  exponentially small compared with the others, and can be neglected.
* **(ii)** With `W = A e^{iφ}(S + ρ)`, `W′ = ±A e^{i(φ+π/4)}(T + τ)`: `p = |W|²`, `r + iq = W̄W′`, `s = |W′|²`. `S`, `T` are polynomials
  in `±1/x` with the same coefficients for `ber, bei` (`+`) and `ker, kei` (`−`).
-/

open Complex Filter Topology Finset
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Preliminaries -/

/-- `b_k(ν)` as a real number. -/
noncomputable def hankelBr (ν : ℝ) (k : ℕ) : ℝ := (hankelB ν k).re

theorem hankelBr_ofReal (ν : ℝ) (k : ℕ) : ((hankelBr ν k : ℝ) : ℂ) = hankelB ν k := by
  refine conj_eq_iff_re.1 ?_
  rcases k with _ | k
  · simp [hankelB]
  · simp only [hankelB, map_div₀, map_mul, map_prod, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one, conj_ofReal]

/-- The phase factor of `K_ν` on the ray `ph z = α`: `(π/(2z))^{½}e^{−z}`, `z = xe^{iα}`. -/
theorem besselKPre_ray (α : ℝ) {x : ℝ} (hx : 0 < x) : besselKPre (Real.log x + α * I) =
    ((√(π / (2 * x)) * Real.exp (-(x * Real.cos α)) : ℝ) : ℂ) * cexp ((-(α / 2) - x * Real.sin α : ℝ) * I) := by
  have hp := Real.pi_pos
  have e1 : cexp (-(((Real.log x : ℂ) + α * I) / 2)) = (((√x)⁻¹ : ℝ) : ℂ) * cexp ((-(α / 2) : ℝ) * I) := by
    rw [show -(((Real.log x : ℂ) + α * I) / 2) = ((Real.log x * -(1 / 2) : ℝ) : ℂ) + ((-(α / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have e2 : cexp (-cexp ((Real.log x : ℂ) + α * I)) =
      ((Real.exp (-(x * Real.cos α)) : ℝ) : ℂ) * cexp ((-(x * Real.sin α) : ℝ) * I) := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hx, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e3 : √(π / (2 * x)) = √(π / 2) * (√x)⁻¹ := by
    rw [← div_div, Real.sqrt_div (by positivity), div_eq_mul_inv]
  rw [besselKPre, e1, e2, e3, show -(α / 2) - x * Real.sin α = -(α / 2) + -(x * Real.sin α) by ring, ofReal_add, add_mul,
    Complex.exp_add]
  push_cast; ring

/-- `K_ν` and `K_ν′` on the ray `ph z = α` of the logarithmic surface, `|α| ≤ π`, real `ν`. -/
theorem besselK_ray_expansion (ν : ℝ) {α : ℝ} (hα : |α| ≤ π) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ σ : ℂ,
    ‖ρ‖ ≤ C / x ^ n ∧ ‖σ‖ ≤ C / x ^ n ∧
    besselKL ν (Real.log x + α * I) = besselKPre (Real.log x + α * I) *
      (∑ k ∈ range n, ((hankelAr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * α) : ℝ) * I) + ρ) ∧
    besselKDL ν (Real.log x + α * I) = -(besselKPre (Real.log x + α * I) *
      (∑ k ∈ range n, ((hankelBr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * α) : ℝ) * I) + σ)) := by
  have hp := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_40_2 ν (δ := π / 2) (by positivity) le_rfl n
  obtain ⟨D, R', h'⟩ := dlmf_10_40_4 ν (δ := π / 2) (by positivity) le_rfl n
  refine ⟨max C (|D| + |hankelBr ν n|), max 1 (max (Real.exp R) (Real.exp R')), by positivity, fun x hX => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hX
  have hx : 0 < x := one_pos.trans_le hx1
  have him : ((Real.log x : ℂ) + α * I).im = α := by simp
  have hre : ((Real.log x : ℂ) + α * I).re = Real.log x := by simp
  have l1 : R ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
  have l2 : R' ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hpow (m : ℕ) : Real.exp (-(m * Real.log x)) = 1 / x ^ m := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hx, one_div]
  have hs (c : ℝ) (k : ℕ) : (c : ℂ) * cexp (-(k : ℂ) * (Real.log x + α * I)) =
      ((c / x ^ k : ℝ) : ℂ) * cexp ((-(k * α) : ℝ) * I) := by
    rw [show -(k : ℂ) * (Real.log x + α * I) = ((-(k * Real.log x) : ℝ) : ℂ) + ((-(k * α) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, ← ofReal_exp, hpow, div_eq_mul_one_div c, ofReal_mul]; ring
  obtain ⟨ρ, a1, a2⟩ := h _ (by rw [him]; linarith) (by rwa [hre])
  obtain ⟨σ, b1, b2⟩ := h' _ (by rw [him]; linarith) (by rwa [hre])
  rw [hre, hpow] at a1 b1
  refine ⟨ρ, ((hankelBr ν n / x ^ n : ℝ) : ℂ) * cexp ((-(n * α) : ℝ) * I) + σ, ?_, ?_, ?_, ?_⟩
  · refine a1.trans ?_
    rw [mul_one_div]; gcongr; exact le_max_left _ _
  · have c1 : ‖σ‖ ≤ |D| / x ^ n := by
      refine b1.trans ?_
      rw [mul_one_div]
      exact (div_le_div_of_nonneg_right (le_abs_self D) (by positivity)).trans
        (div_le_div_of_nonneg_left (abs_nonneg D) (by positivity) (pow_le_pow_right₀ hx1 n.le_succ))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx n)]
    calc _ ≤ |hankelBr ν n| / x ^ n + |D| / x ^ n := by gcongr
      _ = (|D| + |hankelBr ν n|) / x ^ n := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · rw [a2]; congr 2
    exact sum_congr rfl fun k _ => by rw [← hankelAr_ofReal, hs]
  · rw [b2, sum_range_succ, ← hankelBr_ofReal ν n, hs, add_assoc]; congr 3
    exact sum_congr rfl fun k _ => by rw [← hankelBr_ofReal, hs]

/-- `cos(¼π) = sin(¼π) = 1/√2`. -/
theorem cos_sin_quarter : Real.cos (π / 4) = 1 / √2 ∧ Real.sin (π / 4) = 1 / √2 ∧
    Real.cos (-(3 * π / 4)) = -(1 / √2) ∧ Real.sin (-(3 * π / 4)) = -(1 / √2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : √2 / 2 = 1 / √2 := by rw [div_eq_div_iff (by norm_num) h2.ne', hs]; norm_num
  refine ⟨by rw [Real.cos_pi_div_four, e], by rw [Real.sin_pi_div_four, e], ?_, ?_⟩
  · rw [Real.cos_neg, show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four, e]
  · rw [Real.sin_neg, show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four, e]

/-! ### Complex form -/

/-- The derivative of `ber_ν + i bei_ν`. -/
noncomputable def kelvinJD (ν x : ℝ) : ℂ :=
  ((1 / √2 : ℝ) * (1 - I) * kelvinJ (ν + 1) x + (ν / x : ℝ) * kelvinJ ν x)

theorem hasDerivAt_kelvinJ (ν : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (kelvinJ ν) (kelvinJD ν x) x := (kelvinJ_rec ν hx).2

/-- `ber_ν x + i bei_ν x` without the exponentially small part. -/
noncomputable def kelvinPhi (ν x : ℝ) : ℂ := kelvinJ ν x - I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinK ν x

/-- Its derivative. -/
noncomputable def kelvinPhiD (ν x : ℝ) : ℂ := kelvinJD ν x - I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinKD ν x

theorem kelvinK_eq_ray (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinK ν x = cexp ((-(ν * π / 2) : ℝ) * I) * besselKL ν (Real.log x + (π / 4 : ℝ) * I) ∧
    kelvinKD ν x = cexp ((-(ν * π / 2) + π / 4 : ℝ) * I) * besselKDL ν (Real.log x + (π / 4 : ℝ) * I) := by
  obtain ⟨-, -, -, -, h, -, -⟩ := kelvin_L ν hx
  have e : (((π / 4 : ℝ) : ℂ)) = π / 4 := by push_cast; rfl
  have e1 : cexp ((-(ν * π / 2) : ℝ) * I) = cexp (-(ν * π * I / 2)) := by congr 1; push_cast; ring
  constructor
  · rw [kelvinK, h, e, e1]
  · rw [kelvinKD, deriv_besselK_eq_KDL _ (ray_mem_slitPlane hx), (kelvin_ray_log hx).1, e, ofReal_add, add_mul, Complex.exp_add,
      e1, e]
    ring

theorem kelvinPhi_eq_ray (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinPhi ν x = -(I / π * cexp ((ν * π / 2 : ℝ) * I)) * besselKL ν (Real.log x + (-(3 * π / 4) : ℝ) * I) := by
  have h1 := (dlmf_10_61_1 ν hx.le).2.2.1
  obtain ⟨-, -, c, -, -, -, -⟩ := kelvin_L ν hx
  have h2 := (dlmf_10_34_3 ν (Real.log x + π / 4 * I) 0).2
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.exp_zero, one_mul, zero_add] at h2
  rw [kelvinBer_add_bei, c, h2] at h1
  rw [kelvinPhi, h1, (kelvinK_eq_ray ν hx).1,
    show (Real.log x : ℂ) + π / 4 * I - π * I = Real.log x + (-(3 * π / 4) : ℝ) * I by push_cast; ring,
    show (((π / 4 : ℝ) : ℂ)) = π / 4 by push_cast; rfl,
    show cexp (ν * π * I / 2) = cexp ((ν * π / 2 : ℝ) * I) by congr 1; push_cast; ring]
  have e : cexp ((2 * ν * π : ℝ) * I) * cexp ((-(ν * π / 2) : ℝ) * I) = cexp ((ν * π / 2 : ℝ) * I) * cexp (ν * π * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (-(I / π * besselKL ν (Real.log x + π / 4 * I))) * e

theorem kelvinPhiD_eq_ray (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinPhiD ν x = -(I / π * cexp ((ν * π / 2 - 3 * π / 4 : ℝ) * I)) * besselKDL ν (Real.log x + (-(3 * π / 4) : ℝ) * I) := by
  have h1 : HasDerivAt (kelvinPhi ν) (kelvinPhiD ν x) x :=
    (hasDerivAt_kelvinJ ν hx).sub (((kelvinJet_K ν x hx).1).const_mul _)
  have hl : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) + (-(3 * π / 4) : ℝ) * I) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp.add_const _
  have h2 := ((differentiable_besselKL ν _).hasDerivAt.comp x hl).const_mul (-(I / π * cexp ((ν * π / 2 : ℝ) * I)))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hx] with t ht using kelvinPhi_eq_ray ν ht))
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have e1 : cexp (-((Real.log x : ℂ) + (-(3 * π / 4) : ℝ) * I)) = ((x⁻¹ : ℝ) : ℂ) * cexp ((3 * π / 4 : ℝ) * I) := by
    rw [neg_add, Complex.exp_add, ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log hx]; congr 2; push_cast; ring
  have e2 : cexp ((ν * π / 2 - 3 * π / 4 : ℝ) * I) * cexp ((3 * π / 4 : ℝ) * I) = cexp ((ν * π / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h3, besselKDL, e1, ← e2]; ring

/-- `√(π/(2x))/π = 1/√(2πx)`. -/
theorem sqrt_pre_div_pi {x : ℝ} (hx : 0 < x) : √(π / (2 * x)) / π = 1 / √(2 * π * x) := by
  have hp := Real.pi_pos
  rw [div_eq_div_iff hp.ne' (by positivity), ← Real.sqrt_mul (by positivity), show π / (2 * x) * (2 * π * x) = π ^ 2 by
    field_simp, Real.sqrt_sq hp.le, one_mul]

/-- The four expansions in complex form. -/
theorem kelvin_expansion (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ₁ ρ₂ ρ₃ ρ₄ : ℂ,
    (‖ρ₁‖ ≤ C / x ^ n ∧ ‖ρ₂‖ ≤ C / x ^ n ∧ ‖ρ₃‖ ≤ C / x ^ n ∧ ‖ρ₄‖ ≤ C / x ^ n) ∧
    kelvinK ν x = ((Real.exp (-(x / √2)) * √(π / (2 * x)) : ℝ) : ℂ) * cexp ((-(x / √2 + (ν / 2 + 1 / 8) * π) : ℝ) * I) *
      (∑ k ∈ range n, ((hankelAr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * (π / 4)) : ℝ) * I) + ρ₁) ∧
    kelvinKD ν x = -(((Real.exp (-(x / √2)) * √(π / (2 * x)) : ℝ) : ℂ) * cexp ((-(x / √2 + (ν / 2 - 1 / 8) * π) : ℝ) * I) *
      (∑ k ∈ range n, ((hankelBr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * (π / 4)) : ℝ) * I) + ρ₂)) ∧
    kelvinPhi ν x = ((Real.exp (x / √2) / √(2 * π * x) : ℝ) : ℂ) * cexp ((x / √2 + (ν / 2 - 1 / 8) * π : ℝ) * I) *
      (∑ k ∈ range n, ((hankelAr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * -(3 * π / 4)) : ℝ) * I) + ρ₃) ∧
    kelvinPhiD ν x = ((Real.exp (x / √2) / √(2 * π * x) : ℝ) : ℂ) * cexp ((x / √2 + (ν / 2 + 1 / 8) * π : ℝ) * I) *
      (∑ k ∈ range n, ((hankelBr ν k / x ^ k : ℝ) : ℂ) * cexp ((-(k * -(3 * π / 4)) : ℝ) * I) + ρ₄) := by
  have hp := Real.pi_pos
  obtain ⟨C, X, hX, h⟩ := besselK_ray_expansion ν (α := π / 4) (by rw [abs_of_pos (by positivity)]; linarith) n
  obtain ⟨D, Y, hY, h'⟩ := besselK_ray_expansion ν (α := -(3 * π / 4)) (by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith) n
  obtain ⟨c1, s1, c2, s2⟩ := cos_sin_quarter
  refine ⟨max C D, max X Y, lt_max_of_lt_left hX, fun x hx => ?_⟩
  have hx0 : 0 < x := (lt_max_of_lt_left hX).trans_le hx
  obtain ⟨ρ₁, ρ₂, a1, a2, a3, a4⟩ := h x ((le_max_left _ _).trans hx)
  obtain ⟨ρ₃, ρ₄, b1, b2, b3, b4⟩ := h' x ((le_max_right _ _).trans hx)
  have mC : C / x ^ n ≤ max C D / x ^ n := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have mD : D / x ^ n ≤ max C D / x ^ n := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨ρ₁, ρ₂, ρ₃, ρ₄, ⟨a1.trans mC, a2.trans mC, b1.trans mD, b2.trans mD⟩, ?_, ?_, ?_, ?_⟩
  · rw [(kelvinK_eq_ray ν hx0).1, a3, besselKPre_ray _ hx0, c1, s1]
    have e : cexp ((-(ν * π / 2) : ℝ) * I) * cexp ((-(π / 4 / 2) - x * (1 / √2) : ℝ) * I) =
        cexp ((-(x / √2 + (ν / 2 + 1 / 8) * π) : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e, mul_one_div, mul_comm (√(π / (2 * x)))]; ring
  · rw [(kelvinK_eq_ray ν hx0).2, a4, besselKPre_ray _ hx0, c1, s1]
    have e : cexp ((-(ν * π / 2) + π / 4 : ℝ) * I) * cexp ((-(π / 4 / 2) - x * (1 / √2) : ℝ) * I) =
        cexp ((-(x / √2 + (ν / 2 - 1 / 8) * π) : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e, mul_one_div, mul_comm (√(π / (2 * x)))]; ring
  · rw [kelvinPhi_eq_ray ν hx0, b3, besselKPre_ray _ hx0, c2, s2]
    have e : -(I * (cexp ((ν * π / 2 : ℝ) * I) * cexp ((-(-(3 * π / 4) / 2) - x * -(1 / √2) : ℝ) * I))) =
        cexp ((x / √2 + (ν / 2 - 1 / 8) * π : ℝ) * I) := by
      rw [← Complex.exp_add, ← neg_mul, show -I = cexp ((-(π / 2) : ℝ) * I) by
        rw [ofReal_neg, neg_mul, Complex.exp_neg, show (((π / 2 : ℝ) : ℂ)) * I = π / 2 * I by push_cast; ring,
          Complex.exp_pi_div_two_mul_I, inv_I], ← Complex.exp_add]
      congr 1; push_cast; ring
    have e2 : Real.exp (x / √2) / √(2 * π * x) = √(π / (2 * x)) * Real.exp (-(x * -(1 / √2))) / π := by
      rw [show -(x * -(1 / √2)) = x / √2 by ring, div_eq_mul_one_div, ← sqrt_pre_div_pi hx0]; ring
    rw [← e, e2, ofReal_div (√(π / (2 * x)) * Real.exp (-(x * -(1 / √2)))) π]; ring
  · rw [kelvinPhiD_eq_ray ν hx0, b4, besselKPre_ray _ hx0, c2, s2]
    have e : I * (cexp ((ν * π / 2 - 3 * π / 4 : ℝ) * I) * cexp ((-(-(3 * π / 4) / 2) - x * -(1 / √2) : ℝ) * I)) =
        cexp ((x / √2 + (ν / 2 + 1 / 8) * π : ℝ) * I) := by
      rw [← Complex.exp_add]
      nth_rw 1 [show I = cexp ((π / 2 : ℝ) * I) by
        rw [show (((π / 2 : ℝ) : ℂ)) * I = π / 2 * I by push_cast; ring, Complex.exp_pi_div_two_mul_I]]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have e2 : Real.exp (x / √2) / √(2 * π * x) = √(π / (2 * x)) * Real.exp (-(x * -(1 / √2))) / π := by
      rw [show -(x * -(1 / √2)) = x / √2 by ring, div_eq_mul_one_div, ← sqrt_pre_div_pi hx0]; ring
    rw [← e, e2, ofReal_div (√(π / (2 * x)) * Real.exp (-(x * -(1 / √2)))) π]; ring

/-! ### (i) Real form -/

/-- Real and imaginary parts of `A e^{iφ}(∑ c_k e^{iθ_k} + ρ)`. -/
theorem polar_parts {W ρ : ℂ} {A φ : ℝ} {n : ℕ} {c θ : ℕ → ℝ}
    (h : W = (A : ℂ) * cexp (φ * I) * (∑ k ∈ range n, (c k : ℂ) * cexp (θ k * I) + ρ)) : ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ ‖ρ‖ ∧ |ρ₂| ≤ ‖ρ‖ ∧
    W.re = A * (∑ k ∈ range n, c k * Real.cos (φ + θ k) + ρ₁) ∧ W.im = A * (∑ k ∈ range n, c k * Real.sin (φ + θ k) + ρ₂) := by
  have hn : ‖cexp (φ * I) * ρ‖ = ‖ρ‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have e : W = (A : ℂ) * (∑ k ∈ range n, (c k : ℂ) * cexp ((φ + θ k : ℝ) * I) + cexp (φ * I) * ρ) := by
    rw [h, mul_assoc, mul_add, mul_sum]
    congr 2
    exact sum_congr rfl fun k _ => by rw [ofReal_add, add_mul, Complex.exp_add]; ring
  refine ⟨(cexp (φ * I) * ρ).re, (cexp (φ * I) * ρ).im, (abs_re_le_norm _).trans hn.le, (abs_im_le_norm _).trans hn.le, ?_, ?_⟩
  · rw [e, re_ofReal_mul, add_re, re_sum]; congr 2
    exact sum_congr rfl fun k _ => by rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  · rw [e, im_ofReal_mul, add_im, im_sum]; congr 2
    exact sum_congr rfl fun k _ => by rw [im_ofReal_mul, exp_ofReal_mul_I_im]

theorem deriv_kelvin (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kelvinBer ν) x = (kelvinJD ν x).re ∧ deriv (kelvinBei ν) x = (kelvinJD ν x).im ∧
    deriv (kelvinKer ν) x = (kelvinKD ν x).re ∧ deriv (kelvinKei ν) x = (kelvinKD ν x).im :=
  ⟨(reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_kelvinJ ν hx)).deriv,
    (imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_kelvinJ ν hx)).deriv,
    ((kelvinJet_K ν).parts hx).1.deriv, ((kelvinJet_K ν).parts hx).2.deriv⟩

/-- **DLMF 10.67.1**. -/
theorem dlmf_10_67_1 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    kelvinKer ν x = Real.exp (-(x / √2)) * √(π / (2 * x)) *
      (∑ k ∈ range n, hankelAr ν k / x ^ k * Real.cos (x / √2 + (ν / 2 + k / 4 + 1 / 8) * π) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨ρ, -, -, -, ⟨hρ, -, -, -⟩, e, -, -, -⟩ := h x hx
  obtain ⟨ρ₁, -, b, -, r, -⟩ := polar_parts e
  refine ⟨ρ₁, b.trans hρ, r.trans ?_⟩
  congr 2
  exact sum_congr rfl fun k _ => by rw [← Real.cos_neg]; congr 2; ring

/-- **DLMF 10.67.2**. -/
theorem dlmf_10_67_2 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    kelvinKei ν x = -(Real.exp (-(x / √2)) * √(π / (2 * x)) *
      (∑ k ∈ range n, hankelAr ν k / x ^ k * Real.sin (x / √2 + (ν / 2 + k / 4 + 1 / 8) * π) + ρ)) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨ρ, -, -, -, ⟨hρ, -, -, -⟩, e, -, -, -⟩ := h x hx
  obtain ⟨-, ρ₂, -, b, -, r⟩ := polar_parts e
  refine ⟨-ρ₂, by rw [abs_neg]; exact b.trans hρ, r.trans ?_⟩
  rw [← mul_neg, neg_add _ (-ρ₂), neg_neg, ← sum_neg_distrib]
  congr 2
  exact sum_congr rfl fun k _ => by
    rw [show -(x / √2 + (ν / 2 + 1 / 8) * π) + -(k * (π / 4)) = -(x / √2 + (ν / 2 + k / 4 + 1 / 8) * π) by ring,
      Real.sin_neg, mul_neg]

/-- The terms in `ker_ν`, `kei_ν` of 10.67.3–4, 10.67.7–8. -/
theorem small_parts (ν : ℝ) (z : ℂ) :
    (I / π * cexp ((2 * ν * π : ℝ) * I) * z).re = -(1 / π * (Real.sin (2 * ν * π) * z.re + Real.cos (2 * ν * π) * z.im)) ∧
    (I / π * cexp ((2 * ν * π : ℝ) * I) * z).im = 1 / π * (Real.cos (2 * ν * π) * z.re - Real.sin (2 * ν * π) * z.im) := by
  have e : I / π * cexp ((2 * ν * π : ℝ) * I) * z = ((1 / π : ℝ) : ℂ) * (I * (cexp ((2 * ν * π : ℝ) * I) * z)) := by
    push_cast; ring
  rw [e, re_ofReal_mul, im_ofReal_mul, I_mul_re, I_mul_im, mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  constructor <;> ring

/-- **DLMF 10.67.3**, with the exponentially small terms exact. -/
theorem dlmf_10_67_3 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    kelvinBer ν x = Real.exp (x / √2) / √(2 * π * x) *
      (∑ k ∈ range n, hankelAr ν k / x ^ k * Real.cos (x / √2 + (ν / 2 + 3 * k / 4 - 1 / 8) * π) + ρ) -
        1 / π * (Real.sin (2 * ν * π) * kelvinKer ν x + Real.cos (2 * ν * π) * kelvinKei ν x) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, ρ, -, ⟨-, -, hρ, -⟩, -, -, e, -⟩ := h x hx
  obtain ⟨ρ₁, -, b, -, r, -⟩ := polar_parts e
  refine ⟨ρ₁, b.trans hρ, ?_⟩
  rw [kelvinPhi, sub_re, (small_parts ν _).1, ← kelvinBer, ← kelvinKer, ← kelvinKei, sub_neg_eq_add, ← eq_sub_iff_add_eq] at r
  rw [r]; congr 3
  exact sum_congr rfl fun k _ => by congr 2; ring

/-- **DLMF 10.67.4**, with the exponentially small terms exact. -/
theorem dlmf_10_67_4 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    kelvinBei ν x = Real.exp (x / √2) / √(2 * π * x) *
      (∑ k ∈ range n, hankelAr ν k / x ^ k * Real.sin (x / √2 + (ν / 2 + 3 * k / 4 - 1 / 8) * π) + ρ) +
        1 / π * (Real.cos (2 * ν * π) * kelvinKer ν x - Real.sin (2 * ν * π) * kelvinKei ν x) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, ρ, -, ⟨-, -, hρ, -⟩, -, -, e, -⟩ := h x hx
  obtain ⟨-, ρ₂, -, b, -, r⟩ := polar_parts e
  refine ⟨ρ₂, b.trans hρ, ?_⟩
  rw [kelvinPhi, sub_im, (small_parts ν _).2, ← kelvinBei, ← kelvinKer, ← kelvinKei, sub_eq_iff_eq_add] at r
  rw [r]; congr 3
  exact sum_congr rfl fun k _ => by congr 2; ring

/-- **DLMF 10.67.5**. -/
theorem dlmf_10_67_5 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    deriv (kelvinKer ν) x = -(Real.exp (-(x / √2)) * √(π / (2 * x)) *
      (∑ k ∈ range n, hankelBr ν k / x ^ k * Real.cos (x / √2 + (ν / 2 + k / 4 - 1 / 8) * π) + ρ)) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, ρ, -, -, ⟨-, hρ, -, -⟩, -, e, -, -⟩ := h x hx
  obtain ⟨ρ₁, -, b, -, r, -⟩ := polar_parts (neg_eq_iff_eq_neg.2 e)
  refine ⟨ρ₁, b.trans hρ, ?_⟩
  rw [(deriv_kelvin ν (hX.trans_le hx)).2.2.1, ← neg_eq_iff_eq_neg, ← neg_re, r]
  congr 2
  exact sum_congr rfl fun k _ => by rw [← Real.cos_neg]; congr 2; ring

/-- **DLMF 10.67.6**. -/
theorem dlmf_10_67_6 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    deriv (kelvinKei ν) x = Real.exp (-(x / √2)) * √(π / (2 * x)) *
      (∑ k ∈ range n, hankelBr ν k / x ^ k * Real.sin (x / √2 + (ν / 2 + k / 4 - 1 / 8) * π) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, ρ, -, -, ⟨-, hρ, -, -⟩, -, e, -, -⟩ := h x hx
  obtain ⟨-, ρ₂, -, b, -, r⟩ := polar_parts (neg_eq_iff_eq_neg.2 e)
  refine ⟨-ρ₂, by rw [abs_neg]; exact b.trans hρ, ?_⟩
  rw [neg_im, neg_eq_iff_eq_neg] at r
  rw [(deriv_kelvin ν (hX.trans_le hx)).2.2.2, r, ← mul_neg, neg_add, ← sum_neg_distrib]
  congr 2
  exact sum_congr rfl fun k _ => by rw [← mul_neg, ← Real.sin_neg]; congr 2; ring

/-- **DLMF 10.67.7**, with the exponentially small terms exact. -/
theorem dlmf_10_67_7 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    deriv (kelvinBer ν) x = Real.exp (x / √2) / √(2 * π * x) *
      (∑ k ∈ range n, hankelBr ν k / x ^ k * Real.cos (x / √2 + (ν / 2 + 3 * k / 4 + 1 / 8) * π) + ρ) -
        1 / π * (Real.sin (2 * ν * π) * deriv (kelvinKer ν) x + Real.cos (2 * ν * π) * deriv (kelvinKei ν) x) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, -, ρ, ⟨-, -, -, hρ⟩, -, -, -, e⟩ := h x hx
  obtain ⟨ρ₁, -, b, -, r, -⟩ := polar_parts e
  refine ⟨ρ₁, b.trans hρ, ?_⟩
  obtain ⟨d1, -, d3, d4⟩ := deriv_kelvin ν (hX.trans_le hx)
  rw [kelvinPhiD, sub_re, (small_parts ν _).1, ← d1, ← d3, ← d4, sub_neg_eq_add, ← eq_sub_iff_add_eq] at r
  rw [r]; congr 3
  exact sum_congr rfl fun k _ => by congr 2; ring

/-- **DLMF 10.67.8**, with the exponentially small terms exact. -/
theorem dlmf_10_67_8 (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ n ∧
    deriv (kelvinBei ν) x = Real.exp (x / √2) / √(2 * π * x) *
      (∑ k ∈ range n, hankelBr ν k / x ^ k * Real.sin (x / √2 + (ν / 2 + 3 * k / 4 + 1 / 8) * π) + ρ) +
        1 / π * (Real.cos (2 * ν * π) * deriv (kelvinKer ν) x - Real.sin (2 * ν * π) * deriv (kelvinKei ν) x) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion ν n
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, -, ρ, ⟨-, -, -, hρ⟩, -, -, -, e⟩ := h x hx
  obtain ⟨-, ρ₂, -, b, -, r⟩ := polar_parts e
  refine ⟨ρ₂, b.trans hρ, ?_⟩
  obtain ⟨-, d2, d3, d4⟩ := deriv_kelvin ν (hX.trans_le hx)
  rw [kelvinPhiD, sub_im, (small_parts ν _).2, ← d2, ← d3, ← d4, sub_eq_iff_eq_add] at r
  rw [r]; congr 3
  exact sum_congr rfl fun k _ => by congr 2; ring

/-- "The contributions of the terms in `ker_ν x`, … are exponentially small compared with the other terms": divided by
`e^{x/√2}/√(2πx)` they are `O(x^{−n})` for every `n` (indeed `O(√x e^{−x√2})`). -/
theorem kelvin_small (ν : ℝ) (n : ℕ) : ∃ C X : ℝ, 1 ≤ X ∧ 0 < C ∧ ∀ x : ℝ, X ≤ x →
    ‖I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinK ν x‖ ≤ Real.exp (x / √2) / √(2 * π * x) * (C / x ^ n) ∧
    ‖I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinKD ν x‖ ≤ Real.exp (x / √2) / √(2 * π * x) * (C / x ^ n) := by
  have hp := Real.pi_pos
  obtain ⟨C, hC, h1⟩ := exists_kelvinN_le ν
  obtain ⟨D, hD, h2⟩ := exists_kelvinN_le (ν + 1)
  set E := C + (D + |ν| * C)
  have hE : 0 < E := by positivity
  have h2' : (0 : ℝ) < √2 := by positivity
  -- `√(2πx) xⁿ e^{−x√2} → 0`
  have hlim : Tendsto (fun x : ℝ => (2 * π) * x ^ (n + 1) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa [mul_assoc] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).const_mul (2 * π)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨E, max 1 X, le_max_left _ _, hE, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := one_pos.trans_le hx1
  have key : Real.exp (-(x / √2)) ≤ Real.exp (x / √2) / √(2 * π * x) * (1 / x ^ n) := by
    have a : √(2 * π * x) ≤ 2 * π * x := by
      have : 1 ≤ 2 * π * x := by nlinarith [Real.pi_gt_three]
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have b : Real.exp (-(x / √2)) * Real.exp (-(x / √2)) ≤ Real.exp (-x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hs : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have : x / 2 ≤ x / √2 := div_le_div_of_nonneg_left hx0.le h2' hs
      linarith
    have c := (hX x ((le_max_right _ _).trans hx)).le
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    have d : Real.exp (x / √2) * Real.exp (-(x / √2)) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-(x / √2)) * (√(2 * π * x) * x ^ n)
        = Real.exp (x / √2) * (√(2 * π * x) * x ^ n * (Real.exp (-(x / √2)) * Real.exp (-(x / √2)))) := by
          linear_combination (-(Real.exp (-(x / √2)) * (√(2 * π * x) * x ^ n))) * d
      _ ≤ Real.exp (x / √2) * (2 * π * x * x ^ n * Real.exp (-x)) := by gcongr
      _ = Real.exp (x / √2) * (2 * π * x ^ (n + 1) * Real.exp (-x)) := by ring
      _ ≤ Real.exp (x / √2) * 1 := by gcongr
      _ = _ := mul_one _
  have hc : ‖I / π * cexp ((2 * ν * π : ℝ) * I)‖ ≤ 1 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_div, norm_I, norm_real, Real.norm_of_nonneg hp.le, div_le_one hp]
    linarith [Real.pi_gt_three]
  have fin {z : ℂ} (hz : ‖z‖ ≤ E * Real.exp (-(x / √2))) :
      ‖I / π * cexp ((2 * ν * π : ℝ) * I) * z‖ ≤ Real.exp (x / √2) / √(2 * π * x) * (E / x ^ n) := by
    rw [norm_mul]
    calc _ ≤ 1 * (E * Real.exp (-(x / √2))) := by gcongr
      _ ≤ 1 * (E * (Real.exp (x / √2) / √(2 * π * x) * (1 / x ^ n))) := by gcongr
      _ = _ := by ring
  constructor
  · refine fin ?_
    rw [← kelvinN_eq_norm]
    exact (h1 x hx1).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
  · refine fin ((norm_kelvinKD_le ν hx1).trans ?_)
    calc _ ≤ D * Real.exp (-(x / √2)) + |ν| * (C * Real.exp (-(x / √2))) := by gcongr; exacts [h2 x hx1, h1 x hx1]
      _ = (D + |ν| * C) * Real.exp (-(x / √2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le

/-! ### (ii) Cross-products and sums of squares, `ν = 0` -/

/-- The product of two truncated expansions in `t`, `|t| ≤ 1`, up to `O(t⁵)`. -/
theorem conj_mul_expansion (s T : ℕ → ℂ) (C : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ ρ τ : ℂ, ‖ρ‖ ≤ C * |t| ^ 5 →
    ‖τ‖ ≤ C * |t| ^ 5 → ‖conj (∑ k ∈ range 5, s k * t ^ k + ρ) * (∑ k ∈ range 5, T k * t ^ k + τ) -
      ∑ n ∈ range 5, (∑ p ∈ antidiagonal n, conj (s p.1) * T p.2) * t ^ n‖ ≤ D * |t| ^ 5 := by
  set R : ℝ → ℂ := fun t => conj (s 1) * T 4 + conj (s 2) * T 3 + conj (s 3) * T 2 + conj (s 4) * T 1 +
    (conj (s 2) * T 4 + conj (s 3) * T 3 + conj (s 4) * T 2) * t + (conj (s 3) * T 4 + conj (s 4) * T 3) * t ^ 2 +
    conj (s 4) * T 4 * t ^ 3 with hR
  have hc : Continuous R := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  set A := ∑ k ∈ range 5, ‖s k‖
  set B := ∑ k ∈ range 5, ‖T k‖
  have hA : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨|M| + A * |C| + |C| * B + |C| * |C|, by positivity, fun t ht ρ τ hρ hτ => ?_⟩
  have hsum (u : ℕ → ℂ) : ‖∑ k ∈ range 5, u k * (t : ℂ) ^ k‖ ≤ ∑ k ∈ range 5, ‖u k‖ :=
    norm_sum_le_of_le _ fun k _ => by
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  have h5 : |t| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
  have hρ' : ‖ρ‖ ≤ |C| * |t| ^ 5 := hρ.trans (by gcongr; exact le_abs_self C)
  have hτ' : ‖τ‖ ≤ |C| * |t| ^ 5 := hτ.trans (by gcongr; exact le_abs_self C)
  have e : conj (∑ k ∈ range 5, s k * (t : ℂ) ^ k + ρ) * (∑ k ∈ range 5, T k * (t : ℂ) ^ k + τ) -
      ∑ n ∈ range 5, (∑ p ∈ antidiagonal n, conj (s p.1) * T p.2) * (t : ℂ) ^ n =
      (t : ℂ) ^ 5 * R t + conj (∑ k ∈ range 5, s k * (t : ℂ) ^ k) * τ + conj ρ * (∑ k ∈ range 5, T k * (t : ℂ) ^ k) +
        conj ρ * τ := by
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, sum_range_succ, sum_range_zero, map_add,
      map_mul, map_pow, conj_ofReal, zero_add, hR, Nat.reduceSub]
    ring
  rw [e]
  have b1 : ‖(t : ℂ) ^ 5 * R t‖ ≤ |M| * |t| ^ 5 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM t (abs_le.1 ht)).trans (le_abs_self M)) (by positivity)
  have b2 : ‖conj (∑ k ∈ range 5, s k * (t : ℂ) ^ k) * τ‖ ≤ A * |C| * |t| ^ 5 := by
    rw [norm_mul, RCLike.norm_conj, mul_assoc]; exact mul_le_mul (hsum s) hτ' (norm_nonneg _) hA
  have b3 : ‖conj ρ * (∑ k ∈ range 5, T k * (t : ℂ) ^ k)‖ ≤ |C| * B * |t| ^ 5 := by
    rw [norm_mul, RCLike.norm_conj]
    calc _ ≤ |C| * |t| ^ 5 * B := mul_le_mul hρ' (hsum T) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have b4 : ‖conj ρ * τ‖ ≤ |C| * |C| * |t| ^ 5 := by
    rw [norm_mul, RCLike.norm_conj]
    calc _ ≤ |C| * |t| ^ 5 * (|C| * |t| ^ 5) := mul_le_mul hρ' hτ' (norm_nonneg _) (by positivity)
      _ ≤ |C| * |t| ^ 5 * (|C| * 1) := by gcongr
      _ = _ := by ring
  calc _ ≤ |M| * |t| ^ 5 + A * |C| * |t| ^ 5 + |C| * B * |t| ^ 5 + |C| * |C| * |t| ^ 5 :=
        (norm_add₄_le ..).trans (by gcongr)
    _ = _ := by ring

/-- `a_k(0)` and `b_k(0)`, `k ≤ 4`. -/
theorem hankelAr_zero_values : hankelAr 0 0 = 1 ∧ hankelAr 0 1 = -1 / 8 ∧ hankelAr 0 2 = 9 / 128 ∧
    hankelAr 0 3 = -75 / 1024 ∧ hankelAr 0 4 = 3675 / 32768 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [hankelAr, prod_range_succ, Nat.factorial]

theorem hankelBr_zero_values : hankelBr 0 0 = 1 ∧ hankelBr 0 1 = 3 / 8 ∧ hankelBr 0 2 = -15 / 128 ∧
    hankelBr 0 3 = 105 / 1024 ∧ hankelBr 0 4 = -4725 / 32768 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply ofReal_injective; rw [hankelBr_ofReal]; norm_num [hankelB, prod_range_succ, Nat.factorial])

/-- The coefficients of the expansions, with `e^{3kπi/4}`. -/
noncomputable def kelvinSa (k : ℕ) : ℂ := (hankelAr 0 k : ℂ) * cexp ((k * (3 * π / 4) : ℝ) * I)

/-- The same for the derivatives. -/
noncomputable def kelvinSb (k : ℕ) : ℂ := (hankelBr 0 k : ℂ) * cexp ((k * (3 * π / 4) : ℝ) * I)

theorem cexp_three_quarter_pow (k : ℕ) :
    cexp ((k * (3 * π / 4) : ℝ) * I) = (((1 / √2 : ℝ) : ℂ) * (-1 + I)) ^ k := by
  rw [show ((k * (3 * π / 4) : ℝ) : ℂ) * I = k * (π / 4 * I + π / 2 * I) by push_cast; ring, Complex.exp_natCast_mul,
    Complex.exp_add, cexp_quarter_pi.1, Complex.exp_pi_div_two_mul_I]
  congr 1; linear_combination ((1 / √2 : ℝ) : ℂ) * I_sq

/-- The explicit coefficients. -/
theorem kelvinS_values : (kelvinSa 0 = 1 ∧ kelvinSa 1 = -1 / 8 * (((1 / √2 : ℝ) : ℂ) * (-1 + I)) ∧ kelvinSa 2 = 9 / 128 * -I ∧
    kelvinSa 3 = -75 / 1024 * (((1 / √2 : ℝ) : ℂ) * (1 + I)) ∧ kelvinSa 4 = -3675 / 32768) ∧
    (kelvinSb 0 = 1 ∧ kelvinSb 1 = 3 / 8 * (((1 / √2 : ℝ) : ℂ) * (-1 + I)) ∧ kelvinSb 2 = -15 / 128 * -I ∧
    kelvinSb 3 = 105 / 1024 * (((1 / √2 : ℝ) : ℂ) * (1 + I)) ∧ kelvinSb 4 = 4725 / 32768) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hankelAr_zero_values
  obtain ⟨b0, b1, b2, b3, b4⟩ := hankelBr_zero_values
  have hu := cexp_quarter_pi.2.1
  simp only [kelvinSa, kelvinSb, cexp_three_quarter_pow, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4]
  generalize ((1 / √2 : ℝ) : ℂ) = u at hu ⊢
  have p2 : (u * (-1 + I)) ^ 2 = -I := by linear_combination (-1 + I) ^ 2 * hu + 1 / 2 * I_sq
  have p3 : (u * (-1 + I)) ^ 3 = u * (1 + I) := by rw [pow_succ, p2]; linear_combination -u * I_sq
  have p4 : (u * (-1 + I)) ^ 4 = -1 := by
    rw [show (u * (-1 + I)) ^ 4 = ((u * (-1 + I)) ^ 2) ^ 2 by ring, p2]; linear_combination I_sq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [pow_zero]; push_cast; ring)
    | (rw [pow_one]; push_cast; ring)
    | (rw [p2]; push_cast; ring)
    | (rw [p3]; push_cast; ring)
    | (rw [p4]; push_cast; ring)

/-- `ber + i bei`, `ker + i kei` and their derivatives as `x → ∞`, five terms. -/
theorem kelvin_five_terms : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ₁ ρ₂ ρ₃ ρ₄ : ℂ,
    (‖ρ₁‖ ≤ C * |x⁻¹| ^ 5 ∧ ‖ρ₂‖ ≤ C * |x⁻¹| ^ 5 ∧ ‖ρ₃‖ ≤ C * |-x⁻¹| ^ 5 ∧ ‖ρ₄‖ ≤ C * |-x⁻¹| ^ 5) ∧
    ∃ α β : ℝ,
    kelvinJ 0 x = ((Real.exp (x / √2) / √(2 * π * x) : ℝ) : ℂ) * cexp (α * I) *
      (∑ k ∈ range 5, kelvinSa k * ((x⁻¹ : ℝ) : ℂ) ^ k + ρ₁) ∧
    kelvinJD 0 x = ((Real.exp (x / √2) / √(2 * π * x) : ℝ) : ℂ) * cexp ((α + π / 4 : ℝ) * I) *
      (∑ k ∈ range 5, kelvinSb k * ((x⁻¹ : ℝ) : ℂ) ^ k + ρ₂) ∧
    kelvinK 0 x = ((Real.exp (-(x / √2)) * √(π / (2 * x)) : ℝ) : ℂ) * cexp (β * I) *
      (∑ k ∈ range 5, kelvinSa k * ((-x⁻¹ : ℝ) : ℂ) ^ k + ρ₃) ∧
    kelvinKD 0 x = -(((Real.exp (-(x / √2)) * √(π / (2 * x)) : ℝ) : ℂ) * cexp ((β + π / 4 : ℝ) * I) *
      (∑ k ∈ range 5, kelvinSb k * ((-x⁻¹ : ℝ) : ℂ) ^ k + ρ₄)) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_expansion 0 5
  obtain ⟨D, Y, hY, hD, h'⟩ := kelvin_small 0 5
  refine ⟨|C| + D, max X Y, le_max_of_le_right hY, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hY.trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := one_pos.trans_le hx1
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₄, ⟨a1, a2, a3, a4⟩, e1, e2, e3, e4⟩ := h x ((le_max_left _ _).trans hx)
  obtain ⟨s1, s2⟩ := h' x ((le_max_right _ _).trans hx)
  have hpow : |x⁻¹| ^ 5 = 1 / x ^ 5 := by rw [abs_of_pos (by positivity), inv_pow, one_div]
  have hle : C / x ^ 5 ≤ |C| * |x⁻¹| ^ 5 := by
    rw [hpow, mul_one_div]; exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hle' : |C| * |x⁻¹| ^ 5 ≤ (|C| + D) * |x⁻¹| ^ 5 := by gcongr; linarith
  set P : ℝ := Real.exp (x / √2) / √(2 * π * x) with hP
  have hPp : 0 < P := by have := Real.pi_pos; positivity
  have hPc : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hPp.ne'
  -- absorbing the exponentially small term
  have absorb {Φ z : ℂ} {S ρ : ℂ} {φ : ℝ} (e : z - Φ = (P : ℂ) * cexp (φ * I) * (S + ρ)) (hρ : ‖ρ‖ ≤ C / x ^ 5)
      (hΦ : ‖Φ‖ ≤ P * (D / x ^ 5)) : ∃ σ : ℂ, ‖σ‖ ≤ (|C| + D) * |x⁻¹| ^ 5 ∧ z = (P : ℂ) * cexp (φ * I) * (S + σ) := by
    refine ⟨ρ + Φ / ((P : ℂ) * cexp (φ * I)), ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hPp.le, add_mul]
      refine add_le_add (hρ.trans hle) ?_
      rw [div_le_iff₀ hPp, hpow]
      exact hΦ.trans_eq (by ring)
    · have := Complex.exp_ne_zero (φ * I)
      rw [sub_eq_iff_eq_add.1 e]
      field_simp
      ring
  obtain ⟨σ₁, c1, d1⟩ := absorb (S := ∑ k ∈ range 5, kelvinSa k * ((x⁻¹ : ℝ) : ℂ) ^ k) (e3.trans (by
    congr 2
    exact sum_congr rfl fun k _ => by
      rw [kelvinSa, show -((k : ℝ) * -(3 * π / 4)) = k * (3 * π / 4) by ring, div_eq_mul_inv]; push_cast; ring)) a3 s1
  obtain ⟨σ₂, c2, d2⟩ := absorb (S := ∑ k ∈ range 5, kelvinSb k * ((x⁻¹ : ℝ) : ℂ) ^ k) (e4.trans (by
    congr 2
    exact sum_congr rfl fun k _ => by
      rw [kelvinSb, show -((k : ℝ) * -(3 * π / 4)) = k * (3 * π / 4) by ring, div_eq_mul_inv]; push_cast; ring)) a4 s2
  have hk (k : ℕ) : cexp ((-(k * (π / 4)) : ℝ) * I) = (-1) ^ k * cexp ((k * (3 * π / 4) : ℝ) * I) := by
    rw [show (-1 : ℂ) ^ k = cexp ((-(k * π) : ℝ) * I) by
      rw [ofReal_neg, neg_mul, Complex.exp_neg, ← inv_inv ((-1 : ℂ) ^ k), inv_inj, ← inv_pow, inv_neg_one,
        ← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]
      congr 1; push_cast; ring, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨σ₁, σ₂, ρ₁, ρ₂, ⟨c1, c2, ?_, ?_⟩, x / √2 + (0 / 2 - 1 / 8) * π, -(x / √2 + (0 / 2 + 1 / 8) * π), d1, ?_, ?_, ?_⟩
  · rw [abs_neg]; exact a1.trans (hle.trans hle')
  · rw [abs_neg]; exact a2.trans (hle.trans hle')
  · rw [d2, show x / √2 + (0 / 2 - 1 / 8) * π + π / 4 = x / √2 + (0 / 2 + 1 / 8) * π by ring]
  · rw [e1]; congr 2
    exact sum_congr rfl fun k _ => by rw [hk, kelvinSa, div_eq_mul_inv, ofReal_neg, neg_pow]; push_cast; ring
  · rw [e2, show -(x / √2 + (0 / 2 + 1 / 8) * π) + π / 4 = -(x / √2 + (0 / 2 - 1 / 8) * π) by ring]; congr 3
    exact sum_congr rfl fun k _ => by rw [hk, kelvinSb, div_eq_mul_inv, ofReal_neg, neg_pow]; push_cast; ring

/-- The polynomials of 10.67.9–12 in `t`. -/
noncomputable def kelvinPoly9 (t : ℝ) : ℝ :=
  1 + 1 / (4 * √2) * t + 1 / 64 * t ^ 2 - 33 / (256 * √2) * t ^ 3 - 1797 / 8192 * t ^ 4
noncomputable def kelvinPoly10 (t : ℝ) : ℝ :=
  1 / √2 + 1 / 8 * t + 9 / (64 * √2) * t ^ 2 + 39 / 512 * t ^ 3 + 75 / (8192 * √2) * t ^ 4
noncomputable def kelvinPoly11 (t : ℝ) : ℝ :=
  1 / √2 - 3 / 8 * t - 15 / (64 * √2) * t ^ 2 - 45 / 512 * t ^ 3 + 315 / (8192 * √2) * t ^ 4
noncomputable def kelvinPoly12 (t : ℝ) : ℝ :=
  1 - 3 / (4 * √2) * t + 9 / 64 * t ^ 2 + 75 / (256 * √2) * t ^ 3 + 2475 / 8192 * t ^ 4

/-- The convolutions of the coefficients. -/
theorem kelvinS_conv (t : ℝ) :
    ∑ n ∈ range 5, (∑ p ∈ antidiagonal n, conj (kelvinSa p.1) * kelvinSa p.2) * (t : ℂ) ^ n = kelvinPoly9 t ∧
    cexp ((π / 4 : ℝ) * I) * ∑ n ∈ range 5, (∑ p ∈ antidiagonal n, conj (kelvinSa p.1) * kelvinSb p.2) * (t : ℂ) ^ n =
      kelvinPoly11 t + kelvinPoly10 t * I ∧
    ∑ n ∈ range 5, (∑ p ∈ antidiagonal n, conj (kelvinSb p.1) * kelvinSb p.2) * (t : ℂ) ^ n = kelvinPoly12 t := by
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, b0, b1, b2, b3, b4⟩ := kelvinS_values
  have hq : cexp ((π / 4 : ℝ) * I) = ((1 / √2 : ℝ) : ℂ) * (1 + I) := by
    rw [← cexp_quarter_pi.1]; congr 1; push_cast; ring
  have hu := cexp_quarter_pi.2.1
  have e9 : kelvinPoly9 t = 1 + 1 / 4 * (1 / √2) * t + 1 / 64 * t ^ 2 - 33 / 256 * (1 / √2) * t ^ 3 - 1797 / 8192 * t ^ 4 := by
    rw [kelvinPoly9]; field_simp
  have e10 : kelvinPoly10 t = 1 / √2 + 1 / 8 * t + 9 / 64 * (1 / √2) * t ^ 2 + 39 / 512 * t ^ 3 +
      75 / 8192 * (1 / √2) * t ^ 4 := by rw [kelvinPoly10]; field_simp
  have e11 : kelvinPoly11 t = 1 / √2 - 3 / 8 * t - 15 / 64 * (1 / √2) * t ^ 2 - 45 / 512 * t ^ 3 +
      315 / 8192 * (1 / √2) * t ^ 4 := by rw [kelvinPoly11]; field_simp
  have e12 : kelvinPoly12 t = 1 - 3 / 4 * (1 / √2) * t + 9 / 64 * t ^ 2 + 75 / 256 * (1 / √2) * t ^ 3 +
      2475 / 8192 * t ^ 4 := by rw [kelvinPoly12]; field_simp
  rw [hq, e9, e10, e11, e12]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, sum_range_succ, sum_range_zero, zero_add,
    Nat.reduceSub, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, map_mul, map_add, map_neg, map_div₀, map_one,
    map_ofNat, conj_ofReal, conj_I, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow]
  generalize ((1 / √2 : ℝ) : ℂ) = u at hu ⊢
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-75*t^4*u^2/4096 - 81*t^4/16384 - 9*t^3*u/512 - t^2*u^2/64) * I_sq + (t^2/32) * hu
  · linear_combination (165*I*t^4*u^3/4096 + 135*I*t^4*u/16384 + 21*I*t^3*u^2/512 + 3*I*t^2*u^3/64 + 45*t^4*u^3/4096 +
      135*t^4*u/16384 + 105*t^3*u^2/512 + 3*t^2*u^3/64 + 3*t^2*u/16 + t*u^2/2) * I_sq + (-15*I*t^4*u/512 + 39*I*t^3/256 -
      3*I*t^2*u/32 + I*t/4 + 15*t^4*u/512 - 45*t^3/256 - 3*t^2*u/32 - 3*t/4) * hu
  · linear_combination (-315*t^4*u^2/4096 - 225*t^4/16384 - 45*t^3*u/512 - 9*t^2*u^2/64) * I_sq + (9*t^2/32) * hu

/-- From the expansions of `W`, `W′` to those of `p`, `r + iq`, `s`: `W = Pe^{iα}(S_a(t) + ρ)`, `W′ = εPe^{i(α+π/4)}(S_b(t) + σ)`. -/
theorem kelvin_products (C : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (t P α ε : ℝ) (W W' ρ σ : ℂ), |t| ≤ 1 → ε ^ 2 = 1 →
    ‖ρ‖ ≤ C * |t| ^ 5 → ‖σ‖ ≤ C * |t| ^ 5 →
    W = (P : ℂ) * cexp (α * I) * (∑ k ∈ range 5, kelvinSa k * (t : ℂ) ^ k + ρ) →
    W' = (ε : ℂ) * ((P : ℂ) * cexp ((α + π / 4 : ℝ) * I) * (∑ k ∈ range 5, kelvinSb k * (t : ℂ) ^ k + σ)) →
    ∃ a b c d : ℝ, |a| ≤ D * |t| ^ 5 ∧ |b| ≤ D * |t| ^ 5 ∧ |c| ≤ D * |t| ^ 5 ∧ |d| ≤ D * |t| ^ 5 ∧
      W.re ^ 2 + W.im ^ 2 = P ^ 2 * (kelvinPoly9 t + a) ∧
      W.re * W'.im - W'.re * W.im = ε * (P ^ 2 * (kelvinPoly10 t + b)) ∧
      W.re * W'.re + W.im * W'.im = ε * (P ^ 2 * (kelvinPoly11 t + c)) ∧
      W'.re ^ 2 + W'.im ^ 2 = P ^ 2 * (kelvinPoly12 t + d) := by
  obtain ⟨D1, h1, k1⟩ := conj_mul_expansion kelvinSa kelvinSa C
  obtain ⟨D2, h2, k2⟩ := conj_mul_expansion kelvinSa kelvinSb C
  obtain ⟨D3, h3, k3⟩ := conj_mul_expansion kelvinSb kelvinSb C
  refine ⟨D1 + D2 + D3, by positivity, fun t P α ε W W' ρ σ ht hε hρ hσ hW hW' => ?_⟩
  obtain ⟨c1, c2, c3⟩ := kelvinS_conv t
  set S := ∑ k ∈ range 5, kelvinSa k * (t : ℂ) ^ k + ρ
  set T := ∑ k ∈ range 5, kelvinSb k * (t : ℂ) ^ k + σ
  have a1 := k1 t ht ρ ρ hρ hρ
  have a2 := k2 t ht ρ σ hρ hσ
  have a3 := k3 t ht σ σ hσ hσ
  rw [c1] at a1
  rw [c3] at a3
  set U2 := ∑ n ∈ range 5, (∑ p ∈ antidiagonal n, conj (kelvinSa p.1) * kelvinSb p.2) * (t : ℂ) ^ n
  have hu (θ : ℝ) : conj (cexp (θ * I)) * cexp (θ * I) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; norm_num
  have hε' : (ε : ℂ) * ε = 1 := by rw [← ofReal_mul, ← sq, hε, ofReal_one]
  have hle {D z : ℝ} (hD : D ≤ D1 + D2 + D3) (hz : z ≤ D * |t| ^ 5) : z ≤ (D1 + D2 + D3) * |t| ^ 5 := hz.trans (by gcongr)
  have e1 : conj W * W = ((P ^ 2 : ℝ) : ℂ) * (conj S * S) := by
    rw [hW, map_mul, map_mul, conj_ofReal]; push_cast
    linear_combination ((P : ℂ) ^ 2 * (conj S * S)) * hu α
  have e2 : conj W * W' = ((ε * P ^ 2 : ℝ) : ℂ) * (cexp ((π / 4 : ℝ) * I) * (conj S * T)) := by
    rw [hW, hW', map_mul, map_mul, conj_ofReal, ofReal_add, add_mul, Complex.exp_add]; push_cast
    linear_combination ((ε : ℂ) * (P : ℂ) ^ 2 * cexp (π / 4 * I) * (conj S * T)) * hu α
  have e3 : conj W' * W' = ((P ^ 2 : ℝ) : ℂ) * (conj T * T) := by
    rw [hW', map_mul, map_mul, map_mul, conj_ofReal, conj_ofReal]; push_cast
    have := hu (α + π / 4)
    push_cast at this
    linear_combination ((ε : ℂ) * ε * (P : ℂ) ^ 2 * (conj T * T)) * this + ((P : ℂ) ^ 2 * (conj T * T)) * hε'
  have n1 (z : ℂ) : (conj z * z).re = z.re ^ 2 + z.im ^ 2 := by rw [mul_re, conj_re, conj_im]; ring
  refine ⟨(conj S * S - kelvinPoly9 t).re, (cexp ((π / 4 : ℝ) * I) * (conj S * T - U2)).im,
    (cexp ((π / 4 : ℝ) * I) * (conj S * T - U2)).re, (conj T * T - kelvinPoly12 t).re,
    hle (D := D1) (by linarith) ((abs_re_le_norm _).trans a1), hle (D := D2) (by linarith) ((abs_im_le_norm _).trans ?_),
    hle (D := D2) (by linarith) ((abs_re_le_norm _).trans ?_), hle (D := D3) (by linarith) ((abs_re_le_norm _).trans a3), ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]; exact a2
  · rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]; exact a2
  · rw [← n1, e1, re_ofReal_mul, sub_re, ofReal_re]; ring
  · have := congrArg im e2
    rw [mul_im, conj_re, conj_im, im_ofReal_mul] at this
    rw [mul_sub, c2, sub_im, add_im, ofReal_im, im_ofReal_mul, I_im]
    linarith
  · have := congrArg re e2
    rw [mul_re, conj_re, conj_im, re_ofReal_mul] at this
    rw [mul_sub, c2, sub_re, add_re, ofReal_re, re_ofReal_mul, I_re]
    linarith
  · rw [← n1, e3, re_ofReal_mul, sub_re, ofReal_re]; ring

/-- **DLMF 10.67.9–10.67.12**: with `y = 1/x` the brackets are `kelvinPoly9 y`, …, up to `O(x^{−5})`. -/
theorem kelvin_ber_bei_products : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ a b c d : ℝ,
    |a| ≤ C / x ^ 5 ∧ |b| ≤ C / x ^ 5 ∧ |c| ≤ C / x ^ 5 ∧ |d| ≤ C / x ^ 5 ∧
    kelvinBer 0 x ^ 2 + kelvinBei 0 x ^ 2 = Real.exp (x * √2) / (2 * π * x) * (kelvinPoly9 x⁻¹ + a) ∧
    kelvinBer 0 x * deriv (kelvinBei 0) x - deriv (kelvinBer 0) x * kelvinBei 0 x =
      Real.exp (x * √2) / (2 * π * x) * (kelvinPoly10 x⁻¹ + b) ∧
    kelvinBer 0 x * deriv (kelvinBer 0) x + kelvinBei 0 x * deriv (kelvinBei 0) x =
      Real.exp (x * √2) / (2 * π * x) * (kelvinPoly11 x⁻¹ + c) ∧
    deriv (kelvinBer 0) x ^ 2 + deriv (kelvinBei 0) x ^ 2 = Real.exp (x * √2) / (2 * π * x) * (kelvinPoly12 x⁻¹ + d) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_five_terms
  obtain ⟨D, -, k⟩ := kelvin_products C
  refine ⟨D, X, hX, fun x hx => ?_⟩
  have hx1 := hX.trans hx
  have hx0 : 0 < x := one_pos.trans_le hx1
  obtain ⟨ρ₁, ρ₂, -, -, ⟨b1, b2, -, -⟩, α, -, e1, e2, -, -⟩ := h x hx
  have ht : |x⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hx1
  have hp : D * |x⁻¹| ^ 5 = D / x ^ 5 := by rw [abs_of_pos (by positivity), inv_pow, div_eq_mul_inv]
  have hP : (Real.exp (x / √2) / √(2 * π * x)) ^ 2 = Real.exp (x * √2) / (2 * π * x) := by
    rw [div_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity), ← Real.exp_natCast_mul]
    congr 2; push_cast; field_simp
    rw [Real.sq_sqrt (by norm_num)]
  obtain ⟨a, b, c, d, a1, a2, a3, a4, f1, f2, f3, f4⟩ := k x⁻¹ _ α 1 (kelvinJ 0 x) (kelvinJD 0 x) ρ₁ ρ₂ ht (by norm_num) b1 b2 e1
    (by rw [ofReal_one, one_mul]; exact e2)
  obtain ⟨d1, d2, -, -⟩ := deriv_kelvin 0 hx0
  rw [hp] at a1 a2 a3 a4
  rw [hP] at f1 f2 f3 f4
  rw [one_mul] at f2 f3
  exact ⟨a, b, c, d, a1, a2, a3, a4, f1, by rw [d1, d2]; exact f2, by rw [d1, d2]; exact f3, by rw [d1, d2]; exact f4⟩

/-- **DLMF 10.67.13–10.67.16**: the brackets are those of 10.67.9–12 at `−1/x`. -/
theorem kelvin_ker_kei_products : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ a b c d : ℝ,
    |a| ≤ C / x ^ 5 ∧ |b| ≤ C / x ^ 5 ∧ |c| ≤ C / x ^ 5 ∧ |d| ≤ C / x ^ 5 ∧
    kelvinKer 0 x ^ 2 + kelvinKei 0 x ^ 2 = π / (2 * x) * Real.exp (-(x * √2)) * (kelvinPoly9 (-x⁻¹) + a) ∧
    kelvinKer 0 x * deriv (kelvinKei 0) x - deriv (kelvinKer 0) x * kelvinKei 0 x =
      -(π / (2 * x) * Real.exp (-(x * √2)) * (kelvinPoly10 (-x⁻¹) + b)) ∧
    kelvinKer 0 x * deriv (kelvinKer 0) x + kelvinKei 0 x * deriv (kelvinKei 0) x =
      -(π / (2 * x) * Real.exp (-(x * √2)) * (kelvinPoly11 (-x⁻¹) + c)) ∧
    deriv (kelvinKer 0) x ^ 2 + deriv (kelvinKei 0) x ^ 2 =
      π / (2 * x) * Real.exp (-(x * √2)) * (kelvinPoly12 (-x⁻¹) + d) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_five_terms
  obtain ⟨D, -, k⟩ := kelvin_products C
  refine ⟨D, X, hX, fun x hx => ?_⟩
  have hx1 := hX.trans hx
  have hx0 : 0 < x := one_pos.trans_le hx1
  obtain ⟨-, -, ρ₃, ρ₄, ⟨-, -, b1, b2⟩, -, β, -, -, e1, e2⟩ := h x hx
  have ht : |-x⁻¹| ≤ 1 := by rw [abs_neg, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hx1
  have hp : D * |-x⁻¹| ^ 5 = D / x ^ 5 := by rw [abs_neg, abs_of_pos (by positivity), inv_pow, div_eq_mul_inv]
  have hP : (Real.exp (-(x / √2)) * √(π / (2 * x))) ^ 2 = π / (2 * x) * Real.exp (-(x * √2)) := by
    rw [mul_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity), ← Real.exp_natCast_mul, mul_comm]
    congr 2; push_cast; field_simp
    rw [Real.sq_sqrt (by norm_num)]
  obtain ⟨a, b, c, d, a1, a2, a3, a4, f1, f2, f3, f4⟩ := k (-x⁻¹) _ β (-1) (kelvinK 0 x) (kelvinKD 0 x) ρ₃ ρ₄ ht (by norm_num) b1 b2 e1
    (by rw [ofReal_neg, ofReal_one, neg_one_mul]; exact e2)
  obtain ⟨-, -, d3, d4⟩ := deriv_kelvin 0 hx0
  rw [hp] at a1 a2 a3 a4
  rw [hP] at f1 f2 f3 f4
  rw [neg_one_mul] at f2 f3
  exact ⟨a, b, c, d, a1, a2, a3, a4, f1, by rw [d3, d4]; exact f2, by rw [d3, d4]; exact f3, by rw [d3, d4]; exact f4⟩

/-- **DLMF 10.67.9** (five terms). -/
theorem dlmf_10_67_9 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinBer 0 x ^ 2 + kelvinBei 0 x ^ 2 =
      Real.exp (x * √2) / (2 * π * x) *
      (1 + 1 / (4 * √2) * (1 / x) + 1 / 64 * (1 / x ^ 2) - 33 / (256 * √2) * (1 / x ^ 3) - 1797 / 8192 * (1 / x ^ 4) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ber_bei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨ρ, -, -, -, h1, -, -, -, h2, -, -, -⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly9]; ring

/-- **DLMF 10.67.10** (five terms). -/
theorem dlmf_10_67_10 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinBer 0 x * deriv (kelvinBei 0) x - deriv (kelvinBer 0) x * kelvinBei 0 x =
      Real.exp (x * √2) / (2 * π * x) *
      (1 / √2 + 1 / 8 * (1 / x) + 9 / (64 * √2) * (1 / x ^ 2) + 39 / 512 * (1 / x ^ 3) + 75 / (8192 * √2) * (1 / x ^ 4) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ber_bei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, ρ, -, -, -, h1, -, -, -, h2, -, -⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly10]; ring

/-- **DLMF 10.67.11** (five terms). -/
theorem dlmf_10_67_11 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinBer 0 x * deriv (kelvinBer 0) x + kelvinBei 0 x * deriv (kelvinBei 0) x =
      Real.exp (x * √2) / (2 * π * x) *
      (1 / √2 - 3 / 8 * (1 / x) - 15 / (64 * √2) * (1 / x ^ 2) - 45 / 512 * (1 / x ^ 3) + 315 / (8192 * √2) * (1 / x ^ 4) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ber_bei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, ρ, -, -, -, h1, -, -, -, h2, -⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly11]; ring

/-- **DLMF 10.67.12** (five terms). -/
theorem dlmf_10_67_12 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    deriv (kelvinBer 0) x ^ 2 + deriv (kelvinBei 0) x ^ 2 =
      Real.exp (x * √2) / (2 * π * x) *
      (1 - 3 / (4 * √2) * (1 / x) + 9 / 64 * (1 / x ^ 2) + 75 / (256 * √2) * (1 / x ^ 3) + 2475 / 8192 * (1 / x ^ 4) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ber_bei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, -, ρ, -, -, -, h1, -, -, -, h2⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly12]; ring

/-- **DLMF 10.67.13** (five terms). -/
theorem dlmf_10_67_13 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinKer 0 x ^ 2 + kelvinKei 0 x ^ 2 =
      π / (2 * x) * Real.exp (-(x * √2)) *
      (1 - 1 / (4 * √2) * (1 / x) + 1 / 64 * (1 / x ^ 2) + 33 / (256 * √2) * (1 / x ^ 3) - 1797 / 8192 * (1 / x ^ 4) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ker_kei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨ρ, -, -, -, h1, -, -, -, h2, -, -, -⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly9]; ring

/-- **DLMF 10.67.14** (five terms). -/
theorem dlmf_10_67_14 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinKer 0 x * deriv (kelvinKei 0) x - deriv (kelvinKer 0) x * kelvinKei 0 x =
      -(π / (2 * x) * Real.exp (-(x * √2)) *
      (1 / √2 - 1 / 8 * (1 / x) + 9 / (64 * √2) * (1 / x ^ 2) - 39 / 512 * (1 / x ^ 3) + 75 / (8192 * √2) * (1 / x ^ 4) + ρ)) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ker_kei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, ρ, -, -, -, h1, -, -, -, h2, -, -⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly10]; ring

/-- **DLMF 10.67.15** (five terms). -/
theorem dlmf_10_67_15 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    kelvinKer 0 x * deriv (kelvinKer 0) x + kelvinKei 0 x * deriv (kelvinKei 0) x =
      -(π / (2 * x) * Real.exp (-(x * √2)) *
      (1 / √2 + 3 / 8 * (1 / x) - 15 / (64 * √2) * (1 / x ^ 2) + 45 / 512 * (1 / x ^ 3) + 315 / (8192 * √2) * (1 / x ^ 4) + ρ)) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ker_kei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, ρ, -, -, -, h1, -, -, -, h2, -⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly11]; ring

/-- **DLMF 10.67.16** (five terms). -/
theorem dlmf_10_67_16 : ∃ C X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℝ, |ρ| ≤ C / x ^ 5 ∧
    deriv (kelvinKer 0) x ^ 2 + deriv (kelvinKei 0) x ^ 2 =
      π / (2 * x) * Real.exp (-(x * √2)) *
      (1 + 3 / (4 * √2) * (1 / x) + 9 / 64 * (1 / x ^ 2) - 75 / (256 * √2) * (1 / x ^ 3) + 2475 / 8192 * (1 / x ^ 4) + ρ) := by
  obtain ⟨C, X, hX, h⟩ := kelvin_ker_kei_products
  refine ⟨C, X, hX, fun x hx => ?_⟩
  obtain ⟨-, -, -, ρ, -, -, -, h1, -, -, -, h2⟩ := h x hx
  refine ⟨ρ, h1, h2.trans ?_⟩
  rw [kelvinPoly12]; ring

end Azurite.DLMF
