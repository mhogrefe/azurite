/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section6Principal
public import Azurite.Texts.DLMF.Chapter9.Section8
public import Azurite.Texts.DLMF.Chapter9.Section7Ai
public import Azurite.Texts.DLMF.Chapter10.Section21Rho

@[expose] public section

/-!
# DLMF 9.8.9–9.8.12: modulus and phase of the Airy functions through Bessel functions

For `x < 0`, `ξ = ⅔|x|^{3/2}`, 9.6.17–9.6.18 give `H⁽¹⁾_{1/3}(ξ) = e^{−πi/6}(3/|x|)^{1/2}(Ai(x) − iBi(x))` and
`H⁽¹⁾_{2/3}(ξ) = e^{πi/6}(√3/|x|)(Ai′(x) − iBi′(x))`. The moduli are **9.8.9**, **9.8.10**. For the phases, with
the continuous phase `θ_ν` of `J_ν + iY_ν` (`besselTheta`, 10.18.1), `θ(x) − θ_{1/3}(ξ)` and `ϕ(x) − θ_{2/3}(ξ)` have
derivative `0` (9.8.14, 10.18.8) and limits `π/6 + π/2`, `−π/6 + π/2` at `0`: **9.8.11**, **9.8.12** with the
continuous branch of `arctan(Y_ν(ξ)/J_ν(ξ))` that is `−½π` at `ξ = 0+`. The principal `arctan` is that branch
for `ξ < j_{ν,1}` only.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- A function on `(0, ∞)` with derivative `0` and limit `l` at `0+` is `l`. -/
theorem eq_of_deriv_zero_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {l : E}
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt g 0 y) (hl : Tendsto g (𝓝[>] 0) (𝓝 l)) {y : ℝ} (hy : 0 < y) :
    g y = l := by
  have hc : ∀ u : ℝ, 0 < u → g u = g y := fun u hu =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hd v hv).deriv)
      (mem_Ioi.2 hu) (mem_Ioi.2 hy)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
  filter_upwards [self_mem_nhdsWithin] with u hu using (hc u hu).symm

theorem airyXi_eq_mul {y : ℝ} (hy : 0 < y) : airyXi y = 2 / 3 * (y * y ^ (1 / 2 : ℝ)) := by
  rw [airyXi, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one]

theorem hasDerivAt_airyXi {y : ℝ} (hy : 0 < y) : HasDerivAt airyXi (y ^ (1 / 2 : ℝ)) y := by
  refine ((Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hy.ne')).const_mul (2 / 3)).congr_deriv ?_
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]; ring

theorem tendsto_airyXi_zero : Tendsto airyXi (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt airyXi 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
    have := hc.tendsto
    rw [show airyXi 0 = 0 by rw [airyXi, Real.zero_rpow (by norm_num), mul_zero]] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy using airyXi_pos hy

theorem airyZOf_airyXi {y : ℝ} (hy : 0 < y) : airyZOf (airyXi y : ℂ) = y := by
  have hπ := Real.pi_pos
  have ha : arg (y : ℂ) = 0 := arg_ofReal_of_nonneg hy.le
  rw [← airyZeta_ofReal hy]
  exact dlmf_9_6_10.2 y (ofReal_ne_zero.2 hy.ne') (by rw [ha]; linarith) (by rw [ha]; positivity)

theorem norm_sq_sub_I_mul (a b : ℝ) : ‖(a : ℂ) - I * b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- `J_{1/3}(ξ)² + Y_{1/3}(ξ)² = (3/y)M(−y)²`. -/
theorem besselM_third_sq {y : ℝ} (hy : 0 < y) :
    besselM (1 / 3) (airyXi y) ^ 2 = 3 / y * airyM (-y) ^ 2 := by
  have hξ := airyXi_pos hy
  have h := (dlmf_9_6_17 (ofReal_ne_zero.2 hξ.ne')).2
  have e : ((1 / 3 : ℝ) : ℂ) = 1 / 3 := by push_cast; rfl
  rw [airyZOf_airyXi hy, ← ofReal_neg, airyAi_ofReal, airyBi_ofReal] at h
  have e1 : ‖cexp (-(π * I / 6))‖ = 1 := by
    rw [show (-(π * I / 6) : ℂ) = ((-(π / 6) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have e2 : ‖(3 / (y : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 2 = 3 / y := by
    rw [show (3 / (y : ℂ)) = ((3 / y : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [besselM_eq_norm _ hξ, e, h, norm_mul, norm_mul, e1, one_mul, mul_pow, e2, norm_sq_sub_I_mul, airyM,
    Real.sq_sqrt (by positivity)]

/-- `J_{2/3}(ξ)² + Y_{2/3}(ξ)² = (3/y²)N(−y)²`. -/
theorem besselM_two_thirds_sq {y : ℝ} (hy : 0 < y) :
    besselM (2 / 3) (airyXi y) ^ 2 = 3 / y ^ 2 * airyN (-y) ^ 2 := by
  have hξ := airyXi_pos hy
  have h := (dlmf_9_6_18 (ofReal_ne_zero.2 hξ.ne')).2
  have e : ((2 / 3 : ℝ) : ℂ) = 2 / 3 := by push_cast; rfl
  rw [airyZOf_airyXi hy, ← ofReal_neg, airyAiD_ofReal, airyBiD_ofReal] at h
  have e1 : ‖cexp (π * I / 6)‖ = 1 := by
    rw [show (π * I / 6 : ℂ) = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have e2 : ‖((√3 : ℝ) : ℂ) / (y : ℂ)‖ ^ 2 = 3 / y ^ 2 := by
    rw [← ofReal_div, norm_real, Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  rw [besselM_eq_norm _ hξ, e, h, norm_mul, norm_mul, e1, one_mul, mul_pow, e2, norm_sq_sub_I_mul, airyN,
    Real.sq_sqrt (by positivity)]

theorem besselM_sq_eq (ν x : ℝ) : besselM ν x ^ 2 = besselJr ν x ^ 2 + besselYr ν x ^ 2 := by
  rw [besselM, Real.sq_sqrt (by positivity)]; rfl

section

variable {x : ℝ} (hx : x < 0)

include hx

/-- **DLMF 9.8.9**: `|x|^{1/2}M²(x) = ½ξ(J_{1/3}²(ξ) + Y_{1/3}²(ξ))`, `x < 0`, `ξ = ⅔|x|^{3/2}`. -/
theorem dlmf_9_8_9 : |x| ^ (1 / 2 : ℝ) * airyM x ^ 2 = 1 / 2 * (2 / 3 * |x| ^ (3 / 2 : ℝ)) *
    (besselJr (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ^ 2 + besselYr (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ^ 2) := by
  have hy : 0 < -x := by linarith
  rw [abs_of_neg hx, ← besselM_sq_eq]
  change _ = 1 / 2 * airyXi (-x) * besselM (1 / 3) (airyXi (-x)) ^ 2
  have hxn := hx.ne
  rw [besselM_third_sq hy, airyXi_eq_mul hy, neg_neg]
  field_simp

/-- **DLMF 9.8.10**: `|x|^{−1/2}N²(x) = ½ξ(J_{2/3}²(ξ) + Y_{2/3}²(ξ))`, `x < 0`. -/
theorem dlmf_9_8_10 : |x| ^ (-(1 / 2) : ℝ) * airyN x ^ 2 = 1 / 2 * (2 / 3 * |x| ^ (3 / 2 : ℝ)) *
    (besselJr (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ^ 2 + besselYr (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ^ 2) := by
  have hy : 0 < -x := by linarith
  have hs : (-x) ^ (1 / 2 : ℝ) * (-x) ^ (1 / 2 : ℝ) = -x := by rw [← Real.rpow_add hy]; norm_num
  have hs0 := Real.rpow_pos_of_pos hy (1 / 2)
  rw [abs_of_neg hx, ← besselM_sq_eq]
  change _ = 1 / 2 * airyXi (-x) * besselM (2 / 3) (airyXi (-x)) ^ 2
  rw [besselM_two_thirds_sq hy, airyXi_eq_mul hy, neg_neg, Real.rpow_neg hy.le]
  generalize (-x) ^ (1 / 2 : ℝ) = s at *
  generalize -x = y at *
  rw [← hs]
  field_simp

end

/-- `θ(−y) = ⅔π + θ_{1/3}(ξ)`. -/
theorem airyTheta_neg_eq {y : ℝ} (hy : 0 < y) :
    airyTheta (-y) = 2 / 3 * π + besselTheta (1 / 3) (airyXi y) := by
  have hν : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => airyTheta (-y) - besselTheta (1 / 3) (airyXi y)) 0 y := by
    intro y hy
    have h1 := (hasDerivAt_airyTheta (-y)).comp y (hasDerivAt_neg y)
    have h2 := (hasDerivAt_besselTheta hν (airyXi_pos hy)).comp y (hasDerivAt_airyXi hy)
    refine (h1.sub h2).congr_deriv ?_
    have hM := airyM_pos (-y)
    have hs := Real.rpow_pos_of_pos hy (1 / 2)
    have hπ := Real.pi_pos
    rw [besselM_third_sq hy, airyXi_eq_mul hy]
    field_simp; ring
  have hl : Tendsto (fun y => airyTheta (-y) - besselTheta (1 / 3) (airyXi y)) (𝓝[>] 0)
      (𝓝 (π / 6 - -(π / 2))) := by
    refine Tendsto.sub ?_ ((dlmf_10_18_3 hν).1.comp tendsto_airyXi_zero)
    have hc : Continuous fun y : ℝ => airyTheta (-y) := continuous_airyTheta.comp continuous_neg
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [neg_zero, airyTheta_zero] using this
  have := eq_of_deriv_zero_Ioi hd hl hy
  linarith

/-- `ϕ(−y) = ⅓π + θ_{2/3}(ξ)`. -/
theorem airyPhi_neg_eq {y : ℝ} (hy : 0 < y) :
    airyPhi (-y) = 1 / 3 * π + besselTheta (2 / 3) (airyXi y) := by
  have hν : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => airyPhi (-y) - besselTheta (2 / 3) (airyXi y)) 0 y := by
    intro y hy
    have h1 := (hasDerivAt_airyPhi (-y)).comp y (hasDerivAt_neg y)
    have h2 := (hasDerivAt_besselTheta hν (airyXi_pos hy)).comp y (hasDerivAt_airyXi hy)
    refine (h1.sub h2).congr_deriv ?_
    have hN := airyN_pos (-y)
    have hs := Real.rpow_pos_of_pos hy (1 / 2)
    have hπ := Real.pi_pos
    rw [besselM_two_thirds_sq hy, airyXi_eq_mul hy]
    field_simp; ring
  have hl : Tendsto (fun y => airyPhi (-y) - besselTheta (2 / 3) (airyXi y)) (𝓝[>] 0)
      (𝓝 (-(π / 6) - -(π / 2))) := by
    refine Tendsto.sub ?_ ((dlmf_10_18_3 hν).1.comp tendsto_airyXi_zero)
    have hc : Continuous fun y : ℝ => airyPhi (-y) := continuous_airyPhi.comp continuous_neg
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [neg_zero, airyPhi_zero] using this
  have := eq_of_deriv_zero_Ioi hd hl hy
  linarith

/-- `θ_ν = arctan(Y_ν/J_ν)` (principal value) on `(0, j_{ν,1})`; `tan θ_ν = Y_ν/J_ν` everywhere. -/
theorem besselTheta_arctan {ν : ℝ} (hν : 0 ≤ ν) {ξ : ℝ} (hξ : 0 < ξ) :
    Real.tan (besselTheta ν ξ) = besselYr ν ξ / besselJr ν ξ ∧
      (ξ < besselJZero ν 1 → besselTheta ν ξ = Real.arctan (besselYr ν ξ / besselJr ν ξ)) := by
  have ht : Real.tan (besselTheta ν ξ) = besselYr ν ξ / besselJr ν ξ := by
    rw [besselYr, besselJr, (dlmf_10_18_4 hν hξ).1, (dlmf_10_18_4 hν hξ).2, ofReal_re, ofReal_re,
      mul_div_mul_left _ _ (besselM_pos ν hξ).ne', Real.tan_eq_sin_div_cos]
  refine ⟨ht, fun h => ?_⟩
  have h1 := neg_pi_div_two_lt_besselTheta hν hξ
  have h2 := strictMonoOn_besselTheta hν (mem_Ioi.2 hξ) (mem_Ioi.2 (hξ.trans h)) h
  rw [(dlmf_10_21_12 hν le_rfl).1] at h2
  push_cast at h2
  rw [← ht, Real.arctan_tan h1 (by linarith)]

section

variable {x : ℝ} (hx : x < 0)

include hx

/-- **DLMF 9.8.11**: `θ(x) = ⅔π + arctan(Y_{1/3}(ξ)/J_{1/3}(ξ))`, `x < 0`, `ξ = ⅔|x|^{3/2}`: with the continuous
branch `θ_{1/3}(ξ)` (10.18.3) of the arctangent for all `x < 0`, with its principal value for `ξ < j_{1/3,1}`. -/
theorem dlmf_9_8_11 :
    airyTheta x = 2 / 3 * π + besselTheta (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ∧
    Real.tan (besselTheta (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ))) =
      besselYr (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) / besselJr (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ∧
    (2 / 3 * |x| ^ (3 / 2 : ℝ) < besselJZero (1 / 3) 1 → airyTheta x = 2 / 3 * π +
      Real.arctan (besselYr (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) /
        besselJr (1 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)))) := by
  have hy : 0 < -x := by linarith
  have h := airyTheta_neg_eq hy
  obtain ⟨h1, h2⟩ := besselTheta_arctan (ν := 1 / 3) (by norm_num) (airyXi_pos hy)
  rw [neg_neg] at h
  rw [abs_of_neg hx]
  exact ⟨h, h1, fun hj => by rw [h, h2 hj]; rfl⟩

/-- **DLMF 9.8.12**: `ϕ(x) = ⅓π + arctan(Y_{2/3}(ξ)/J_{2/3}(ξ))`, `x < 0`; branches as in 9.8.11. -/
theorem dlmf_9_8_12 :
    airyPhi x = 1 / 3 * π + besselTheta (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ∧
    Real.tan (besselTheta (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ))) =
      besselYr (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) / besselJr (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) ∧
    (2 / 3 * |x| ^ (3 / 2 : ℝ) < besselJZero (2 / 3) 1 → airyPhi x = 1 / 3 * π +
      Real.arctan (besselYr (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)) /
        besselJr (2 / 3) (2 / 3 * |x| ^ (3 / 2 : ℝ)))) := by
  have hy : 0 < -x := by linarith
  have h := airyPhi_neg_eq hy
  obtain ⟨h1, h2⟩ := besselTheta_arctan (ν := 2 / 3) (by norm_num) (airyXi_pos hy)
  rw [neg_neg] at h
  rw [abs_of_neg hx]
  exact ⟨h, h1, fun hj => by rw [h, h2 hj]; rfl⟩

end

end Azurite.DLMF
