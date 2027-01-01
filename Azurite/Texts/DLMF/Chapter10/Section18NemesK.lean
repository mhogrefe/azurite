/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18NemesF
public import Azurite.Texts.DLMF.Chapter10.Section43Legendre

@[expose] public section

/-!
# `F(z) = (2z/π)^{½}e^zK_ν(z)` in `|ph z| ≤ π`, `0 < ν < 3/2`

Boyd's representation of the remainders of the asymptotic expansion of `F` (`hankRem1_boyd`, many terms) is brought down to one term by the
moments `∫₀^∞ t^{s−1}e^{−t}K_ν(t)dt`, which converge for `|ν| < 3/2`:

  `F(z) = 1 − 2cos(νπ)∫₀^∞ r(y)/(z + y²)dy`, `r(y) = π^{−1}(2/π)^{½}y²e^{−y²}K_ν(y²) > 0`, `|ph z| < π`  (`besselKN_stieltjes`).

So `F` is not real off the positive axis, and `F(z) ∈ ℂ ∖ (−∞, 0]` for `|ph z| ≤ π` (`besselKN_mem_slitPlane`): the principal logarithm of
`F` is holomorphic there. This is used in `Section18Nemes.lean` for the phase `θ_ν`.
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

theorem hankNorm2L_ray_eq (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    hankNorm2L ν (2 * Real.log y - π / 2 * I) = ((√(2 / π) * y * Real.exp (y ^ 2) * besselKr ν (y ^ 2) : ℝ) : ℂ) := by
  have h := besselKN_log ν (pow_pos hy 2)
  rw [Real.sqrt_sq hy.le] at h
  rw [hankNorm2L_eq_conj, conj_ofReal, ← conj_ofReal (_ * _), ← h, besselKN]
  congr 2
  simp only [map_sub, map_mul, conj_ofReal, map_ofNat, map_div₀, conj_I, Real.log_pow]
  push_cast; ring

/-- The density `r(y) = π^{−1}(2/π)^{½}y²e^{−y²}K_ν(y²)`. -/
noncomputable def nemR (ν y : ℝ) : ℝ := √(2 / π) / π * (y ^ 2 * Real.exp (-y ^ 2) * besselKr ν (y ^ 2))

theorem nemR_pos (ν : ℝ) {y : ℝ} (hy : 0 < y) : 0 < nemR ν y := by
  have := besselKr_pos ν (pow_pos hy 2)
  have := Real.pi_pos
  rw [nemR]; positivity

theorem continuousOn_nemR (ν : ℝ) : ContinuousOn (nemR ν) (Ioi 0) := by
  unfold nemR
  have : ContinuousOn (fun y : ℝ => besselKr ν (y ^ 2)) (Ioi 0) :=
    (continuousOn_besselKr ν).comp (by fun_prop) fun y hy => pow_pos (mem_Ioi.1 hy) 2
  exact continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul this)

/-- `√π2^{−s}Γ(s + ν)Γ(s − ν)/Γ(s + ½)`, `s = j + 3/2`. -/
noncomputable def nemG (ν : ℝ) (j : ℕ) : ℂ := (√π : ℝ) * 2 ^ (-((j : ℂ) + 3 / 2)) *
  (Gamma ((j : ℂ) + 3 / 2 + ν) * Gamma ((j : ℂ) + 3 / 2 - ν) / Gamma ((j : ℂ) + 3 / 2 + 1 / 2))

section

variable {ν : ℝ} (hν : |ν| < 3 / 2)
include hν

theorem nemG_ne_zero (j : ℕ) : nemG ν j ≠ 0 := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨h1, h2⟩ := abs_lt.1 hν
  refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne') (cpow_ne_zero_iff.2 (Or.inl two_ne_zero)))
    (div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos ?_) (Gamma_ne_zero_of_re_pos ?_)) (Gamma_ne_zero_of_re_pos ?_))
  · simp; linarith
  · simp; linarith
  · simp; linarith

theorem integral_nemR (j : ℕ) : ((∫ y in Ioi (0 : ℝ), y ^ (2 * j) * nemR ν y : ℝ) : ℂ) = ((√(2 / π) / π / 2 : ℝ) : ℂ) * nemG ν j := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have h := integral_exp_neg_besselK (s := (j : ℂ) + 3 / 2) (ν := (ν : ℂ)) (by simpa using by linarith)
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (g := fun t : ℝ => (t : ℂ) ^ ((j : ℂ) + 3 / 2 - 1) * cexp (-t) * besselK ν t) two_pos] at h
  rw [nemG, ← h, ← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have hy2 : 0 < y ^ 2 := pow_pos hy0 2
  have e1 : ((y ^ 2 : ℝ) : ℂ) ^ ((j : ℂ) + 3 / 2 - 1) = ((y ^ (2 * j + 1) : ℝ) : ℂ) := by
    rw [show (j : ℂ) + 3 / 2 - 1 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hy2.le]
    congr 1
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast y (2 * j + 1)]; congr 1; push_cast; ring
  simp only [Real.rpow_two]
  rw [e1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← besselKr_eq ν hy2, real_smul, nemR, ← ofReal_neg, ← ofReal_exp]
  push_cast; ring

theorem integrableOn_nemR (j : ℕ) : IntegrableOn (fun y : ℝ => y ^ (2 * j) * nemR ν y) (Ioi 0) := by
  by_contra h
  have h1 := integral_nemR hν j
  rw [integral_undef h, ofReal_zero, zero_eq_mul] at h1
  have hπ := Real.pi_pos
  exact h1.elim (ofReal_ne_zero.2 (by positivity)) (nemG_ne_zero hν j)

/-- `a_{j+1}(ν) = (−1)^{j+1}2cos(νπ)∫₀^∞y^{2j}r(y)dy`. -/
theorem hankelA_eq_moment (hc : cos (ν * π) ≠ 0) (j : ℕ) :
    hankelA ν (j + 1) = (-1) ^ (j + 1) * (2 * cos (ν * π)) * ((∫ y in Ioi (0 : ℝ), y ^ (2 * j) * nemR ν y : ℝ) : ℂ) := by
  rw [integral_nemR hν]
  have hπ := Real.pi_pos
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  obtain ⟨h1, h2⟩ := abs_lt.1 hν
  have h22 : (2 : ℂ) ^ (-(1 : ℂ)) = 1 / 2 := by rw [cpow_neg_one]; norm_num
  induction j with
  | zero =>
    have hν1 : (1 / 2 + ν : ℂ) ≠ 0 := fun h => hc (by
      rw [show (ν : ℂ) = -(1 / 2) by linear_combination h, show -(1 / 2 : ℂ) * π = -(π / 2) by ring, Complex.cos_neg, Complex.cos_pi_div_two])
    have hν2 : (1 / 2 - ν : ℂ) ≠ 0 := fun h => hc (by
      rw [show (ν : ℂ) = 1 / 2 by linear_combination -h, show (1 / 2 : ℂ) * π = π / 2 by ring, Complex.cos_pi_div_two])
    have hrefl : Gamma (1 / 2 + ν) * Gamma (1 / 2 - ν) = π / cos (ν * π) := by
      have := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + ν)
      rw [show (1 : ℂ) - (1 / 2 + ν) = 1 / 2 - ν by ring, show (π : ℂ) * (1 / 2 + ν) = ν * π + π / 2 by ring, Complex.sin_add_pi_div_two] at this
      exact this
    have hG : Gamma (3 / 2 + ν) * Gamma (3 / 2 - ν) = (1 / 2 + ν) * (1 / 2 - ν) * (π / cos (ν * π)) := by
      rw [show (3 / 2 + ν : ℂ) = (1 / 2 + ν) + 1 by ring, show (3 / 2 - ν : ℂ) = (1 / 2 - ν) + 1 by ring, Complex.Gamma_add_one _ hν1,
        Complex.Gamma_add_one _ hν2, ← hrefl]; ring
    have hs : √(2 / π) * √π * ((2 : ℝ) ^ (-(3 / 2) : ℝ)) = 1 / 2 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hπ.ne', Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; norm_num
    have hs' : ((√(2 / π) : ℝ) : ℂ) * ((√π : ℝ) : ℂ) * (2 : ℂ) ^ (-(3 / 2) : ℂ) = 1 / 2 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hs
      simp only [ofReal_mul, ofReal_cpow two_pos.le] at this
      push_cast at this; exact this
    rw [hankelA_succ, hankelA_zero, nemG]
    simp only [Nat.cast_zero, zero_add]
    rw [hG, show (3 / 2 + 1 / 2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one]
    push_cast at hs' ⊢
    field_simp at hs' ⊢
    linear_combination (4 - 16 * (ν : ℂ) ^ 2) * hs'
  | succ j ih =>
    have e1 : ((j : ℂ) + 3 / 2 + ν) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [j.cast_nonneg (α := ℝ)]
    have e2 : ((j : ℂ) + 3 / 2 - ν) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [j.cast_nonneg (α := ℝ)]
    have e3 : ((j : ℂ) + 3 / 2 + 1 / 2) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [j.cast_nonneg (α := ℝ)]
    have hstep : nemG ν (j + 1) = 1 / 2 * ((j + 3 / 2 + ν) * (j + 3 / 2 - ν) / (j + 2)) * nemG ν j := by
      rw [nemG, nemG]; push_cast
      rw [show (j : ℂ) + 1 + 3 / 2 + ν = (j + 3 / 2 + ν) + 1 by ring, show (j : ℂ) + 1 + 3 / 2 - ν = (j + 3 / 2 - ν) + 1 by ring,
        show (j : ℂ) + 1 + 3 / 2 + 1 / 2 = (j + 3 / 2 + 1 / 2) + 1 by ring, Complex.Gamma_add_one _ e1, Complex.Gamma_add_one _ e2,
        Complex.Gamma_add_one _ e3, show -((j : ℂ) + 1 + 3 / 2) = -(j + 3 / 2) + -1 by ring, cpow_add _ _ two_ne_zero, h22,
        show (j : ℂ) + 2 = j + 3 / 2 + 1 / 2 by ring]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have h4 : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
    rw [hankelA_succ, ih, hstep]
    push_cast
    rw [show (j : ℂ) + 1 + 1 = j + 2 by ring, pow_succ _ (j + 1)]
    field_simp
    ring

/-- **The one-term Boyd representation**: `F(z) = 1 − 2cos(νπ)∫₀^∞r(y)/(z + y²)dy`, `|ph z| < π`. -/
theorem besselKN_stieltjes (hc : cos (ν * π) ≠ 0) {v : ℂ} (hv : |v.im| < π) :
    IntegrableOn (fun y : ℝ => (nemR ν y : ℂ) / (cexp v + (y : ℂ) ^ 2)) (Ioi 0) ∧
    besselKN ν v = 1 - 2 * cos (ν * π) * ∫ y in Ioi (0 : ℝ), (nemR ν y : ℂ) / (cexp v + (y : ℂ) ^ 2) := by
  obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
  set z := cexp v with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero v
  have hzs : z ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]; refine ⟨?_, hz0⟩
    rw [hz, ← log_im, log_exp hv1 hv2.le]; exact hv2.ne
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hzs
  have hint (j : ℕ) : IntegrableOn (fun y : ℝ => ((y ^ (2 * j) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2)) (Ioi 0) := by
    refine ((integrableOn_nemR hν j).norm.div_const c₀).mono' ?_ (Eventually.of_forall fun y => ?_)
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div (continuous_ofReal.comp_continuousOn (((continuous_pow _).continuousOn).mul (continuousOn_nemR ν)))
        (by fun_prop) fun y _ => add_sq_ne_zero_of_slit hzs y
    · rw [norm_div, norm_real]; exact div_le_div_of_nonneg_left (norm_nonneg _) hc₀ (hlow y)
  -- the statement for `m + 1` terms
  have key : ∀ m : ℕ, z ^ m * (besselKN ν v - ∑ k ∈ Finset.range (m + 1), hankelA ν k / z ^ k) = (-1) ^ (m + 1) * (2 * cos (ν * π)) *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * m) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2) := by
    -- many terms
    obtain ⟨N0, hN0, hb⟩ := hankRem1_boyd (ν : ℂ)
    have big : ∀ m : ℕ, N0 ≤ m + 1 → z ^ m * (besselKN ν v - ∑ k ∈ Finset.range (m + 1), hankelA ν k / z ^ k) =
        (-1) ^ (m + 1) * (2 * cos (ν * π)) * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * m) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2) := fun m hm => by
      have h := hb (m + 1) hm (v + π / 2 * I) (by simp; linarith) (by simp; linarith)
      have e : -I * cexp (v + π / 2 * I) = z := by rw [exp_add_half_pi_I, ← hz]; linear_combination (-z) * I_sq
      rw [e, Nat.add_sub_cancel] at h
      have e2 : hankRem1 ν (m + 1) (v + π / 2 * I) = besselKN ν v - ∑ k ∈ Finset.range (m + 1), hankelA ν k / z ^ k := by
        rw [hankRem1, besselKN, hankS, sum_shift_half]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [neg_mul, Complex.exp_neg, Complex.exp_natCast_mul, ← hz, div_eq_mul_inv]
      rw [e2] at h
      rw [h]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : (0 : ℝ) < y := hy
      rw [hankNorm2L_ray_eq ν hy0, ← ofReal_mul]; congr 2
      rw [nemR, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show -2 * y ^ 2 = -y ^ 2 + -y ^ 2 by ring, Real.exp_add]
      have : Real.exp (-y ^ 2) * Real.exp (y ^ 2) = 1 := by rw [← Real.exp_add]; simp
      field_simp
      linear_combination (besselKr ν (y ^ 2) * y ^ (2 * m + 1)) * this
    -- descent
    have down : ∀ d m : ℕ, N0 ≤ m + d + 1 → z ^ m * (besselKN ν v - ∑ k ∈ Finset.range (m + 1), hankelA ν k / z ^ k) =
        (-1) ^ (m + 1) * (2 * cos (ν * π)) * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * m) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2) := by
      intro d
      induction d with
      | zero => exact fun m hm => big m hm
      | succ d ih =>
        intro m hm
        have h := ih (m + 1) (by omega)
        have hI : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * (m + 1)) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2) =
            ((∫ y in Ioi (0 : ℝ), y ^ (2 * m) * nemR ν y : ℝ) : ℂ) -
              z * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * m) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2) := by
          rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub (show Integrable (fun y : ℝ => ((y ^ (2 * m) * nemR ν y : ℝ) : ℂ)) (volume.restrict (Ioi 0)) from
              (integrableOn_nemR hν m).ofReal) ((hint m).const_mul z)]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
          have := add_sq_ne_zero_of_slit hzs y
          rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
          push_cast; field_simp; ring
        rw [hI, Finset.sum_range_succ, hankelA_eq_moment hν hc m, pow_succ z m, pow_succ (-1 : ℂ) (m + 1)] at h
        have hzm : z ^ m ≠ 0 := pow_ne_zero m hz0
        generalize (∫ y in Ioi (0 : ℝ), ((y ^ (2 * m) * nemR ν y : ℝ) : ℂ) / (z + (y : ℂ) ^ 2)) = J at *
        generalize ((∫ y in Ioi (0 : ℝ), y ^ (2 * m) * nemR ν y : ℝ) : ℂ) = M at *
        generalize ∑ k ∈ Finset.range (m + 1), hankelA ν k / z ^ k = T at *
        generalize (-1 : ℂ) ^ (m + 1) = s at *
        refine mul_left_cancel₀ hz0 ?_
        field_simp at h
        linear_combination h
    exact fun m => down N0 m (by omega)
  have h0 := key 0
  have hi := hint 0
  simp only [mul_zero, pow_zero, one_mul, zero_add, Finset.range_one, Finset.sum_singleton, hankelA_zero, div_one, pow_one] at h0 hi
  exact ⟨hi, by linear_combination h0⟩

/-- `F(z)` is not real for `0 < |ph z| < π`. -/
theorem im_besselKN_ne_zero (hc : cos (ν * π) ≠ 0) {v : ℂ} (hv : |v.im| < π) (h0 : v.im ≠ 0) : (besselKN ν v).im ≠ 0 := by
  obtain ⟨hi, he⟩ := besselKN_stieltjes hν hc hv
  obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
  set z := cexp v with hz
  have hzi : z.im ≠ 0 := by
    rw [hz, exp_im]
    refine mul_ne_zero (Real.exp_pos _).ne' fun h => h0 ?_
    rcases lt_trichotomy v.im 0 with h' | h' | h'
    · exact absurd h (Real.sin_neg_of_neg_of_neg_pi_lt h' hv1).ne
    · exact h'
    · exact absurd h (Real.sin_pos_of_pos_of_lt_pi h' hv2).ne'
  have him (y : ℝ) : ((nemR ν y : ℂ) / (z + (y : ℂ) ^ 2)).im = -z.im * (nemR ν y / normSq (z + (y : ℂ) ^ 2)) := by
    rw [div_eq_mul_inv, im_ofReal_mul, inv_im, ← ofReal_pow, add_im, ofReal_im, add_zero]; ring
  have hns (y : ℝ) : 0 < normSq (z + (y : ℂ) ^ 2) := normSq_pos.2 fun h => hzi (by
    have := congrArg im h; rwa [← ofReal_pow, add_im, ofReal_im, add_zero, zero_im] at this)
  have hint : (∫ y in Ioi (0 : ℝ), (nemR ν y : ℂ) / (z + (y : ℂ) ^ 2)).im = -z.im * ∫ y in Ioi (0 : ℝ), nemR ν y / normSq (z + (y : ℂ) ^ 2) := by
    rw [← integral_const_mul, ← integral_congr_ae (Eventually.of_forall him)]
    exact (integral_im hi).symm
  have hi2 : IntegrableOn (fun y : ℝ => nemR ν y / normSq (z + (y : ℂ) ^ 2)) (Ioi 0) := by
    refine (hi.im.const_mul (-z.im)⁻¹).congr (Eventually.of_forall fun y => ?_)
    have := him y
    simp only [RCLike.im_to_complex]
    rw [this, inv_mul_cancel_left₀ (neg_ne_zero.2 hzi)]
  have hpos : 0 < ∫ y in Ioi (0 : ℝ), nemR ν y / normSq (z + (y : ℂ) ^ 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => (div_pos (nemR_pos ν hy) (hns y)).le) hi2]
    have : Ioi (0 : ℝ) ⊆ Function.support fun y : ℝ => nemR ν y / normSq (z + (y : ℂ) ^ 2) := fun y hy => (div_pos (nemR_pos ν hy) (hns y)).ne'
    rw [inter_eq_right.2 this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have hcr : (cos (ν * π) : ℂ) = ((Real.cos (ν * π) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcr] at hc he
  rw [he, sub_im, one_im, zero_sub, show (2 : ℂ) * ((Real.cos (ν * π) : ℝ) : ℂ) = ((2 * Real.cos (ν * π) : ℝ) : ℂ) by push_cast; ring,
    im_ofReal_mul, hint]
  exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.1 hc)) (mul_ne_zero (neg_ne_zero.2 hzi) hpos.ne'))

end

/-- `F(z) ∉ (−∞, 0]` for `|ph z| ≤ π`. -/
theorem besselKN_mem_slitPlane {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 3 / 2) (hint : ν ≠ 1) (hhalf : ν ≠ 1 / 2) {v : ℂ} (hv : |v.im| ≤ π) :
    besselKN ν v ∈ slitPlane := by
  have hπ := Real.pi_pos
  have hν : |ν| < 3 / 2 := by rw [abs_of_pos h0]; exact h1
  have hni : ∀ n : ℤ, ν ≠ n := fun n h => by
    rw [h] at h0 h1 hint
    have a : (0 : ℤ) < n := by exact_mod_cast h0
    have b : n < 2 := by
      have : (n : ℝ) < 2 := by linarith
      exact_mod_cast this
    exact hint (by rw [show n = 1 by omega]; norm_num)
  have hc : Real.cos (ν * π) ≠ 0 := by
    rcases lt_or_gt_of_ne hhalf with h | h
    · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)).ne
  have hc' : cos ((ν : ℂ) * π) ≠ 0 := by exact_mod_cast ofReal_ne_zero.2 hc
  have edge (x : ℝ) : besselKN ν (x + π * I) ∈ slitPlane := by
    have h := besselKN_log_add_pi hni (Real.exp_pos x)
    rw [Real.log_exp] at h
    refine mem_slitPlane_iff.2 (Or.inr ?_)
    have hK := besselKr_pos ν (Real.exp_pos x)
    rw [h, im_ofReal_mul]
    refine mul_ne_zero (by positivity) ?_
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add]
    exact mul_ne_zero hc hK.ne'
  have ev (v : ℂ) : v = (v.re : ℂ) + v.im * I := (re_add_im v).symm
  rcases hv.lt_or_eq with h | h
  · by_cases hi : v.im = 0
    · rw [ev v, hi, ofReal_zero, zero_mul, add_zero, ← Real.log_exp v.re, besselKN_log ν (Real.exp_pos _)]
      exact ofReal_mem_slitPlane (besselKN_log_pos ν (Real.exp_pos _))
    · exact mem_slitPlane_iff.2 (Or.inr (im_besselKN_ne_zero hν hc' h hi))
  · rcases (abs_eq hπ.le).1 h with h | h
    · rw [ev v, h]; exact edge _
    · have := edge v.re
      rw [show v = conj ((v.re : ℂ) + π * I) by apply Complex.ext <;> simp [h], besselKN_conj]
      rw [mem_slitPlane_iff] at this ⊢
      simpa using this

end Azurite.DLMF
