/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Weber
public import Azurite.Texts.DLMF.Chapter10.Section22Exp

@[expose] public section

/-!
# DLMF §10.22(iv): 10.22.68 and 10.22.66

**10.22.68**: `(J_s² − J_{−s}²)/sin sπ → 2J₀Y₀` and `(I_s − I_{−s})/sin sπ → −(2/π)K₀` as `s → 0+`
in 10.22.67. `integral_mix_JJ` integrates 10.22.67 (`p² = u`) against `u^{−m}e^{−x²/(4u)}`;
`m = ½` gives **10.22.66**, with `Q_ν` from DLMF 14.3.7.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### DLMF 10.22.68 -/

theorem exists_norm_besselJ_small_le {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ,
    ‖ν‖ ≤ 1 / 2 → ∀ t : ℝ, 0 < t → ‖besselJ ν (a * t)‖ ≤ C * (t ^ (-(1 / 2) : ℝ) + 1) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := 1 / 2) (by norm_num)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform ha (1 / 2)
  refine ⟨A + B, by positivity, fun ν hν t ht => ?_⟩
  have hp : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht _
  rcases le_total t 1 with h | h
  · have h1 := hA ν hν t ht h
    have h2 : t ^ ν.re ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht h
      (by linarith [(abs_le.1 ((abs_re_le_norm ν).trans hν)).1])
    have h3 := mul_le_mul_of_nonneg_left h2 hA0
    nlinarith
  · have h1 := hB ν hν t h
    nlinarith

theorem exists_norm_besselY_small_le {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ,
    ‖ν‖ ≤ 1 / 2 → ∀ t : ℝ, 0 < t → ‖besselY ν (a * t)‖ ≤ C * (t ^ (-(1 / 2) : ℝ) + 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_besselY_near_zero_bound
  refine ⟨K * (a ^ (-(1 / 2) : ℝ) + 1), by positivity, fun ν hν t ht => ?_⟩
  have h1 := hK ν hν (a * t) (mul_pos ha ht)
  rw [ofReal_mul, Real.mul_rpow ha.le ht.le] at h1
  have p1 : 0 < a ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ha _
  have p2 : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht _
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  nlinarith

/-- **DLMF 10.22.68** (`ℜp² > 0`):
`∫₀^∞ te^{−p²t²}J₀(at)Y₀(at)dt = −(2πp²)^{−1}e^{−a²/(2p²)}K₀(a²/(2p²))`. -/
theorem dlmf_10_22_68 {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : 0 < (p ^ 2).re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * besselJ 0 (a * t) * besselY 0 (a * t) =
      -(1 / (2 * π * p ^ 2)) * cexp (-(a ^ 2 / (2 * p ^ 2))) * besselK 0 (a ^ 2 / (2 * p ^ 2)) := by
  set q := p ^ 2 with hq
  have hq0 : q ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  set z : ℂ := a ^ 2 / (2 * q) with hz
  have hz0 : z ≠ 0 := div_ne_zero (pow_ne_zero _ hac) (mul_ne_zero two_ne_zero hq0)
  set κ : ℝ → ℂ := fun s => ((Real.tan (s * π / 2) : ℝ) : ℂ) with hκ
  have hκ0 : Tendsto κ (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun s : ℝ => Real.tan (s * π / 2)) 0 :=
      (Real.continuousAt_tan.2 (by simp)).comp (f := fun s : ℝ => s * π / 2)
        (g := Real.tan) (by fun_prop)
    have h2 : Tendsto (fun s : ℝ => Real.tan (s * π / 2)) (𝓝[>] 0) (𝓝 0) := by
      have := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h3 := (continuous_ofReal.tendsto 0).comp h2
    rw [ofReal_zero] at h3
    exact h3
  set G : ℝ → ℝ → ℂ := fun s t => t * cexp (-(q * (t : ℂ) ^ 2)) *
    ((besselY (s : ℂ) (a * t) + κ s * besselJ (s : ℂ) (a * t)) *
      (besselJ (s : ℂ) (a * t) + besselJ (-(s : ℂ)) (a * t))) with hG
  have hsn : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), ∀ n : ℤ, (s : ℂ) ≠ n := fun s hs n e => by
    have h1 : s = n := by exact_mod_cast e
    have h2 : (0 : ℝ) < n := h1 ▸ hs.1
    have h3 : (n : ℝ) < 1 := by rw [← h1]; linarith [hs.2]
    have h4 : 0 < n := by exact_mod_cast h2
    have h5 : n < 1 := by exact_mod_cast h3
    omega
  have hval : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), ∫ t in Ioi (0 : ℝ), G s t =
      -(1 / (π * q)) * cexp (-z) *
        (π / 2 * (besselI (-(s : ℂ)) z - besselI (s : ℂ) z) / Complex.sin (s * π)) := fun s hs => by
    have hsin := (sin_mul_pi_ne_zero_iff (s : ℂ)).2 (hsn s hs)
    have c1 : -1 < (s : ℂ).re := by rw [ofReal_re]; linarith [hs.1]
    have c2 : -1 < (-(s : ℂ)).re := by rw [neg_re, ofReal_re]; linarith [hs.2]
    have hcos : Complex.cos (s * π / 2) ≠ 0 := by
      have h1 : 0 < Real.cos (s * π / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
      have : ((Real.cos (s * π / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
      push_cast at this; exact this
    have hk : 1 - Complex.cos (s * π) = κ s * Complex.sin (s * π) := by
      have e1 := Complex.cos_two_mul (s * π / 2)
      have e2 := Complex.sin_two_mul (s * π / 2)
      rw [show 2 * ((s : ℂ) * π / 2) = s * π by ring] at e1 e2
      have e3 := Complex.sin_sq_add_cos_sq ((s : ℂ) * π / 2)
      simp only [hκ]
      push_cast
      rw [e1, e2, Complex.tan_eq_sin_div_cos]
      field_simp
      linear_combination (-2 : ℂ) * e3
    have e : ∀ t : ℝ, G s t = (Complex.sin (s * π))⁻¹ * gaussJJ a a s q t -
        (Complex.sin (s * π))⁻¹ * gaussJJ a a (-(s : ℂ)) q t := fun t => by
      simp only [hG, gaussJJ]
      have hk' : κ s = (1 - Complex.cos (s * π)) * (Complex.sin (s * π))⁻¹ := by
        rw [hk, mul_inv_cancel_right₀ hsin]
      rw [dlmf_10_2_3 (hsn s hs), hk', div_eq_mul_inv]; ring
    simp only [e]
    rw [integral_sub ((integrableOn_gaussJJ ha ha c1 hp).const_mul _)
      ((integrableOn_gaussJJ ha ha c2 hp).const_mul _), integral_const_mul, integral_const_mul,
      integral_gaussJJ ha ha c1 hp, integral_gaussJJ ha ha c2 hp,
      show ((a : ℂ) ^ 2 + a ^ 2) / (4 * q) = z by rw [hz]; field_simp; ring,
      show (a : ℂ) * a / (2 * q) = z by rw [hz]; ring]
    field_simp
    ring
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_small_le ha
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselY_small_le ha
  have hL : Tendsto (fun s => ∫ t in Ioi (0 : ℝ), G s t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), t * cexp (-(q * (t : ℂ) ^ 2)) *
        ((besselY 0 (a * t) + 0 * besselJ 0 (a * t)) * (besselJ 0 (a * t) + besselJ 0 (a * t))))) := by
    have i1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 0) (by norm_num)
      (by norm_num) hp
    have i2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 1) (by norm_num)
      (by norm_num) hp
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun s => ?_) ?_
      ((i1.add i2).const_mul (4 * ((B + A) * A))) ?_
    · have cY := continuousOn_besselY_scaled (s : ℂ) ha
      have cJ := continuousOn_besselJ_scaled (s : ℂ) ha
      have cJ' := continuousOn_besselJ_scaled (-(s : ℂ)) ha
      exact ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * cexp (-(q * (t : ℂ) ^ 2))
        ).continuousOn.mul ((cY.add (continuousOn_const.mul cJ)).mul (cJ.add
          cJ'))).aestronglyMeasurable measurableSet_Ioi
    · have hκ1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖κ s‖ ≤ 1 := by
        have := hκ0.norm
        rw [norm_zero] at this
        exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => le_of_lt h
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hκ1] with s hs hk
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hs1 : ‖(s : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2.le
      have p2 : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
      have b1 := hB s hs1 t ht0
      have b2 := hA s hs1 t ht0
      have b3 := hA (-(s : ℂ)) (by rwa [norm_neg]) t ht0
      have ht2 : t * (t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) = 1 := by
        rw [← Real.rpow_add ht0, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num,
          Real.rpow_neg_one, mul_inv_cancel₀ ht0.ne']
      set y := t ^ (-(1 / 2) : ℝ)
      have hE := Real.exp_pos (-q.re * t ^ 2)
      simp only [hG, Pi.add_apply, Real.rpow_two, Real.rpow_one, Real.rpow_zero]
      rw [norm_mul, norm_mul, norm_mul (_ + _), norm_real, Real.norm_of_nonneg ht0.le, norm_exp,
        ← ofReal_pow t, neg_re, re_mul_ofReal, ← neg_mul]
      calc _ ≤ t * Real.exp (-q.re * t ^ 2) * ((B * (y + 1) + 1 * (A * (y + 1))) *
            (A * (y + 1) + A * (y + 1))) := by
            gcongr
            · refine (norm_add_le _ _).trans ?_
              rw [norm_mul]; gcongr
            · exact (norm_add_le _ _).trans (by gcongr)
        _ = Real.exp (-q.re * t ^ 2) * ((B + A) * A) * 2 * (t * (y + 1) ^ 2) := by ring
        _ ≤ Real.exp (-q.re * t ^ 2) * ((B + A) * A) * 2 * (2 * (1 + t)) := by
            have h7 : t * (y + 1) ^ 2 ≤ 2 * (1 + t) := by
              have h8 := mul_nonneg ht0.le (sq_nonneg (y - 1))
              have h9 : t * (y + 1) ^ 2 = 2 * (1 + t) - t * (y - 1) ^ 2 := by
                linear_combination 2 * ht2
              linarith
            gcongr
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hat : (a : ℂ) * t ≠ 0 := mul_ne_zero hac (ofReal_ne_zero.2 (ne_of_gt ht))
      have hs0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      have cY : Tendsto (fun s : ℝ => besselY (s : ℂ) (a * t)) (𝓝[>] 0) (𝓝 (besselY 0 (a * t))) :=
        ((dlmf_10_2_3_entire_nu hat).continuous.tendsto 0).comp hs0
      have dJ : Differentiable ℂ fun μ : ℂ => besselJ μ (a * t) := by
        simpa using differentiable_besselJ_scaled_nu ha ht 0
      have cJ : Tendsto (fun s : ℝ => besselJ (s : ℂ) (a * t)) (𝓝[>] 0) (𝓝 (besselJ 0 (a * t))) :=
        (dJ.continuous.tendsto 0).comp hs0
      have cJ' : Tendsto (fun s : ℝ => besselJ (-(s : ℂ)) (a * t)) (𝓝[>] 0)
          (𝓝 (besselJ 0 (a * t))) := by
        have := (dJ.continuous.tendsto (-0)).comp hs0.neg
        rw [neg_zero] at this
        exact this
      exact ((cY.add (hκ0.mul cJ)).mul (cJ.add cJ')).const_mul _
  have hR : Tendsto (fun s : ℝ => -(1 / (π * q)) * cexp (-z) *
      (π / 2 * (besselI (-(s : ℂ)) z - besselI (s : ℂ) z) / Complex.sin (s * π))) (𝓝[>] 0)
      (𝓝 (-(1 / (π * q)) * cexp (-z) * besselK 0 z)) := by
    have h1 := tendsto_besselK_int 0 hz0
    rw [Int.cast_zero] at h1
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0
      ofReal_zero).mono_left nhdsWithin_le_nhds, ?_⟩)).const_mul _
    filter_upwards [self_mem_nhdsWithin] with s hs using ofReal_ne_zero.2 (ne_of_gt hs)
  have hE := tendsto_nhds_unique hL (hR.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      using (hval s hs).symm))
  have e2 : ∀ t : ℝ, (t : ℂ) * cexp (-(q * (t : ℂ) ^ 2)) *
      ((besselY 0 (a * t) + 0 * besselJ 0 (a * t)) * (besselJ 0 (a * t) + besselJ 0 (a * t))) =
      2 * (t * cexp (-(q * (t : ℂ) ^ 2)) * besselJ 0 (a * t) * besselY 0 (a * t)) := fun t => by ring
  simp only [e2] at hE
  rw [integral_const_mul] at hE
  linear_combination (1 / 2 : ℂ) * hE

/-! ### Mixtures of 10.22.67 -/

/-- `∫₀^∞ σ^{m−1}e^{−Pσ}I_ν(Bσ)dσ`, `ℜP > B > 0`. -/
theorem integral_besselI_laplace {m ν P : ℂ} {B : ℝ} (hB : 0 < B) (hP : B < P.re)
    (h : 0 < (m + ν).re) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (m - 1) * cexp (-(P * s)) * besselI ν (B * s) =
      (1 / 2 * B : ℂ) ^ ν / P ^ (m + ν) * Gamma (m + ν) *
        hypRegSeries ((m + ν) / 2) ((m + ν + 1) / 2) (ν + 1) ((B : ℂ) ^ 2 / P ^ 2) := by
  have hBc : (B : ℂ) ≠ 0 := ofReal_ne_zero.2 hB.ne'
  have hP0 : 0 < P.re := hB.trans hP
  have hPn : P ≠ 0 := by intro e; rw [e, zero_re] at hP0; exact lt_irrefl _ hP0
  have h1 := dlmf_10_22_49 (μ := m) (ν := ν) (a := P) (b := I * B) h
    (mul_ne_zero I_ne_zero hBc) (by simp; linarith) (by simp; linarith)
  have e1 : ∀ s ∈ Ioi (0 : ℝ), (s : ℂ) ^ (m - 1) * cexp (-(P * s)) * besselJ ν (I * B * s) =
      cexp (ν * π * I / 2) * ((s : ℂ) ^ (m - 1) * cexp (-(P * s)) * besselI ν (B * s)) :=
    fun s hs => by
      have hre : 0 < ((B : ℂ) * s).re := by
        rw [← ofReal_mul, ofReal_re]; exact mul_pos hB hs
      rw [mul_assoc I, besselJ_I_mul hre]; ring
  have hx : ‖(B : ℂ) ^ 2 / P ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow, norm_div, norm_real, Real.norm_of_nonneg hB.le]
    refine pow_lt_one₀ (by positivity) ?_ two_ne_zero
    rw [div_lt_one (norm_pos_iff.2 hPn)]
    exact hP.trans_le (re_le_norm P)
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
    half_I_mul_cpow (by rwa [ofReal_re]), show -((I * (B : ℂ)) ^ 2 / P ^ 2) = B ^ 2 / P ^ 2 by
      rw [mul_pow, I_sq]; ring, hyp2F1Reg_eq_series _ _ _ hx] at h1
  have hE := Complex.exp_ne_zero (ν * π * I / 2)
  refine mul_left_cancel₀ hE ?_
  rw [h1]; ring

theorem integral_comp_inv_four (g : ℝ → ℂ) :
    ∫ s in Ioi (0 : ℝ), (1 / (4 * (s : ℂ) ^ 2)) * g (1 / (4 * s)) = ∫ u in Ioi (0 : ℝ), g u := by
  have h1 := integral_comp_rpow_Ioi g (p := -1) (by norm_num)
  have h2 := integral_comp_mul_left_Ioi (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)))
    0 (b := 4) (by norm_num)
  rw [mul_zero, h1] at h2
  have h3 : ∫ u in Ioi (0 : ℝ), g u = (4 : ℂ) * ((4 : ℝ)⁻¹ • ∫ u in Ioi (0 : ℝ), g u) := by
    rw [real_smul]; push_cast; ring
  rw [h3, ← h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  have e1 : (4 * s) ^ (-1 : ℝ) = 1 / (4 * s) := by rw [Real.rpow_neg_one, one_div]
  have e2 : (4 * s) ^ ((-1 : ℝ) - 1) = 1 / (16 * s ^ 2) := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [one_div]; congr 1; ring
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  simp only [e1, e2, real_smul]
  rw [abs_neg, abs_one]
  push_cast; field_simp; ring

/-- The kernel `u^{−m}e^{−x²/(4u)}e^{−ut²}`. -/
noncomputable def gaussMixK (x : ℝ) (m : ℂ) (t u : ℝ) : ℂ :=
  (u : ℂ) ^ (-m) * cexp (-((x : ℂ) ^ 2 / (4 * u))) * cexp (-(u * (t : ℂ) ^ 2))

theorem integral_mix_JJ {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) {ν m : ℂ}
    (hν : -(1 / 2) < ν.re) (hm : 0 < (m + ν).re) :
    IntegrableOn (fun t : ℝ => t * besselJ ν (b * t) * besselJ ν (c * t) *
      ∫ u in Ioi (0 : ℝ), gaussMixK x m t u) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t * besselJ ν (b * t) * besselJ ν (c * t) *
        ∫ u in Ioi (0 : ℝ), gaussMixK x m t u =
      1 / 2 * (4 : ℂ) ^ m * ((b * c : ℝ) : ℂ) ^ ν / ((x ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) ^ (m + ν) *
        Gamma (m + ν) * hypRegSeries ((m + ν) / 2) ((m + ν + 1) / 2) (ν + 1)
          (((2 * b * c / (x ^ 2 + b ^ 2 + c ^ 2)) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_scaled_le_rpow hb hν.le
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_scaled_le_rpow hc hν.le
  set F : ℝ → ℝ → ℂ := fun t u => t * besselJ ν (b * t) * besselJ ν (c * t) * gaussMixK x m t u with hF
  set g1 : ℝ → ℝ := fun u => u ^ (-m.re) * Real.exp (-(x ^ 2 / (4 * u))) with hg1
  set H : ℝ → ℝ → ℝ := fun t u => B * C * g1 u *
    (t ^ (2 * ν.re + 1) * Real.exp (-u * t ^ (2 : ℝ))) with hH
  have hre1 : ∀ u : ℝ, (-((x : ℂ) ^ 2 / (4 * (u : ℂ)))).re = -(x ^ 2 / (4 * u)) := fun u => by
    rw [show (-((x : ℂ) ^ 2 / (4 * (u : ℂ)))) = ((-(x ^ 2 / (4 * u)) : ℝ) : ℂ) by push_cast; rfl,
      ofReal_re]
  have hre2 : ∀ t u : ℝ, (-((u : ℂ) * (t : ℂ) ^ 2)).re = -u * t ^ 2 := fun t u => by
    rw [show (-((u : ℂ) * (t : ℂ) ^ 2)) = ((-u * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have hjm : ∀ {E : Type} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
      (f : ℝ × ℝ → E), ContinuousOn f (Ioi 0 ×ˢ Ioi 0) → AEStronglyMeasurable f ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro E _ _ f hf
    rw [Measure.prod_restrict]
    exact hf.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hrpow : ∀ e : ℝ, ContinuousOn (fun u : ℝ => u ^ e) (Ioi 0) := fun e u hu =>
    (Real.continuousAt_rpow_const u e (Or.inl (ne_of_gt hu))).continuousWithinAt
  have hg1c : ContinuousOn g1 (Ioi 0) := by
    refine (hrpow _).mul (Real.continuous_exp.comp_continuousOn ?_)
    exact (continuousOn_const.div (by fun_prop) fun u hu => by
      have : (0 : ℝ) < u := hu
      positivity).neg
  have m1 : MapsTo Prod.fst (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun p hp => hp.1
  have m2 : MapsTo Prod.snd (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun p hp => hp.2
  have hHc : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ Ioi 0) := by
    refine (continuousOn_const.mul (hg1c.comp continuousOn_snd m2)).mul
      (((hrpow _).comp continuousOn_fst m1).mul ?_)
    simp only [Real.rpow_two]; fun_prop
  have hKc : ContinuousOn (fun p : ℝ × ℝ => gaussMixK x m p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
    unfold gaussMixK
    refine (ContinuousOn.mul ((ws_continuousOn_cpow (-m)).comp continuousOn_snd m2) ?_).mul
      (by fun_prop)
    refine Complex.continuous_exp.comp_continuousOn ?_
    exact (continuousOn_const.div (by fun_prop) fun p hp => by
      have : (0 : ℝ) < p.2 := hp.2
      exact mul_ne_zero (by norm_num) (ofReal_ne_zero.2 this.ne')).neg
  have hFc : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Ioi 0) := by
    refine (((by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) _).mul
      ((continuousOn_besselJ_scaled ν hb).comp continuousOn_fst m1)).mul
      ((continuousOn_besselJ_scaled ν hc).comp continuousOn_fst m1)).mul hKc
  have hHnn : ∀ t ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (0 : ℝ), 0 ≤ H t u := fun t ht u hu => by
    have h1 : (0 : ℝ) < t := ht
    have h2 : (0 : ℝ) < u := hu
    simp only [hH, hg1]; positivity
  have hHv : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H t u =
      B * C * (1 / 2 * Real.Gamma (ν.re + 1)) *
        ‖(u : ℂ) ^ (-(m + ν) - 1) * cexp (-((x : ℂ) ^ 2 / (4 * u)))‖ := fun u hu => by
    have hu0 : (0 : ℝ) < u := hu
    simp only [hH]
    rw [integral_const_mul, _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hu0,
      norm_mul, norm_cpow_ofReal_pos hu0, norm_exp,
      show (2 * ν.re + 1 + 1) / 2 = ν.re + 1 by ring,
      show -(2 * ν.re + 1 + 1) / 2 = -(ν.re + 1) by ring,
      show (-(m + ν) - 1).re = -m.re + -(ν.re + 1) by simp; ring, Real.rpow_add hu0,
      hre1]
    simp only [hg1]; ring
  have hHi : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (hjm _ hHc)]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : IntegrableOn (fun t : ℝ => t ^ (2 * ν.re + 1) * Real.exp (-u * t ^ (2 : ℝ)))
          (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) hu
      exact hu1.const_mul (B * C * g1 u)
    · refine (((integral_cpow_mul_cexp_neg_inv_scaled hm hx).1.norm.const_mul
        (B * C * (1 / 2 * Real.Gamma (ν.re + 1)))).congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [← hHv u hu]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (hHnn t ht u hu)]
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine hHi.mono' (hjm _ hFc) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have h1 : (0 : ℝ) < p.1 := hp.1
    have h2 : (0 : ℝ) < p.2 := hp.2
    have hpow : p.1 ^ (2 * ν.re + 1) = p.1 * (p.1 ^ ν.re * p.1 ^ ν.re) := by
      rw [Real.rpow_add h1, Real.rpow_one, two_mul, Real.rpow_add h1]; ring
    have hp1 : 0 < p.1 ^ ν.re := Real.rpow_pos_of_pos h1 _
    simp only [Function.uncurry, hF, hH, hg1, gaussMixK, hpow, Real.rpow_two]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h1.le,
      norm_cpow_ofReal_pos h2, norm_exp, norm_exp,
      hre1, hre2, neg_re]
    calc _ ≤ p.1 * (B * p.1 ^ ν.re) * (C * p.1 ^ ν.re) *
          (p.2 ^ (-m.re) * Real.exp (-(x ^ 2 / (4 * p.2))) * Real.exp (-p.2 * p.1 ^ 2)) := by
          gcongr
          · exact hB _ h1
          · exact hC _ h1
      _ = _ := by ring
  have hin : ∀ t : ℝ, ∫ u in Ioi (0 : ℝ), F t u =
      t * besselJ ν (b * t) * besselJ ν (c * t) * ∫ u in Ioi (0 : ℝ), gaussMixK x m t u := fun t =>
    integral_const_mul _ _
  refine ⟨hFi.integral_prod_left.congr (Eventually.of_forall hin), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hin), integral_integral_swap hFi]
  set P : ℝ := x ^ 2 + b ^ 2 + c ^ 2 with hP
  have hP0 : 0 < P := by positivity
  have hbc : 2 * b * c < P := by nlinarith [sq_nonneg (b - c), sq_pos_of_pos hx]
  have e1 : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F t u = (u : ℂ) ^ (-m) *
      cexp (-((x : ℂ) ^ 2 / (4 * u))) * (1 / (2 * u) * cexp (-((b ^ 2 + c ^ 2) / (4 * u))) *
        besselI ν (b * c / (2 * u))) := fun u hu => by
    rw [← integral_gaussJJ hb hc (by linarith) (by rw [ofReal_re]; exact hu), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hF, gaussMixK, gaussJJ]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e1, ← integral_comp_inv_four]
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  have e2 : ∀ s ∈ Ioi (0 : ℝ), 1 / (4 * (s : ℂ) ^ 2) * ((((1 / (4 * s) : ℝ)) : ℂ) ^ (-m) *
      cexp (-((x : ℂ) ^ 2 / (4 * ((1 / (4 * s) : ℝ) : ℂ)))) * (1 / (2 * ((1 / (4 * s) : ℝ) : ℂ)) *
        cexp (-((b ^ 2 + c ^ 2) / (4 * ((1 / (4 * s) : ℝ) : ℂ)))) *
        besselI ν (b * c / (2 * ((1 / (4 * s) : ℝ) : ℂ))))) =
      1 / 2 * (4 : ℂ) ^ m * ((s : ℂ) ^ (m - 1) * cexp (-((P : ℂ) * s)) *
        besselI ν ((2 * b * c : ℝ) * s)) := fun s hs => by
    have hs0 : (0 : ℝ) < s := hs
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    have a1 : (((1 / (4 * s) : ℝ)) : ℂ) ^ (-m) = (4 : ℂ) ^ m * (s : ℂ) ^ m := by
      rw [one_div, ofReal_inv, inv_cpow _ _ (arg_ofReal_pos_ne_pi (by positivity)), cpow_neg, inv_inv,
        ofReal_mul, ofReal_pos_mul_cpow (by norm_num)]; push_cast; rfl
    have a2 : (b : ℂ) * c / (2 * ((1 / (4 * s) : ℝ) : ℂ)) = (2 * b * c : ℝ) * s := by
      push_cast; field_simp; norm_num
    have a3 : cexp (-((P : ℂ) * s)) = cexp (-((x : ℂ) ^ 2 / (4 * ((1 / (4 * s) : ℝ) : ℂ)))) *
        cexp (-((b ^ 2 + c ^ 2) / (4 * ((1 / (4 * s) : ℝ) : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; rw [hP]; push_cast; field_simp; ring
    rw [a1, a2, a3, cpow_sub _ _ hsc, cpow_one]
    generalize besselI _ _ = J
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul,
    integral_besselI_laplace (by positivity) (by rw [ofReal_re]; exact hbc) hm]
  have a4 : (1 / 2 * ((2 * b * c : ℝ) : ℂ)) = ((b * c : ℝ) : ℂ) := by push_cast; ring
  have a5 : ((2 * b * c : ℝ) : ℂ) ^ 2 / (P : ℂ) ^ 2 = (((2 * b * c / P) ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [div_pow]
  rw [a4, a5]; ring

/-! ### DLMF 10.22.66 -/

/-- **DLMF 14.3.7** (definition): the associated Legendre function of the second kind,
`Q^μ_ν(x) = e^{μπi}π^{1/2}Γ(ν+μ+1)(x²−1)^{μ/2}/(2^{ν+1}x^{ν+μ+1})·𝐅(½ν+½μ+1, ½ν+½μ+½; ν+3/2; 1/x²)`,
`x > 1`. -/
noncomputable def assocLegendreQ (μ ν : ℂ) (x : ℝ) : ℂ :=
  cexp (μ * π * I) * ((√π : ℝ) * Gamma (ν + μ + 1) * ((x ^ 2 - 1 : ℝ) : ℂ) ^ (μ / 2) /
    (2 ^ (ν + 1) * (x : ℂ) ^ (ν + μ + 1))) *
      hypRegSeries (ν / 2 + μ / 2 + 1) (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2) ((1 / x ^ 2 : ℝ) : ℂ)

/-- **DLMF 10.22.66** (`ℜν > −½`): `∫₀^∞ e^{−at}J_ν(bt)J_ν(ct)dt =
(π(bc)^{1/2})^{−1}Q_{ν−½}((a² + b² + c²)/(2bc))`. -/
theorem dlmf_10_22_66 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {ν : ℂ}
    (hν : -(1 / 2) < ν.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * besselJ ν (b * t) * besselJ ν (c * t) =
      1 / (π * (√(b * c) : ℝ)) *
        assocLegendreQ 0 (ν - 1 / 2) ((a ^ 2 + b ^ 2 + c ^ 2) / (2 * b * c)) := by
  have hbc : 0 < b * c := mul_pos hb hc
  have h := (integral_mix_JJ hb hc ha hν (m := 1 / 2) (by simp; linarith)).2
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsπ2 : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have e : ∀ t ∈ Ioi (0 : ℝ), t * besselJ ν (b * t) * besselJ ν (c * t) *
      ∫ u in Ioi (0 : ℝ), gaussMixK a (1 / 2) t u =
      ((√π : ℝ) : ℂ) * (cexp (-(a * t)) * besselJ ν (b * t) * besselJ ν (c * t)) := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h1 := integral_subordination ha ht
    rw [show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num] at h1
    simp only [gaussMixK]
    rw [h1]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul] at h
  refine mul_left_cancel₀ hsπ (h.trans ?_)
  set P : ℝ := a ^ 2 + b ^ 2 + c ^ 2 with hP
  have hP0 : 0 < P := by positivity
  have h40 : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hsq : ((√(b * c) : ℝ) : ℂ) = ((b * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hbc.le]; push_cast; rfl
  have hbcn : ((b * c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hbc.ne'
  have hPn : ((P : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hP0.ne'
  have e3 : ((P / (2 * b * c) : ℝ) : ℂ) ^ (ν + 1 / 2) =
      (P : ℂ) ^ (1 / 2 + ν) * ((2 : ℂ) ^ (ν + 1 / 2) * (((b * c : ℝ) : ℂ) ^ ν *
        ((b * c : ℝ) : ℂ) ^ (1 / 2 : ℂ)))⁻¹ := by
    rw [show P / (2 * b * c) = P * (2 * (b * c))⁻¹ by rw [div_eq_mul_inv]; ring, ofReal_mul,
      ofReal_pos_mul_cpow hP0, ofReal_inv, inv_cpow _ _ (arg_ofReal_pos_ne_pi (by positivity)),
      ofReal_mul 2, ofReal_pos_mul_cpow two_pos, ← cpow_add _ _ hbcn, add_comm (1 / 2 : ℂ) ν]
    push_cast; rfl
  have e4 : (((2 * b * c / P) ^ 2 : ℝ) : ℂ) = ((1 / (P / (2 * b * c)) ^ 2 : ℝ) : ℂ) := by
    congr 1; field_simp
  rw [h40, assocLegendreQ, e4, hypRegSeries_comm]
  rw [show ((1 / 2 : ℂ) + ν + 1) / 2 = (ν - 1 / 2) / 2 + 0 / 2 + 1 by ring,
    show ((1 / 2 : ℂ) + ν) / 2 = (ν - 1 / 2) / 2 + 0 / 2 + 1 / 2 by ring,
    show ν - 1 / 2 + 3 / 2 = ν + 1 by ring, show ν - 1 / 2 + 0 + 1 = ν + 1 / 2 by ring,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, e3, hsq, zero_div, cpow_zero, zero_mul, zero_mul,
    Complex.exp_zero, ← hsπ2, add_comm (1 / 2 : ℂ) ν]
  have n1 : ((b * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hb.ne', hc.ne']
  have n2 : ((b * c : ℝ) : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hbcn
  have n3 : (P : ℂ) ^ (ν + 1 / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hPn
  have n4 : (2 : ℂ) ^ (ν + 1 / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 two_ne_zero
  generalize hypRegSeries _ _ _ _ = W
  generalize ((b * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) = X1 at *
  generalize ((b * c : ℝ) : ℂ) ^ ν = X2 at *
  field_simp

end Azurite.DLMF
