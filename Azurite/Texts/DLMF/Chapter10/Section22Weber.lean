/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WS

@[expose] public section

/-!
# DLMF §10.22(iv): 10.22.66–10.22.68

**10.22.67** (Weber's second exponential integral): expand `J_ν(bt)`, integrate termwise, apply
Kummer's transformation, and resum a Cauchy product. **10.22.68** is its derivative in the order at
`ν = 0`. `integral_mix_JJ` integrates 10.22.67 against `u^{−m}e^{−x²/(4u)}` (`p² = u`);
`m = ½` gives **10.22.66**, with `Q_{ν}` from DLMF 14.3.7.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### Bounds for `J_ν(at)` on `(0, ∞)` -/

theorem exists_norm_besselJ_scaled_le {a : ℝ} (ha : 0 < a) (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 < t → ‖besselJ ν (a * t)‖ ≤ C * (t ^ ν.re + 1) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform ha ‖ν‖
  refine ⟨A + B, by positivity, fun t ht => ?_⟩
  have hp : 0 < t ^ ν.re := Real.rpow_pos_of_pos ht _
  rcases le_total t 1 with h | h
  · have := hA ν le_rfl t ht h
    nlinarith
  · have h2 := hB ν le_rfl t h
    have h3 : t ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 hB0
    nlinarith

theorem exists_norm_besselJ_scaled_le_rpow {a : ℝ} (ha : 0 < a) {ν : ℂ} (hν : -(1 / 2) ≤ ν.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ‖besselJ ν (a * t)‖ ≤ C * t ^ ν.re := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform ha ‖ν‖
  refine ⟨A + B, by positivity, fun t ht => ?_⟩
  have hp : 0 < t ^ ν.re := Real.rpow_pos_of_pos ht _
  rcases le_total t 1 with h | h
  · have := hA ν le_rfl t ht h
    nlinarith
  · have h2 := hB ν le_rfl t h
    have h3 : t ^ (-(1 / 2) : ℝ) ≤ t ^ ν.re := Real.rpow_le_rpow_of_exponent_le h hν
    have h4 := mul_le_mul_of_nonneg_left h3 hB0
    nlinarith

/-! ### The termwise integral of 10.22.67 -/

/-- `(−x)^k/k!·𝐌(−k, c, y) = ∑_{s ≤ k} (−x)^{k−s}/(k−s)!·(xy)^s/(s! Γ(c + s))`. -/
theorem weber_cauchy_term (c x y : ℂ) (k : ℕ) :
    (-x) ^ k / k ! * kummerMReg (-(k : ℂ)) c y =
      ∑ s ∈ Finset.range (k + 1), (x * y) ^ s / (s ! * Gamma (c + s)) *
        ((-x) ^ (k - s) / ((k - s)! : ℂ)) := by
  rw [kummerMReg, tsum_eq_sum (s := Finset.range (k + 1)) fun s hs => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    have h1 : riseProd (-(k : ℂ)) s = (-1) ^ s * (k ! / (k - s)!) := by
      have h := fallProdC_neg (-(k : ℂ)) s
      rw [neg_neg] at h
      have h2 : fallProdC (k : ℂ) s = k ! / (k - s)! := by
        have h3 : fallProdC (k : ℂ) s = (k.descFactorial s : ℂ) := by
          clear h hs
          induction s with
          | zero => simp [fallProdC]
          | succ s ih =>
            rw [fallProdC_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
              Nat.cast_sub (by omega)]; ring
        rw [h3, Nat.descFactorial_eq_div hsk, Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le _ _))
          (by exact_mod_cast Nat.factorial_ne_zero _)]
      rw [← h2, h, ← mul_assoc, ← mul_pow]; norm_num
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have e : (-x) ^ k = (-1) ^ s * x ^ s * (-x) ^ (k - s) := by
      rw [← mul_pow, neg_one_mul, ← pow_add, Nat.add_sub_cancel' hsk]
    have h11 : (-1 : ℂ) ^ s * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
    rw [h1, e, mul_pow]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (x ^ s * (-x) ^ (k - s) * y ^ s * ((k - s)! : ℂ)⁻¹ * (Gamma (c + s))⁻¹ *
      (s ! : ℂ)⁻¹ * ((k ! : ℂ) * (k ! : ℂ)⁻¹)) * h11 +
      (x ^ s * (-x) ^ (k - s) * y ^ s * ((k - s)! : ℂ)⁻¹ * (Gamma (c + s))⁻¹ *
      (s ! : ℂ)⁻¹) * mul_inv_cancel₀ hk
  · have hks : k < s := by simpa using hs
    have : riseProd (-(k : ℂ)) s = 0 := by
      unfold riseProd
      exact Finset.prod_eq_zero (Finset.mem_range.2 hks) (by ring)
    rw [this]; simp

theorem summable_norm_besselI_series (c w : ℂ) :
    Summable fun s : ℕ => ‖w ^ s / (s ! * Gamma (c + s))‖ := by
  have h := summable_norm_kummerMReg 1 c w
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [riseProd_one]
  have h1 : (1 : ℝ) ≤ ‖(s ! : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero s)
  simp only [norm_mul, div_eq_mul_inv, mul_inv, norm_inv]
  have h0 : 0 ≤ ‖w ^ s‖ * (‖(s ! : ℂ)‖⁻¹ * ‖Gamma (c + s)‖⁻¹) := by positivity
  calc _ ≤ ‖(s ! : ℂ)‖ * (‖w ^ s‖ * (‖(s ! : ℂ)‖⁻¹ * ‖Gamma (c + s)‖⁻¹)) :=
        le_mul_of_one_le_left h0 h1
    _ = _ := by ring

theorem hasSum_weber_cauchy (c x y : ℂ) :
    HasSum (fun k : ℕ => (-x) ^ k / k ! * kummerMReg (-(k : ℂ)) c y)
      ((∑' s : ℕ, (x * y) ^ s / (s ! * Gamma (c + s))) * cexp (-x)) := by
  simp only [weber_cauchy_term]
  have h1 := summable_norm_besselI_series c (x * y)
  have h2 := summable_norm_exp_series (-x)
  rw [exp_eq_tsum_div, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2]
  exact (summable_norm_sum_mul_range_of_summable_norm h1 h2).of_norm.hasSum

/-- `t J_ν(at) J_ν(bt) e^{−qt²}`. -/
noncomputable def gaussJJ (a b : ℝ) (ν q : ℂ) (t : ℝ) : ℂ :=
  t * cexp (-(q * (t : ℂ) ^ 2)) * besselJ ν (a * t) * besselJ ν (b * t)

theorem continuousOn_gaussJJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ν q : ℂ) :
    ContinuousOn (gaussJJ a b ν q) (Ioi 0) :=
  (((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * cexp (-(q * (t : ℂ) ^ 2))).continuousOn).mul
    (continuousOn_besselJ_scaled ν ha)).mul (continuousOn_besselJ_scaled ν hb)

theorem integrableOn_gaussJJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν q : ℂ} (hν : -1 < ν.re)
    (hq : 0 < q.re) : IntegrableOn (gaussJJ a b ν q) (Ioi 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_scaled_le ha ν
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_scaled_le hb ν
  have i1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * ν.re + 1) (by linarith)
    (by norm_num) hq
  have i2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 1) (by norm_num) (by norm_num) hq
  refine Integrable.mono' ((i1.add i2).const_mul (2 * (A * B)))
    ((continuousOn_gaussJJ ha hb ν q).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hE := Real.exp_pos (-q.re * t ^ 2)
  have hp : 0 < t ^ ν.re := Real.rpow_pos_of_pos ht0 _
  have e2 : t ^ (2 * ν.re + 1) = t * (t ^ ν.re * t ^ ν.re) := by
    rw [Real.rpow_add ht0, Real.rpow_one, two_mul, Real.rpow_add ht0]; ring
  simp only [Pi.add_apply, Real.rpow_two, Real.rpow_one, e2]
  rw [gaussJJ, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht0.le, norm_exp,
    ← ofReal_pow, neg_re, re_mul_ofReal, ← neg_mul]
  calc _ ≤ t * Real.exp (-q.re * t ^ 2) * (A * (t ^ ν.re + 1)) * (B * (t ^ ν.re + 1)) := by
        gcongr
        · exact hA t ht0
        · exact hB t ht0
    _ = t * Real.exp (-q.re * t ^ 2) * (A * B) * (t ^ ν.re + 1) ^ 2 := by ring
    _ ≤ t * Real.exp (-q.re * t ^ 2) * (A * B) * (2 * (t ^ ν.re * t ^ ν.re + 1)) := by
        gcongr; nlinarith [sq_nonneg (t ^ ν.re - 1)]
    _ = _ := by ring

theorem integral_gauss_term {a : ℝ} (_ha : 0 < a) {ν q : ℂ} (hν : -1 < ν.re) (hq : 0 < q.re)
    (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * cexp (-(q * (t : ℂ) ^ 2)) *
        (t : ℂ) ^ ((ν + 2 * k + 2) - 1) =
      (1 / 2 * a : ℂ) ^ ν * (1 / 2) * q ^ (-(ν + 1)) * (q ^ k)⁻¹ * Gamma (ν + 1 + k) *
        (cexp (-(a ^ 2 / (4 * q))) * kummerMReg (-(k : ℂ)) (ν + 1) (a ^ 2 / (4 * q))) := by
  have hq0 : q ≠ 0 := by intro e; rw [e, zero_re] at hq; exact lt_irrefl _ hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h := hasSum_integral_gauss (ν := ν) (s := ν + 2 * k + 2) (q := q)
    (by simp; linarith) hq (a : ℂ)
  rw [← h.tsum_eq, show -(k : ℂ) = (ν + 1) - (ν + 1 + k) by ring, exp_neg_mul_kummerMReg,
    kummerMReg, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hG : Gamma (ν + 1 + k + j) = Gamma (ν + 1 + k) * riseProd (ν + 1 + k) j :=
    Gamma_add_nat_eq_riseProd (by simp; linarith) j
  have e1 : (ν + 2 * k + 2 + ν) / 2 + (j : ℂ) = ν + 1 + k + j := by ring
  have e2 : q ^ (-(ν + 1 + k + j : ℂ)) = q ^ (-(ν + 1)) * (q ^ k)⁻¹ * (q ^ j)⁻¹ := by
    rw [show -(ν + 1 + k + j : ℂ) = -(ν + 1) - ((k + j : ℕ) : ℂ) by push_cast; ring,
      cpow_sub _ _ hq0, cpow_natCast, pow_add, div_eq_mul_inv, mul_inv]; ring
  have e3 : (-((a : ℂ) ^ 2 / (4 * q))) ^ j = (-1) ^ j * (1 / 4 * (a : ℂ) ^ 2) ^ j * (q ^ j)⁻¹ := by
    rw [← inv_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp
  rw [e1, hG, e2, e3, besselC, show ν + (j : ℂ) + 1 = ν + 1 + j by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### DLMF 10.22.67 -/

theorem besselI_scaled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ν : ℂ) {q : ℂ} (hq : 0 < q.re) :
    besselI ν (a * b / (2 * q)) = (1 / 2 * a : ℂ) ^ ν * (1 / 2 * b : ℂ) ^ ν * q ^ (-ν) *
      ∑' s : ℕ, (b ^ 2 / (4 * q) * (a ^ 2 / (4 * q))) ^ s / (s ! * Gamma (ν + 1 + s)) := by
  have hq0 : q ≠ 0 := by intro e; rw [e, zero_re] at hq; exact lt_irrefl _ hq
  have harg : q.arg ≠ π := by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl hq)
    rw [abs_lt] at this; intro e; rw [e] at this; linarith [Real.pi_pos, this.2]
  rw [besselI]
  congr 1
  · rw [show (1 / 2 : ℂ) * (a * b / (2 * q)) = ((1 / 2 * a * (1 / 2 * b) : ℝ) : ℂ) * q⁻¹ by
        push_cast; field_simp, ofReal_pos_mul_cpow (by positivity), inv_cpow _ _ harg,
      cpow_neg, ofReal_mul, ofReal_pos_mul_cpow (by positivity)]
    push_cast
    ring
  · refine tsum_congr fun s => ?_
    rw [show ν + (s : ℂ) + 1 = ν + 1 + s by ring]
    congr 2; field_simp; ring

theorem integral_gaussJJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν q : ℂ} (hν : -1 < ν.re)
    (hq : 0 < q.re) :
    ∫ t in Ioi (0 : ℝ), gaussJJ a b ν q t =
      1 / (2 * q) * cexp (-((a ^ 2 + b ^ 2) / (4 * q))) * besselI ν (a * b / (2 * q)) := by
  have hq0 : q ≠ 0 := by intro e; rw [e, zero_re] at hq; exact lt_irrefl _ hq
  set F : ℕ → ℝ → ℂ := fun k t => (1 / 2 * b : ℂ) ^ ν * (besselC ν k * (1 / 4 * (b : ℂ) ^ 2) ^ k) *
    (besselJ ν (a * t) * cexp (-(q * (t : ℂ) ^ 2)) * (t : ℂ) ^ ((ν + 2 * k + 2) - 1)) with hF
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_scaled_le ha ν
  set G : ℕ → ℝ → ℝ := fun k t => ‖(1 / 2 * b : ℂ) ^ ν‖ * (‖besselC ν k‖ * ‖(1 / 4 * (b : ℂ) ^ 2)‖ ^ k) *
    A * (t ^ (2 * ν.re + 2 * k + 1) * Real.exp (-q.re * t ^ (2 : ℝ)) +
      t ^ (ν.re + 2 * k + 1) * Real.exp (-q.re * t ^ (2 : ℝ))) with hG
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hFG : ∀ k, ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ ≤ G k t := fun k t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have h1 : t ^ (2 * ν.re + 2 * k + 1) = t ^ ν.re * t ^ (ν.re + 2 * k + 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    simp only [hF, hG]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_cpow_ofReal_pos ht0,
      norm_exp, ← ofReal_pow t, neg_re, re_mul_ofReal, ← neg_mul, Real.rpow_two, h1,
      show (ν + 2 * k + 2 - 1).re = ν.re + 2 * k + 1 by simp; ring]
    have := hA t ht0
    calc _ ≤ ‖(1 / 2 * b : ℂ) ^ ν‖ * (‖besselC ν k‖ * ‖(1 / 4 * (b : ℂ) ^ 2)‖ ^ k) *
          (A * (t ^ ν.re + 1) * Real.exp (-q.re * t ^ 2) * t ^ (ν.re + 2 * k + 1)) := by gcongr
      _ = _ := by ring
  have hGi1 : ∀ k : ℕ, IntegrableOn (fun t : ℝ => t ^ (2 * ν.re + 2 * k + 1) *
      Real.exp (-q.re * t ^ (2 : ℝ))) (Ioi 0) := fun k =>
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [hk0 k]) (by norm_num) hq
  have hGi2 : ∀ k : ℕ, IntegrableOn (fun t : ℝ => t ^ (ν.re + 2 * k + 1) *
      Real.exp (-q.re * t ^ (2 : ℝ))) (Ioi 0) := fun k =>
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [hk0 k]) (by norm_num) hq
  have hGi : ∀ k, IntegrableOn (G k) (Ioi 0) := fun k => ((hGi1 k).add (hGi2 k)).const_mul _
  have hFi : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (hGi k).mono' ((continuousOn_const.mul (((continuousOn_besselJ_scaled ν ha).mul
      (by fun_prop)).mul (ws_continuousOn_cpow _))).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (hFG k))
  have hGv : ∀ k, ∫ t in Ioi (0 : ℝ), G k t = ‖(1 / 2 * b : ℂ) ^ ν‖ * A * (1 / 2) *
      (q.re ^ (-(ν.re + 1)) * (‖besselC ν k‖ * Real.Gamma (ν.re + 1 + k) *
        (‖(1 / 4 * (b : ℂ) ^ 2)‖ / q.re) ^ k) +
      q.re ^ (-(ν.re / 2 + 1)) * (‖besselC ν k‖ * Real.Gamma (ν.re / 2 + 1 + k) *
        (‖(1 / 4 * (b : ℂ) ^ 2)‖ / q.re) ^ k)) := fun k => by
    simp only [hG]
    rw [integral_const_mul, integral_add (hGi1 k) (hGi2 k),
      _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith [hk0 k]) hq,
      _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith [hk0 k]) hq,
      show (2 * ν.re + 2 * k + 1 + 1) / 2 = ν.re + 1 + k by ring,
      show -(2 * ν.re + 2 * k + 1 + 1) / 2 = -(ν.re + 1) - k by ring,
      show (ν.re + 2 * k + 1 + 1) / 2 = ν.re / 2 + 1 + k by ring,
      show -(ν.re + 2 * k + 1 + 1) / 2 = -(ν.re / 2 + 1) - k by ring,
      Real.rpow_sub hq, Real.rpow_sub hq, Real.rpow_natCast, div_pow]
    simp only [div_eq_mul_inv]; ring
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => setIntegral_mono_on (hFi k).norm (hGi k) measurableSet_Ioi (hFG k)) ?_
    simp only [hGv]
    exact (((summable_norm_besselC_mul_Gamma ν (by linarith) (by positivity)).mul_left _).add
      ((summable_norm_besselC_mul_Gamma ν (by linarith) (by positivity)).mul_left _)).mul_left _
  have hH := hasSum_integral_of_summable_integral_norm hFi hsum
  have hL : ∫ t in Ioi (0 : ℝ), ∑' k, F k t = ∫ t in Ioi (0 : ℝ), gaussJJ a b ν q t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e : ∀ k : ℕ, F k t = (1 / 2 * b : ℂ) ^ ν * (t : ℂ) ^ (ν + 1) *
        (besselJ ν (a * t) * cexp (-(q * (t : ℂ) ^ 2))) *
          (besselC ν k * (1 / 4 * (b * t) ^ 2) ^ k) := fun k => by
      simp only [hF]
      rw [show ν + 2 * (k : ℂ) + 2 - 1 = (ν + 1) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ ht0, cpow_natCast, pow_mul, show 1 / 4 * ((b : ℂ) * (t : ℂ)) ^ 2 =
          1 / 4 * (b : ℂ) ^ 2 * (t : ℂ) ^ 2 by ring, mul_pow (1 / 4 * (b : ℂ) ^ 2)]
      ring
    simp only [e]
    rw [tsum_mul_left, gaussJJ, besselJ_eq_mul_besselE ν (b * t), besselE,
      show 1 / 2 * ((b : ℂ) * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring, ofReal_pos_mul_cpow ht,
      cpow_add _ _ ht0, cpow_one]
    ring
  rw [hL] at hH
  have hR := (hasSum_weber_cauchy (ν + 1) (b ^ 2 / (4 * q)) (a ^ 2 / (4 * q))).mul_left
    ((1 / 2 * a : ℂ) ^ ν * (1 / 2 * b : ℂ) ^ ν * (1 / 2) * q ^ (-(ν + 1)) *
      cexp (-(a ^ 2 / (4 * q))))
  have hEq := hH.unique (hR.congr_fun fun k => by
    simp only [hF]
    rw [integral_const_mul, integral_gauss_term ha hν hq, besselC,
      show ν + (k : ℂ) + 1 = ν + 1 + k by ring]
    have hG0 : Gamma (ν + 1 + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith [hk0 k])
    have e3 : (-((b : ℂ) ^ 2 / (4 * q))) ^ k = (-1) ^ k * (1 / 4 * (b : ℂ) ^ 2) ^ k * (q ^ k)⁻¹ := by
      rw [← inv_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp
    rw [e3]
    generalize kummerMReg _ _ _ = M
    field_simp)
  rw [hEq, besselI_scaled ha hb ν hq, show -(ν + 1) = -ν - 1 by ring, cpow_sub _ _ hq0, cpow_one,
    add_div, neg_add, Complex.exp_add]
  field_simp

/-- **DLMF 10.22.67** (`ℜν > −1`, `ℜp² > 0`):
`∫₀^∞ te^{−p²t²}J_ν(at)J_ν(bt)dt = (2p²)^{−1}e^{−(a²+b²)/(4p²)}I_ν(ab/(2p²))`. -/
theorem dlmf_10_22_67 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ν p : ℂ} (hν : -1 < ν.re)
    (hp : 0 < (p ^ 2).re) :
    ∫ t in Ioi (0 : ℝ), t * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * besselJ ν (a * t) * besselJ ν (b * t) =
      1 / (2 * p ^ 2) * cexp (-((a ^ 2 + b ^ 2) / (4 * p ^ 2))) *
        besselI ν (a * b / (2 * p ^ 2)) :=
  integral_gaussJJ ha hb hν hp

end Azurite.DLMF
