/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12Int
public import Azurite.Texts.DLMF.Chapter9.Section11Muldoon

@[expose] public section

/-!
# DLMF §9.12(vi): Maclaurin series of the Scorer functions

`∫_0^∞ t^m e^{−t³/3 + zt} dt = ∑_k (z^k/k!) 3^{(k+m+1)/3 − 1} Γ((k+m+1)/3)` (`hasSum_scorerMoment`) by
termwise integration of `e^{zt}` (dominated by `t^m e^{|z|t − t³/3}`) and `∫_0^∞ t^n e^{−t³/3} dt`
(`integral_rpow_mul_exp_neg_mul_rpow`). With 9.12.20 and `Hi′ = π⁻¹∫ t e^{…}` this gives 9.12.17,
9.12.18; 9.12.15, 9.12.16 follow from 9.12.12 (`e^{πi/3}e^{−2πik/3} + e^{−πi/3}e^{2πik/3} =
2cos((2k−1)π/3)`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `3^{(n+1)/3 − 1} Γ((n+1)/3) = ∫_0^∞ tⁿ e^{−t³/3} dt`. -/
noncomputable def scorerCoeff (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (((n : ℝ) + 1) / 3 - 1) * Real.Gamma (((n : ℝ) + 1) / 3)

theorem integral_pow_mul_exp_cube (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 3 / 3) = scorerCoeff n := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := (n : ℝ)) (b := 1 / 3)
    (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith) (by norm_num)
  have e : ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 3 / 3) =
      ∫ t in Ioi (0 : ℝ), t ^ (n : ℝ) * Real.exp (-(1 / 3) * t ^ (3 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  rw [e, h, scorerCoeff, show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one,
    show -(-((n : ℝ) + 1) / 3) = ((n : ℝ) + 1) / 3 by ring]
  ring

theorem integrableOn_pow_exp_cube (n : ℕ) (B : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (B * t - t ^ 3 / 3)) (Ioi 0) := by
  refine (integrableOn_muldoon (a := (n : ℝ)) (by have := n.cast_nonneg (α := ℝ); linarith)
    B).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [pow_pos ht 3]

/-- **The moments**: `∫_0^∞ t^m e^{−t³/3 + zt} dt = ∑_k (z^k/k!) ∫_0^∞ t^{k+m} e^{−t³/3} dt`. -/
theorem hasSum_scorerMoment (m : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / (k ! : ℂ) * (scorerCoeff (k + m) : ℂ))
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) := by
  set F : ℕ → ℝ → ℂ := fun k t =>
    z ^ k / (k ! : ℂ) * (((t ^ (k + m) * Real.exp (-t ^ 3 / 3) : ℝ)) : ℂ)
  have hF : ∀ k, ∫ t in Ioi (0 : ℝ), F k t = z ^ k / (k ! : ℂ) * (scorerCoeff (k + m) : ℂ) := by
    intro k
    rw [integral_const_mul, integral_complex_ofReal, integral_pow_mul_exp_cube]
  simp_rw [← hF]
  refine hasSum_integral_of_dominated_convergence
    (fun k t => ‖z‖ ^ k / k ! * (t ^ (k + m) * Real.exp (-t ^ 3 / 3)))
    (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (fun k => ?_) ?_ ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    simp only [F, norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos ht]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    have h := (Real.summable_pow_div_factorial (‖z‖ * t)).mul_right
      (t ^ m * Real.exp (-t ^ 3 / 3))
    refine h.congr fun k => ?_
    ring
  · have hsum : ∀ t : ℝ, 0 ≤ t → ∑' k : ℕ, ‖z‖ ^ k / k ! * (t ^ (k + m) * Real.exp (-t ^ 3 / 3)) =
        t ^ m * Real.exp (‖z‖ * t - t ^ 3 / 3) := by
      intro t ht
      have h := (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * t)).mul_right
        (t ^ m * Real.exp (-t ^ 3 / 3))
      rw [← Real.exp_eq_exp_ℝ] at h
      rw [show t ^ m * Real.exp (‖z‖ * t - t ^ 3 / 3) =
        Real.exp (‖z‖ * t) * (t ^ m * Real.exp (-t ^ 3 / 3)) by
          rw [show ‖z‖ * t - t ^ 3 / 3 = ‖z‖ * t + -t ^ 3 / 3 by ring, Real.exp_add]; ring,
        ← h.tsum_eq]
      congr 1; funext k; rw [mul_pow]; ring
    refine (integrableOn_pow_exp_cube m ‖z‖).congr_fun (fun t ht => (hsum t (le_of_lt ht)).symm)
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
    have h := (NormedSpace.expSeries_div_hasSum_exp (z * t)).mul_right
      ((t : ℂ) ^ m * cexp (-(t : ℂ) ^ 3 / 3))
    rw [← Complex.exp_eq_exp_ℂ] at h
    convert h using 1
    · funext k; simp only [F]; push_cast; ring
    · rw [show -(t : ℂ) ^ 3 / 3 + z * t = z * t + -(t : ℂ) ^ 3 / 3 by ring, Complex.exp_add]; ring

theorem scorerHi_hasSum (z : ℂ) :
    HasSum (fun k : ℕ => 1 / π * (z ^ k / (k ! : ℂ) * (scorerCoeff k : ℂ))) (scorerHi z) := by
  have h := (hasSum_scorerMoment 0 z).mul_left (1 / (π : ℂ))
  simp only [add_zero, pow_zero, one_mul] at h
  rw [dlmf_9_12_20]; exact h

theorem scorerHiD_hasSum (z : ℂ) :
    HasSum (fun k : ℕ => 1 / π * (z ^ k / (k ! : ℂ) * (scorerCoeff (k + 1) : ℂ))) (scorerHiD z) := by
  have h := (hasSum_scorerMoment 1 z).mul_left (1 / (π : ℂ))
  simp only [pow_one] at h
  rw [scorerHiD_eq_integral]; exact h

/-- `3^{−2/3 + j/3} 3^{k/3} = 3^{(k+j+1)/3 − 1}`, in the form used by 9.12.15–9.12.18. -/
theorem scorer_term_eq (j : ℝ) (k : ℕ) (z : ℂ) :
    (((3 : ℝ) ^ (j / 3 - 2 / 3) : ℝ) : ℂ) * ((((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * z) ^ k =
      (((3 : ℝ) ^ (((k : ℝ) + j + 1) / 3 - 1) : ℝ) : ℂ) * z ^ k := by
  rw [mul_pow, ← mul_assoc, ← ofReal_pow, ← ofReal_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 3; ring

/-- **DLMF 9.12.17**: `Hi(z) = (3^{−2/3}/π) ∑ Γ((k+1)/3) (3^{1/3}z)^k/k!`. -/
theorem dlmf_9_12_17 (z : ℂ) :
    HasSum (fun k : ℕ => (((3 : ℝ) ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) / π *
      ((Real.Gamma (((k : ℝ) + 1) / 3) : ℝ) : ℂ) *
        ((((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * z) ^ k / (k ! : ℂ)) (scorerHi z) := by
  refine (scorerHi_hasSum z).congr_fun fun k => ?_
  have e := scorer_term_eq 0 k z
  rw [show (0 : ℝ) / 3 - 2 / 3 = -(2 / 3) by norm_num, add_zero] at e
  rw [scorerCoeff, ofReal_mul]
  linear_combination ((Real.Gamma (((k : ℝ) + 1) / 3) : ℂ) / (π * (k ! : ℂ))) * e

/-- **DLMF 9.12.18**: `Hi′(z) = (3^{−1/3}/π) ∑ Γ((k+2)/3) (3^{1/3}z)^k/k!`. -/
theorem dlmf_9_12_18 (z : ℂ) :
    HasSum (fun k : ℕ => (((3 : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) / π *
      ((Real.Gamma (((k : ℝ) + 2) / 3) : ℝ) : ℂ) *
        ((((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * z) ^ k / (k ! : ℂ)) (scorerHiD z) := by
  refine (scorerHiD_hasSum z).congr_fun fun k => ?_
  have e := scorer_term_eq 1 k z
  rw [show (1 : ℝ) / 3 - 2 / 3 = -(1 / 3) by norm_num] at e
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at e
  rw [scorerCoeff, show (((k + 1 : ℕ) : ℝ) + 1) / 3 = ((k : ℝ) + 2) / 3 by push_cast; ring,
    ofReal_mul]
  linear_combination ((Real.Gamma (((k : ℝ) + 2) / 3) : ℂ) / (π * (k ! : ℂ))) * e

/-- `cos((2k − 1)π/3) = ½(ζ²(ζ⁸)^k + ζ¹⁰(ζ⁴)^k)`. -/
theorem cos_gi_coeff (k : ℕ) : ((Real.cos ((2 * k - 1) / 3 * π) : ℝ) : ℂ) =
    1 / 2 * (zeta12 ^ 2 * (zeta12 ^ 8) ^ k + zeta12 ^ 10 * (zeta12 ^ 4) ^ k) := by
  obtain ⟨-, e2, e4, e8, e10, -⟩ := cexp_eq_zeta12_pow
  have h1 : cexp ((2 * (k : ℂ) - 1) / 3 * π * I) = cexp (-(π * I / 3)) * cexp (2 * π * I / 3) ^ k := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
  have h2 : cexp (-((2 * (k : ℂ) - 1) / 3 * π) * I) =
      cexp (π * I / 3) * cexp (-(2 * π * I / 3)) ^ k := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
  rw [ofReal_cos]; push_cast
  rw [Complex.cos, h1, h2, e2, e4, e8, e10]; ring

/-- `cos((2k + 1)π/3) = ½(ζ¹⁰(ζ⁸)^k + ζ²(ζ⁴)^k)`. -/
theorem cos_gid_coeff (k : ℕ) : ((Real.cos ((2 * k + 1) / 3 * π) : ℝ) : ℂ) =
    1 / 2 * (zeta12 ^ 10 * (zeta12 ^ 8) ^ k + zeta12 ^ 2 * (zeta12 ^ 4) ^ k) := by
  obtain ⟨-, e2, e4, e8, e10, -⟩ := cexp_eq_zeta12_pow
  have h1 : cexp ((2 * (k : ℂ) + 1) / 3 * π * I) = cexp (π * I / 3) * cexp (2 * π * I / 3) ^ k := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
  have h2 : cexp (-((2 * (k : ℂ) + 1) / 3 * π) * I) =
      cexp (-(π * I / 3)) * cexp (-(2 * π * I / 3)) ^ k := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; ring
  rw [ofReal_cos]; push_cast
  rw [Complex.cos, h1, h2, e2, e4, e8, e10]; ring

/-- 9.12.12 with the exponentials as powers of `ζ = e^{πi/6}`. -/
theorem scorerGi_eq_zeta (z : ℂ) : scorerGi z =
    1 / 2 * zeta12 ^ 2 * scorerHi (zeta12 ^ 8 * z) + 1 / 2 * zeta12 ^ 10 * scorerHi (zeta12 ^ 4 * z) := by
  obtain ⟨-, e2, e4, e8, e10, -⟩ := cexp_eq_zeta12_pow
  rw [dlmf_9_12_12, e2, e4, e8, e10, mul_comm z, mul_comm z]

theorem scorerGiD_eq_zeta (z : ℂ) : scorerGiD z =
    1 / 2 * zeta12 ^ 10 * scorerHiD (zeta12 ^ 8 * z) +
      1 / 2 * zeta12 ^ 2 * scorerHiD (zeta12 ^ 4 * z) := by
  have hf : scorerGi = fun z => 1 / 2 * zeta12 ^ 2 * scorerHi (zeta12 ^ 8 * z) +
      1 / 2 * zeta12 ^ 10 * scorerHi (zeta12 ^ 4 * z) := funext scorerGi_eq_zeta
  have h := hasDerivAt_scorerGi z
  rw [hf] at h
  have hd := h.unique (hasDerivAt_HiHi_combo zeta12_eight_cube zeta12_four_cube z).1
  have e14 : zeta12 ^ 14 = zeta12 ^ 2 := by
    rw [show 14 = 12 + 2 from rfl, pow_add, zeta12_pow_twelve, one_mul]
  rw [hd]
  linear_combination (1 / 2 * scorerHiD (zeta12 ^ 4 * z)) * e14

/-- **DLMF 9.12.15**: `Gi(z) = (3^{−2/3}/π) ∑ cos((2k−1)π/3) Γ((k+1)/3) (3^{1/3}z)^k/k!`. -/
theorem dlmf_9_12_15 (z : ℂ) :
    HasSum (fun k : ℕ => (((3 : ℝ) ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) / π *
      ((Real.cos ((2 * k - 1) / 3 * π) : ℝ) : ℂ) * ((Real.Gamma (((k : ℝ) + 1) / 3) : ℝ) : ℂ) *
        ((((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * z) ^ k / (k ! : ℂ)) (scorerGi z) := by
  have hA := (dlmf_9_12_17 (zeta12 ^ 8 * z)).mul_left (1 / 2 * zeta12 ^ 2)
  have hB := (dlmf_9_12_17 (zeta12 ^ 4 * z)).mul_left (1 / 2 * zeta12 ^ 10)
  rw [scorerGi_eq_zeta]
  refine (hA.add hB).congr_fun fun k => ?_
  rw [cos_gi_coeff]
  simp only [mul_pow]
  ring

/-- **DLMF 9.12.16**: `Gi′(z) = (3^{−1/3}/π) ∑ cos((2k+1)π/3) Γ((k+2)/3) (3^{1/3}z)^k/k!`. -/
theorem dlmf_9_12_16 (z : ℂ) :
    HasSum (fun k : ℕ => (((3 : ℝ) ^ (-(1 / 3) : ℝ) : ℝ) : ℂ) / π *
      ((Real.cos ((2 * k + 1) / 3 * π) : ℝ) : ℂ) * ((Real.Gamma (((k : ℝ) + 2) / 3) : ℝ) : ℂ) *
        ((((3 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * z) ^ k / (k ! : ℂ)) (scorerGiD z) := by
  have hA := (dlmf_9_12_18 (zeta12 ^ 8 * z)).mul_left (1 / 2 * zeta12 ^ 10)
  have hB := (dlmf_9_12_18 (zeta12 ^ 4 * z)).mul_left (1 / 2 * zeta12 ^ 2)
  rw [scorerGiD_eq_zeta]
  refine (hA.add hB).congr_fun fun k => ?_
  rw [cos_gid_coeff]
  simp only [mul_pow]
  ring

end Azurite.DLMF
