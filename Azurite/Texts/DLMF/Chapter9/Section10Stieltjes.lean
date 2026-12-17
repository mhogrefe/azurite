/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes

@[expose] public section

/-!
# DLMF §9.10(vii): Stieltjes transform representation of `Ai` (9.10.18)

The substitution `t = (3/2)^{2/3} y^{4/3}` (so `⅔t^{3/2} = y²`) turns the integral of 9.10.18 into
`(4√π/9) J₀(ζ)`, `J₀(ζ) = ∫₀^∞ g(y)/(ζ + y²) dy` with the density `g = ω/y²` of the Stieltjes
representation of §9.7 (`airySJ`), and `ζ J₀(ζ) = 2√π z^{1/4} e^{ζ} Ai(z)` (`airyAiRem_eq_airySJ`,
`n = 0`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem airySB_eq_airySA_pow : airySB = airySA ^ 4 := by
  rw [airySB, airySA, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem airySA_pow_six : airySA ^ 6 = 3 / 2 := by
  rw [airySA, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem third_pow {y : ℝ} (hy : 0 < y) (n : ℕ) : (y ^ (1 / 3 : ℝ)) ^ n = y ^ ((n : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; ring_nf

theorem pow_four_rpow {u : ℝ} (hu : 0 < u) {r : ℝ} (n : ℕ) (hr : 4 * r = n) :
    (u ^ 4) ^ r = u ^ n := by
  rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu.le, ← Real.rpow_natCast]; push_cast; rw [hr]

theorem pow_four_rpow_neg {u : ℝ} (hu : 0 < u) {r : ℝ} (n : ℕ) (hr : 4 * r = -n) :
    (u ^ 4) ^ r = (u ^ n)⁻¹ := by
  rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu.le, ← Real.rpow_natCast, ← Real.rpow_neg hu.le]
  push_cast; rw [hr]

/-- The integrand of 9.10.18, with `z^{3/2} = (3/2)ζ`. -/
noncomputable def airyStF (ζ : ℂ) (t : ℝ) : ℂ :=
  ((t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) * Airy.Ai t : ℝ) : ℂ) /
    (3 / 2 * ζ + ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ))

theorem airyStF_subst {ζ : ℂ} (hζ : ζ ∈ slitPlane) {y : ℝ} (hy : 0 < y) :
    airySB • ((|(4 / 3 : ℝ)| * y ^ ((4 / 3 : ℝ) - 1)) • airyStF ζ (airySB * y ^ (4 / 3 : ℝ))) =
      4 * Real.sqrt π / 9 * ((y : ℂ) ^ (2 * 0) * (airySG y : ℂ) / (ζ + (y : ℂ) ^ 2)) := by
  have ha := airySA_pos
  have ha6 := airySA_pow_six
  have hs0 : 0 < y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hy _
  set s := y ^ (1 / 3 : ℝ) with hs
  have e3 : y = s ^ 3 := by rw [hs, third_pow hy]; norm_num
  have e4 : y ^ (4 / 3 : ℝ) = s ^ 4 := by rw [hs, third_pow hy]; norm_num
  have e1 : y ^ ((4 / 3 : ℝ) - 1) = s := by rw [hs]; norm_num
  have ht : airySB * y ^ (4 / 3 : ℝ) = (airySA * s) ^ 4 := by
    rw [e4, airySB_eq_airySA_pow]; ring
  rw [airyStF, airySG, airySOmega, airySR]
  generalize Airy.Ai (airySB * y ^ (4 / 3 : ℝ)) = A
  have has : 0 < airySA * s := by positivity
  rw [ht, pow_four_rpow_neg has 3 (by norm_num), pow_four_rpow has 6 (by norm_num), e1, e4,
    abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hexp : Real.exp (-(2 / 3 * (airySA * s) ^ 6)) = Real.exp (-y ^ 2) := by
    congr 1; rw [e3, mul_pow, ha6]; ring
  rw [hexp, airySB_eq_airySA_pow]
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hden : ζ + (y : ℂ) ^ 2 ≠ 0 := add_sq_ne_zero_of_slit hζ y
  have hden' : 3 / 2 * ζ + (((airySA * s) ^ 6 : ℝ) : ℂ) ≠ 0 := by
    have : (((airySA * s) ^ 6 : ℝ) : ℂ) = 3 / 2 * (y : ℂ) ^ 2 := by
      rw [mul_pow, ha6, e3]; push_cast; ring
    rw [this, ← mul_add]; exact mul_ne_zero (by norm_num) hden
  have hy2 : (((airySA * s) ^ 6 : ℝ) : ℂ) = 3 / 2 * (y : ℂ) ^ 2 := by
    rw [mul_pow, ha6, e3]; push_cast; ring
  rw [hy2] at hden' ⊢
  rw [e3] at hden ⊢
  simp only [real_smul]
  push_cast
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have haC : (airySA : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hspC : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 hsp.ne'
  have hspi : (Real.sqrt π : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have ha6C : (airySA : ℂ) ^ 6 = 3 / 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) ha6
    push_cast at this; exact this
  field_simp
  linear_combination (0 : ℂ) * ha6C

theorem integral_airyStF {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), airyStF ζ t = 4 * Real.sqrt π / 9 * airySJ 0 ζ := by
  have hb := airySB_pos
  have h1 := integral_comp_mul_left_Ioi (airyStF ζ) 0 hb
  have h2 := integral_comp_rpow_Ioi (fun y => airyStF ζ (airySB * y)) (p := 4 / 3) (by norm_num)
  rw [mul_zero] at h1
  have h3 : ∫ t in Ioi (0 : ℝ), airyStF ζ t = airySB • ∫ y in Ioi (0 : ℝ), airyStF ζ (airySB * y) := by
    rw [h1, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [h3, ← h2, ← integral_smul, airySJ, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => airyStF_subst hζ hy

/-- **DLMF 9.10.18**: for `|ph z| < 2π/3`, `z ≠ 0`,
`Ai(z) = (3 z^{5/4} e^{−(2/3)z^{3/2}}/(4π)) ∫₀^∞ t^{−3/4} e^{−(2/3)t^{3/2}} Ai(t)/(z^{3/2} + t^{3/2}) dt`. -/
theorem dlmf_9_10_18 {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) :
    airyAi z = 3 * z ^ (5 / 4 : ℂ) * cexp (-(2 / 3 * z ^ (3 / 2 : ℂ))) / (4 * π) *
      ∫ t in Ioi (0 : ℝ), ((t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) *
        Airy.Ai t : ℝ) : ℂ) / (z ^ (3 / 2 : ℂ) + ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
  set ζ := airyZeta z with hζ
  have hs := airyZeta_mem_slitPlane hz h
  rw [← hζ] at hs
  have hz32 : z ^ (3 / 2 : ℂ) = 3 / 2 * ζ := by rw [hζ, airyZeta]; ring
  have hI : ∫ t in Ioi (0 : ℝ), ((t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) *
      Airy.Ai t : ℝ) : ℂ) / (z ^ (3 / 2 : ℂ) + ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
      4 * Real.sqrt π / 9 * airySJ 0 ζ := by
    rw [← integral_airyStF hs]; simp only [airyStF, hz32]
  have hR := airyAiRem_eq_airySJ hz h 0
  simp only [airyAiRem, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one,
    one_mul] at hR
  rw [← hζ] at hR
  rw [hI, show -(2 / 3 * z ^ (3 / 2 : ℂ)) = -ζ by rw [hζ, airyZeta]]
  have hζ0 : ζ ≠ 0 := airyZeta_ne_zero hz
  have h54 : z ^ (5 / 4 : ℂ) * z ^ (1 / 4 : ℂ) = 3 / 2 * ζ := by
    rw [← cpow_add _ _ hz, ← hz32]; norm_num
  have hsp : (Real.sqrt π : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have he : cexp (-ζ) * cexp ζ = 1 := by rw [← Complex.exp_add]; simp
  -- `airySJ 0 ζ = 2√π z^{1/4} e^ζ Ai(z)/ζ`
  have hJ : airySJ 0 ζ = 2 * Real.sqrt π * z ^ (1 / 4 : ℂ) * cexp ζ * airyAi z / ζ := by
    rw [hR]; field_simp
  rw [hJ]
  field_simp
  linear_combination (-(airyAi z * cexp (-ζ) * (Real.sqrt π : ℂ) ^ 2 * cexp ζ * 6)) * h54 +
    (-(9 * airyAi z * ζ * cexp (-ζ) * cexp ζ)) * hsp + (-(9 * airyAi z * ζ * π)) * he

end Azurite.DLMF
