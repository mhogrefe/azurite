/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section2Fresnel
public import Azurite.Texts.DLMF.Chapter8.Section7
public import Azurite.Texts.DLMF.Chapter11.Section10

@[expose] public section

/-!
# DLMF 11.10.19–11.10.21: `𝐉_{±½}`, `𝐄_{±½}` and Fresnel integrals

By 11.10.36, `P(w) = ½πw𝐉_{½}(½πw²)` and `Q(w) = ½πw𝐉_{−½}(½πw²)` satisfy `P′ = πwQ + 1`, `Q′ = −πwP + 1`; hence `P sin(½πw²) + Q cos(½πw²)` and
`P cos(½πw²) − Q sin(½πw²)` have the derivatives of `C(w) ± S(w)`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 11.10.21**: `A_+(χ) = C(χ) + S(χ)`. -/
noncomputable def angerFresnelP (χ : ℂ) : ℂ := fresnelC χ + fresnelS χ
/-- **DLMF 11.10.21**: `A_−(χ) = C(χ) − S(χ)`. -/
noncomputable def angerFresnelM (χ : ℂ) : ℂ := fresnelC χ - fresnelS χ

/-- `𝐄_{½} = 𝐉_{−½}` and `𝐄_{−½} = −𝐉_{½}`. -/
theorem weberEc_half (z : ℂ) : angerJ (-(1 / 2)) z = weberEc (1 / 2) z ∧ angerJ (1 / 2) z = -weberEc (-(1 / 2)) z := by
  have hs : sin ((π : ℂ) * (1 / 2)) = 1 := by rw [mul_one_div, Complex.sin_pi_div_two]
  have hc : cos ((π : ℂ) * (1 / 2)) = 0 := by rw [mul_one_div, Complex.cos_pi_div_two]
  have h1 := dlmf_11_10_14 (1 / 2) z
  have h2 := dlmf_11_10_13 (1 / 2) z
  rw [hs, hc] at h1 h2
  exact ⟨by linear_combination -h1, by linear_combination h2⟩

theorem anger_half_rotation (w : ℂ) :
    π / 2 * w * (angerJ (1 / 2) (π / 2 * w ^ 2) * sin (π / 2 * w ^ 2) + angerJ (-(1 / 2)) (π / 2 * w ^ 2) * cos (π / 2 * w ^ 2)) = angerFresnelP w ∧
    π / 2 * w * (angerJ (1 / 2) (π / 2 * w ^ 2) * cos (π / 2 * w ^ 2) - angerJ (-(1 / 2)) (π / 2 * w ^ 2) * sin (π / 2 * w ^ 2)) = angerFresnelM w := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : sin ((π : ℂ) * (1 / 2)) = 1 := by rw [mul_one_div, Complex.sin_pi_div_two]
  have hs' : sin ((π : ℂ) * -(1 / 2)) = -1 := by rw [mul_neg, Complex.sin_neg, hs]
  have hq : ∀ w : ℂ, HasDerivAt (fun w : ℂ => (π : ℂ) / 2 * w ^ 2) (π * w) w := fun w => by
    refine ((hasDerivAt_pow 2 w).const_mul (π / 2 : ℂ)).congr_deriv ?_
    push_cast; ring
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ => (π : ℂ) / 2 * w) (π / 2) w := fun w => by simpa using (hasDerivAt_id w).const_mul (π / 2 : ℂ)
  have hd : ∀ ν w : ℂ, HasDerivAt (fun w => angerJ ν (π / 2 * w ^ 2)) (deriv (angerJ ν) (π / 2 * w ^ 2) * (π * w)) w := fun ν w =>
    (differentiable_angerJ_z ν _).hasDerivAt.comp w (hq w)
  have hP : ∀ w : ℂ, HasDerivAt (fun w => π / 2 * w * angerJ (1 / 2) (π / 2 * w ^ 2)) (π * w * (π / 2 * w * angerJ (-(1 / 2)) (π / 2 * w ^ 2)) + 1) w := fun w => by
    have h := (dlmf_11_10_36 (1 / 2) (π / 2 * w ^ 2)).1
    rw [hs, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num] at h
    refine ((hl w).mul (hd (1 / 2) w)).congr_deriv ?_
    field_simp at h ⊢
    linear_combination h
  have hQ : ∀ w : ℂ, HasDerivAt (fun w => π / 2 * w * angerJ (-(1 / 2)) (π / 2 * w ^ 2)) (-(π * w * (π / 2 * w * angerJ (1 / 2) (π / 2 * w ^ 2))) + 1) w := fun w => by
    have h := (dlmf_11_10_36 (-(1 / 2)) (π / 2 * w ^ 2)).2
    rw [hs', show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at h
    refine ((hl w).mul (hd (-(1 / 2)) w)).congr_deriv ?_
    field_simp at h ⊢
    linear_combination h
  have hsin := fun w => (hq w).csin
  have hcos := fun w => (hq w).ccos
  have k1 : ∀ w, HasDerivAt (fun w => π / 2 * w * angerJ (1 / 2) (π / 2 * w ^ 2) * sin (π / 2 * w ^ 2) + π / 2 * w * angerJ (-(1 / 2)) (π / 2 * w ^ 2) * cos (π / 2 * w ^ 2) -
      angerFresnelP w) 0 w := fun w => by
    refine ((((hP w).mul (hsin w)).add ((hQ w).mul (hcos w))).sub ((hasDerivAt_fresnelC w).add (hasDerivAt_fresnelS w))).congr_deriv ?_
    ring
  have k2 : ∀ w, HasDerivAt (fun w => π / 2 * w * angerJ (1 / 2) (π / 2 * w ^ 2) * cos (π / 2 * w ^ 2) - π / 2 * w * angerJ (-(1 / 2)) (π / 2 * w ^ 2) * sin (π / 2 * w ^ 2) -
      angerFresnelM w) 0 w := fun w => by
    refine ((((hP w).mul (hcos w)).sub ((hQ w).mul (hsin w))).sub ((hasDerivAt_fresnelC w).sub (hasDerivAt_fresnelS w))).congr_deriv ?_
    ring
  have c1 := is_const_of_deriv_eq_zero (fun w => (k1 w).differentiableAt) (fun w => (k1 w).deriv) w 0
  have c2 := is_const_of_deriv_eq_zero (fun w => (k2 w).differentiableAt) (fun w => (k2 w).deriv) w 0
  have f1 : fresnelC 0 = 0 := by simp [fresnelC]
  have f2 : fresnelS 0 = 0 := by simp [fresnelS]
  have z1 : angerFresnelP 0 = 0 := by rw [angerFresnelP, f1, f2, add_zero]
  have z2 : angerFresnelM 0 = 0 := by rw [angerFresnelM, f1, f2, sub_zero]
  simp only [z1, z2, mul_zero, zero_mul, sub_zero, add_zero] at c1 c2
  exact ⟨by linear_combination c1, by linear_combination c2⟩

/-- `χ = (2z/π)^{1/2}`: `½πχ² = z` and `(½πz)^{−1/2} = (½πχ)^{−1}`. -/
theorem anger_chi {z : ℂ} (hz : z ≠ 0) : π / 2 * ((2 * z / π) ^ (1 / 2 : ℂ)) ^ 2 = z ∧ (2 * z / π) ^ (1 / 2 : ℂ) ≠ 0 ∧
    (1 / 2 * π * z) ^ (-(1 / 2) : ℂ) = (π / 2 * (2 * z / π) ^ (1 / 2 : ℂ))⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h0 : 2 * z / (π : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hz) hπ
  have h1 : ((2 * z / π) ^ (1 / 2 : ℂ)) ^ 2 = 2 * z / π := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]; exact Complex.cpow_nat_inv_pow _ two_ne_zero
  refine ⟨by rw [h1]; field_simp, fun h => h0 (by rw [← h1, h]; ring), ?_⟩
  have hp : (0 : ℝ) < (π / 2) ^ 2 := by positivity
  have e : (1 / 2 * π * z : ℂ) = (((π / 2) ^ 2 : ℝ) : ℂ) * (2 * z / π) := by push_cast; field_simp
  have e2 : (((π / 2) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = π / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hp.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]; push_cast; ring
  rw [cpow_neg, e, ofReal_pos_mul_cpow hp, e2]

/-- **DLMF 11.10.19**, `z ≠ 0`, `χ = (2z/π)^{1/2}` (11.10.21), principal values. -/
theorem dlmf_11_10_19 {z : ℂ} (hz : z ≠ 0) : angerJ (-(1 / 2)) z = weberEc (1 / 2) z ∧ weberEc (1 / 2) z =
    (1 / 2 * π * z) ^ (-(1 / 2) : ℂ) * (angerFresnelP ((2 * z / π) ^ (1 / 2 : ℂ)) * cos z - angerFresnelM ((2 * z / π) ^ (1 / 2 : ℂ)) * sin z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨h1, h2, h3⟩ := anger_chi hz
  obtain ⟨h4, h5⟩ := anger_half_rotation ((2 * z / π) ^ (1 / 2 : ℂ))
  have h6 := Complex.sin_sq_add_cos_sq z
  refine ⟨(weberEc_half z).1, ?_⟩
  rw [h1] at h4 h5
  rw [h3, ← h4, ← h5, ← (weberEc_half z).1]
  generalize (2 * z / (π : ℂ)) ^ (1 / 2 : ℂ) = χ at *
  field_simp
  linear_combination (-(angerJ (-(1 / 2)) z)) * h6

/-- **DLMF 11.10.20**, `z ≠ 0`. -/
theorem dlmf_11_10_20 {z : ℂ} (hz : z ≠ 0) : angerJ (1 / 2) z = -weberEc (-(1 / 2)) z ∧ -weberEc (-(1 / 2)) z =
    (1 / 2 * π * z) ^ (-(1 / 2) : ℂ) * (angerFresnelP ((2 * z / π) ^ (1 / 2 : ℂ)) * sin z + angerFresnelM ((2 * z / π) ^ (1 / 2 : ℂ)) * cos z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨h1, h2, h3⟩ := anger_chi hz
  obtain ⟨h4, h5⟩ := anger_half_rotation ((2 * z / π) ^ (1 / 2 : ℂ))
  have h6 := Complex.sin_sq_add_cos_sq z
  refine ⟨(weberEc_half z).2, ?_⟩
  rw [h1] at h4 h5
  rw [h3, ← h4, ← h5, ← (weberEc_half z).2]
  generalize (2 * z / (π : ℂ)) ^ (1 / 2 : ℂ) = χ at *
  field_simp
  linear_combination (-(angerJ (1 / 2) z)) * h6

end Azurite.DLMF
