/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Struve
public import Azurite.Texts.DLMF.Chapter10.Section29

@[expose] public section

/-!
# The modified Struve function and DLMF 10.43.2

The modified Struve function from its DLMF definition **11.2.2**,
`𝐋_ν(z) = (½z)^{ν+1} ∑ (¼z²)^k / (Γ(k + 3/2)Γ(k + ν + 3/2)) = (½z)^{ν+1}G_ν(−¼z²)` with `G_ν` of `Section22Struve`, whose
coefficient identities give `𝐋_ν′ = 𝐋_{ν−1} − (ν/z)𝐋_ν` and `𝐋_{ν−1}′ = ((ν−1)/z)𝐋_{ν−1} + (½z)^{ν−1}/(√πΓ(ν + ½)) + 𝐋_ν`
(the forms 11.4.29–30 take); with 10.29.2 these give **10.43.2**.
-/

open Complex Set Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 11.2.2**: the modified Struve function
`𝐋_ν(z) = (½z)^{ν+1} ∑ (¼z²)^k / (Γ(k + 3/2)Γ(k + ν + 3/2))`. -/
noncomputable def struveL (ν z : ℂ) : ℂ :=
  (1 / 2 * z) ^ (ν + 1) * ∑' k : ℕ, (1 / 4 * z ^ 2) ^ k / (Gamma ((k : ℂ) + 3 / 2) * Gamma (k + ν + 3 / 2))

theorem struveL_eq (ν z : ℂ) : struveL ν z = (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (-(1 / 4 * z ^ 2)) := by
  unfold struveL pseries struveC
  congr 1
  refine tsum_congr fun k => ?_
  have h : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [show (k : ℂ) + ν + 3 / 2 = ν + k + 3 / 2 by ring,
    show (-(1 / 4 * z ^ 2)) ^ k = (-1) ^ k * (1 / 4 * z ^ 2) ^ k from neg_pow _ _, div_eq_mul_inv, mul_inv]
  linear_combination (-((1 / 4 * z ^ 2) ^ k * ((Gamma ((k : ℂ) + 3 / 2))⁻¹ * (Gamma (ν + k + 3 / 2))⁻¹))) * h

theorem hasDerivAt_struveL (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (struveL ν)
      ((ν + 1) * (1 / 2 * w) ^ (ν + 1 - 1) * (1 / 2) * pseries (struveC ν) (-(1 / 4 * w ^ 2)) +
        (1 / 2 * w) ^ (ν + 1) * (pseries (pshift (struveC ν)) (-(1 / 4 * w ^ 2)) * -(1 / 2 * w))) w := by
  have hi : HasDerivAt (fun w : ℂ => -(1 / 4 * w ^ 2)) (-(1 / 2 * w)) w :=
    ((((hasDerivAt_id w).pow 2).const_mul (1 / 4 : ℂ)).neg).congr_deriv (by simp; ring)
  have h := (hasDerivAt_half_cpow (ν + 1) hw).mul (((struveC_entire ν).hasDerivAt _).comp w hi)
  rw [show struveL ν = fun w => (1 / 2 * w) ^ (ν + 1) * pseries (struveC ν) (-(1 / 4 * w ^ 2)) from
    funext (struveL_eq ν)]
  exact h

/-- `𝐋_ν′ = 𝐋_{ν−1} − (ν/z)𝐋_ν`. -/
theorem hasDerivAt_struveL_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveL ν) (struveL (ν - 1) z - ν / z * struveL ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_struveL ν hz).congr_deriv ?_
  rw [struveL_eq, struveL_eq, show ν - 1 + 1 = ν by ring, show ν + 1 - 1 = ν by ring, struveG_sub_one,
    half_cpow_add_one hz0]
  generalize (1 / 2 * z) ^ ν = p
  generalize pseries (struveC ν) (-(1 / 4 * z ^ 2)) = G0
  generalize pseries (pshift (struveC ν)) (-(1 / 4 * z ^ 2)) = G1
  field_simp
  ring

/-- `𝐋_{ν−1}′ = ((ν−1)/z)𝐋_{ν−1} + (½z)^{ν−1}/(√πΓ(ν + ½)) + 𝐋_ν`. -/
theorem hasDerivAt_struveL_pred (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveL (ν - 1))
      ((ν - 1) / z * struveL (ν - 1) z + (1 / 2 * z) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) + struveL ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_struveL (ν - 1) hz).congr_deriv ?_
  have hT := struveG_half (ν - 1) (-(1 / 4 * z ^ 2))
  rw [show ν - 1 + 3 / 2 = ν + 1 / 2 by ring, show ν - 1 + 1 = ν by ring] at hT
  rw [struveL_eq, struveL_eq, show ν - 1 + 1 = ν by ring,
    div_eq_mul_one_div ((1 / 2 * z) ^ (ν - 1)) (√π * Gamma (ν + 1 / 2))]
  have e1 : (1 / 2 * z) ^ ν = (1 / 2 * z) ^ (ν - 1) * (1 / 2 * z) := by
    rw [← half_cpow_add_one hz0, sub_add_cancel]
  have e2 : (1 / 2 * z) ^ (ν + 1) = (1 / 2 * z) ^ (ν - 1) * (1 / 2 * z) ^ 2 := by
    rw [sq, ← mul_assoc, ← e1, ← half_cpow_add_one hz0]
  rw [e1, e2]
  generalize (1 / 2 * z) ^ (ν - 1) = q at *
  generalize pseries (struveC (ν - 1)) (-(1 / 4 * z ^ 2)) = G0 at *
  generalize pseries (pshift (struveC (ν - 1))) (-(1 / 4 * z ^ 2)) = G1 at *
  generalize pseries (struveC ν) (-(1 / 4 * z ^ 2)) = H0 at *
  generalize (1 / (√π * Gamma (ν + 1 / 2))) = κ at *
  field_simp
  linear_combination (4 * q) * hT

/-- `𝒵_ν′ = 𝒵_{ν−1} − (ν/z)𝒵_ν`, as a derivative. -/
theorem hasDerivAt_modBesselZ_sub (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (modBesselZ A B ν) (modBesselZ A B (ν - 1) z - ν / z * modBesselZ A B ν z) z :=
  (hasDerivAt_modBesselZ A B ν hz).congr_deriv (by linear_combination -dlmf_10_29_1 A B ν (slitPlane_ne_zero hz))

/-- **DLMF 10.43.2**: `∫ z^ν𝒵_ν(z)dz = π^{1/2}2^{ν−1}Γ(ν + ½) z (𝒵_ν(z)𝐋_{ν−1}(z) − 𝒵_{ν−1}(z)𝐋_ν(z))`
(`ν + ½ ∉ {0, −1, −2, …}`; DLMF only excludes `ν = −½`). -/
theorem dlmf_10_43_2 (A B ν : ℂ) (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => √π * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * z *
        (modBesselZ A B ν z * struveL (ν - 1) z - modBesselZ A B (ν - 1) z * struveL ν z))
      (z ^ ν * modBesselZ A B ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero hν
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := ((hasDerivAt_id z).const_mul (√π * 2 ^ (ν - 1) * Gamma (ν + 1 / 2))).mul
    (((hasDerivAt_modBesselZ_sub A B ν hz).mul (hasDerivAt_struveL_pred ν hz)).sub
      ((hasDerivAt_modBesselZ A B (ν - 1) hz).mul (hasDerivAt_struveL_sub ν hz)))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, id, sub_add_cancel]
  have hc : (2 : ℂ) ^ (ν - 1) * (1 / 2 * z) ^ (ν - 1) = z ^ (ν - 1) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num),
      ← mul_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring,
      ← mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
    norm_num
  have hzν : z ^ ν = z ^ (ν - 1) * z := by rw [← cpow_add_one_eq hz0, sub_add_cancel]
  rw [hzν, ← hc]
  generalize Gamma (ν + 1 / 2) = G at hG ⊢
  generalize (1 / 2 * z) ^ (ν - 1) = w
  field_simp
  ring

end Azurite.DLMF
