/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Indef
public import Azurite.Texts.DLMF.Chapter8.Section7

@[expose] public section

/-!
# The Struve function and DLMF 10.22.2

The Struve function from its DLMF definition **11.2.1**,
`𝐇_ν(z) = (½z)^{ν+1} ∑ (−1)^k (¼z²)^k / (Γ(k + 3/2) Γ(k + ν + 3/2))`, written as
`(½z)^{ν+1} G_ν(¼z²)` with `G_ν` entire (`struveC_entire`). The coefficient identities
`c_k(ν − 1) = (ν + k + ½)c_k(ν)` and `(k + 3/2)c_{k+1}(ν) = −c_k(ν + 1)`, `½c₀(ν) = 1/(√πΓ(ν + 3/2))`
give `𝐇_ν′ = 𝐇_{ν−1} − (ν/z)𝐇_ν` and `𝐇_{ν−1}′ = ((ν−1)/z)𝐇_{ν−1} + (½z)^{ν−1}/(√πΓ(ν + ½)) − 𝐇_ν`
(the forms 11.4.23–24 take); with 10.6.2 these give **10.22.2**.
-/

open Complex Set Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-- `c_k(ν) = (−1)^k/(Γ(k + 3/2)Γ(ν + k + 3/2))`. -/
noncomputable def struveC (ν : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * ((Gamma ((k : ℂ) + 3 / 2))⁻¹ * (Gamma (ν + k + 3 / 2))⁻¹)

/-- **DLMF 11.2.1**: the Struve function
`𝐇_ν(z) = (½z)^{ν+1} ∑ (−1)^k (¼z²)^k / (Γ(k + 3/2)Γ(k + ν + 3/2))`. -/
noncomputable def struveH (ν z : ℂ) : ℂ :=
  (1 / 2 * z) ^ (ν + 1) *
    ∑' k : ℕ, (-1) ^ k * (1 / 4 * z ^ 2) ^ k / (Gamma ((k : ℂ) + 3 / 2) * Gamma (k + ν + 3 / 2))

theorem struveH_eq (ν z : ℂ) : struveH ν z = (1 / 2 * z) ^ (ν + 1) * qser (struveC ν) z := by
  unfold struveH qser pseries struveC
  congr 1
  exact tsum_congr fun k => by rw [show (k : ℂ) + ν + 3 / 2 = ν + k + 3 / 2 by ring]; field_simp

/-- `|1/Γ(k + 3/2)| ≤ 1/k!` for `k ≥ 1`. -/
theorem norm_inv_Gamma_three_halves_le {k : ℕ} (hk : 1 ≤ k) :
    ‖(Gamma ((k : ℂ) + 3 / 2))⁻¹‖ ≤ 1 / k ! := by
  have e : (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.Gamma_ofReal, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.Gamma (k + 1) < Real.Gamma (k + 3 / 2) :=
    Real.Gamma_strictMonoOn_Ici (show (2 : ℝ) ≤ k + 1 by linarith)
      (show (2 : ℝ) ≤ k + 3 / 2 by linarith) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at h1
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [abs_of_pos (hf.trans h1), one_div]
  exact inv_anti₀ hf h1.le

theorem struveC_entire (ν : ℂ) : IsEntireCoeff (struveC ν) := by
  intro R hR
  obtain ⟨B, hB⟩ := exists_norm_inv_Gamma_le ‖ν + 1 / 2‖
  refine Summable.of_norm_bounded_eventually_nat ((Real.summable_pow_div_factorial R).mul_left B) ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈‖ν + 1 / 2‖⌉₊)] with k hk
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk2 : ⌈‖ν + 1 / 2‖⌉₊ ≤ k := (le_max_right _ _).trans hk
  have h1 := norm_inv_Gamma_three_halves_le hk1
  have h2 := hB (ν + 1 / 2) le_rfl k hk2
  rw [show ν + 1 / 2 + k + 1 = ν + k + 3 / 2 by ring] at h2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold struveC
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖(Gamma ((k : ℂ) + 3 / 2))⁻¹‖ * ‖(Gamma (ν + k + 3 / 2))⁻¹‖ * R ^ k ≤
      (1 / k !) * B * R ^ k := by gcongr
    _ = B * (R ^ k / k !) := by ring

/-! ### Coefficient identities -/

theorem struveC_sub_one (ν : ℂ) (k : ℕ) :
    struveC (ν - 1) k = (ν + k + 1 / 2) * struveC ν k := by
  unfold struveC
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + k + 1 / 2)
  rw [show ν - 1 + k + 3 / 2 = ν + k + 1 / 2 by ring, h,
    show ν + k + 1 / 2 + 1 = ν + k + 3 / 2 by ring]
  ring

theorem struveC_succ (ν : ℂ) (k : ℕ) :
    ((k : ℂ) + 3 / 2) * struveC ν (k + 1) = -struveC (ν + 1) k := by
  unfold struveC
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one ((k : ℂ) + 3 / 2)
  push_cast
  rw [show (k : ℂ) + 1 + 3 / 2 = (k : ℂ) + 3 / 2 + 1 by ring, show ν + (k + 1) + 3 / 2 = ν + 1 + k + 3 / 2 by ring]
  have hk : (k : ℂ) + 3 / 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [h]
  field_simp
  ring

theorem Gamma_three_halves : Gamma (3 / 2 : ℂ) = √π / 2 := by
  rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
    Complex.Gamma_one_half_eq]
  have : (π : ℂ) ^ (1 / 2 : ℂ) = (√π : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
  rw [this]; ring

theorem struveC_zero (ν : ℂ) : 1 / 2 * struveC ν 0 = 1 / (√π * Gamma (ν + 3 / 2)) := by
  unfold struveC
  simp only [pow_zero, Nat.cast_zero, zero_add, one_mul, add_zero, Gamma_three_halves]
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  field_simp

/-- `G_{ν−1} = (ν + ½)G_ν + uG_ν′`. -/
theorem struveG_sub_one (ν u : ℂ) :
    pseries (struveC (ν - 1)) u =
      (ν + 1 / 2) * pseries (struveC ν) u + u * pseries (pshift (struveC ν)) u := by
  have h0 := (struveC_entire ν).summable u
  have hm := (struveC_entire (ν - 1)).summable u
  have hk : Summable fun k : ℕ => (k : ℂ) * struveC ν k * u ^ k := by
    have : (fun k : ℕ => (k : ℂ) * struveC ν k * u ^ k) =
        fun k => struveC (ν - 1) k * u ^ k - (ν + 1 / 2) * (struveC ν k * u ^ k) := by
      funext k; rw [struveC_sub_one]; ring
    rw [this]; exact hm.sub (h0.mul_left _)
  have hT : u * pseries (pshift (struveC ν)) u = ∑' k : ℕ, (k : ℂ) * struveC ν k * u ^ k := by
    rw [hk.tsum_eq_zero_add, pseries, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add, pshift, Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun k => by ring
  rw [hT, pseries, pseries, ← tsum_mul_left, ← (h0.mul_left _).tsum_add hk]
  exact tsum_congr fun k => by rw [struveC_sub_one]; ring

/-- `½G_ν + uG_ν′ = 1/(√πΓ(ν + 3/2)) − uG_{ν+1}`. -/
theorem struveG_half (ν u : ℂ) :
    1 / 2 * pseries (struveC ν) u + u * pseries (pshift (struveC ν)) u =
      1 / (√π * Gamma (ν + 3 / 2)) - u * pseries (struveC (ν + 1)) u := by
  have h0 := (struveC_entire ν).summable u
  have h1 := (struveC_entire (ν + 1)).summable u
  have hk : Summable fun k : ℕ => (k : ℂ) * struveC ν k * u ^ k := by
    have h2 := (struveC_entire ν).shift.summable u
    have : (fun k : ℕ => (k : ℂ) * struveC ν k * u ^ k) =
        fun k => if k = 0 then 0 else u * (pshift (struveC ν) (k - 1) * u ^ (k - 1)) := by
      funext k
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pshift, Nat.succ_ne_zero, ↓reduceIte]
        push_cast; ring
    rw [this]
    refine (summable_nat_add_iff 1).1 ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    exact h2.mul_left u
  have hT : u * pseries (pshift (struveC ν)) u = ∑' k : ℕ, (k : ℂ) * struveC ν k * u ^ k := by
    rw [hk.tsum_eq_zero_add, pseries, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add, pshift, Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun k => by ring
  -- `∑ (k + ½)c_k uᵏ = ½c₀ + ∑ (k + 3/2)c_{k+1}u^{k+1}`
  have hS : Summable fun k : ℕ => ((k : ℂ) + 1 / 2) * struveC ν k * u ^ k := by
    have : (fun k : ℕ => ((k : ℂ) + 1 / 2) * struveC ν k * u ^ k) =
        fun k : ℕ => (k : ℂ) * struveC ν k * u ^ k + 1 / 2 * (struveC ν k * u ^ k) := by
      funext k; ring
    rw [this]; exact hk.add (h0.mul_left _)
  have hL : 1 / 2 * pseries (struveC ν) u + u * pseries (pshift (struveC ν)) u =
      ∑' k : ℕ, ((k : ℂ) + 1 / 2) * struveC ν k * u ^ k := by
    rw [hT, pseries, ← tsum_mul_left, ← (h0.mul_left _).tsum_add hk]
    exact tsum_congr fun k => by ring
  rw [hL, hS.tsum_eq_zero_add, pseries, ← tsum_mul_left, ← struveC_zero]
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
  rw [sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun k => ?_
  have := struveC_succ ν k
  push_cast
  linear_combination u * u ^ k * this

/-! ### Derivatives -/

theorem hasDerivAt_struveH (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (struveH ν)
      ((ν + 1) * (1 / 2 * w) ^ (ν + 1 - 1) * (1 / 2) * qser (struveC ν) w +
        (1 / 2 * w) ^ (ν + 1) * qser1 (struveC ν) w) w := by
  have h := (hasDerivAt_half_cpow (ν + 1) hw).mul ((struveC_entire ν).hasDerivAt_qser w)
  rw [show struveH ν = fun w => (1 / 2 * w) ^ (ν + 1) * qser (struveC ν) w from
    funext (struveH_eq ν)]
  exact h

/-- `𝐇_ν′ = 𝐇_{ν−1} − (ν/z)𝐇_ν`. -/
theorem hasDerivAt_struveH_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveH ν) (struveH (ν - 1) z - ν / z * struveH ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_struveH ν hz).congr_deriv ?_
  rw [struveH_eq, struveH_eq, show ν - 1 + 1 = ν by ring, show ν + 1 - 1 = ν by ring, qser,
    qser, qser1, struveG_sub_one, half_cpow_add_one hz0]
  generalize (1 / 2 * z) ^ ν = p
  generalize pseries (struveC ν) (1 / 4 * z ^ 2) = G0
  generalize pseries (pshift (struveC ν)) (1 / 4 * z ^ 2) = G1
  field_simp
  ring

/-- `𝐇_{ν−1}′ = ((ν−1)/z)𝐇_{ν−1} + (½z)^{ν−1}/(√πΓ(ν + ½)) − 𝐇_ν`. -/
theorem hasDerivAt_struveH_pred (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveH (ν - 1))
      ((ν - 1) / z * struveH (ν - 1) z + (1 / 2 * z) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) -
        struveH ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_struveH (ν - 1) hz).congr_deriv ?_
  have hT := struveG_half (ν - 1) (1 / 4 * z ^ 2)
  rw [show ν - 1 + 3 / 2 = ν + 1 / 2 by ring, show ν - 1 + 1 = ν by ring] at hT
  rw [struveH_eq, struveH_eq, show ν - 1 + 1 = ν by ring, qser, qser, qser1,
    div_eq_mul_one_div ((1 / 2 * z) ^ (ν - 1)) (√π * Gamma (ν + 1 / 2))]
  have e1 : (1 / 2 * z) ^ ν = (1 / 2 * z) ^ (ν - 1) * (1 / 2 * z) := by
    rw [← half_cpow_add_one hz0, sub_add_cancel]
  have e2 : (1 / 2 * z) ^ (ν + 1) = (1 / 2 * z) ^ (ν - 1) * (1 / 2 * z) ^ 2 := by
    rw [sq, ← mul_assoc, ← e1, ← half_cpow_add_one hz0]
  rw [e1, e2]
  generalize (1 / 2 * z) ^ (ν - 1) = q at *
  generalize pseries (struveC (ν - 1)) (1 / 4 * z ^ 2) = G0 at *
  generalize pseries (pshift (struveC (ν - 1))) (1 / 4 * z ^ 2) = G1 at *
  generalize pseries (struveC ν) (1 / 4 * z ^ 2) = H0 at *
  generalize (1 / (√π * Gamma (ν + 1 / 2))) = κ at *
  field_simp
  linear_combination (4 * q) * hT

/-- **DLMF 10.22.2**: `∫ z^ν𝒞_ν(z)dz = π^{1/2}2^{ν−1}Γ(ν + ½) z (𝒞_ν(z)𝐇_{ν−1}(z) − 𝒞_{ν−1}(z)𝐇_ν(z))`
(`ν ≠ −½`). -/
theorem dlmf_10_22_2 (A B ν : ℂ) (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => √π * 2 ^ (ν - 1) * Gamma (ν + 1 / 2) * z *
        (cylinderC A B ν z * struveH (ν - 1) z - cylinderC A B (ν - 1) z * struveH ν z))
      (z ^ ν * cylinderC A B ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero hν
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have h := ((hasDerivAt_id z).const_mul (√π * 2 ^ (ν - 1) * Gamma (ν + 1 / 2))).mul
    (((hasDerivAt_cylinderC_sub A B ν hz).mul (hasDerivAt_struveH_pred ν hz)).sub
      ((hasDerivAt_cylinderC A B (ν - 1) hz).mul (hasDerivAt_struveH_sub ν hz)))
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
