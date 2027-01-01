/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section16

@[expose] public section

/-!
# DLMF §12.2(i)–(ii): Parabolic cylinder functions, differential equations, values at `z = 0`

The even and odd solutions `u₁`, `u₂` of 12.2.2 are `pcu1`, `pcu2` (12.7.12, 12.7.13; `u₁(0) = 1`, `u₁′(0) = 0`, `u₂(0) = 0`, `u₂′(0) = 1`).
DLMF fixes the standard solutions by their values at `z = 0`, 12.2.6–12.2.9; so `U(a, z)` and `V(a, z)` are defined here as the solutions with these values
(`pcfU`, `pcfV`; this is 12.4.1, 12.4.2), and `D_ν(z)` by 12.2.5 (`whittakerD`).

* 12.2.1 with `a ≠ 0` is carried into each of the forms 12.2.2–12.2.4 by an affine change of variable, and these forms into each other (`dlmf_12_2_1`,
  `dlmf_12_2_2_3`, `dlmf_12_2_4`). For `a = 0` it is not (then it is Airy's equation, or has constant coefficients).
* Every solution of 12.2.2 on a connected open set is `Au₁ + Bu₂`, so it is the restriction of an entire function (`IsPCFOn.eq_comb`).
* The functions are entire in `z` and in `a`, `ν` (`dlmf_12_2_i_entire`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The equations and their transformations -/

/-- `w` is entire and `w″ + q(z)w = 0`. -/
def IsEntireSol (q : ℂ → ℂ) (w : ℂ → ℂ) : Prop := Differentiable ℂ w ∧ ∀ z, deriv (deriv w) z + q z * w z = 0

theorem deriv_comp_affine (w : ℂ → ℂ) (l m : ℂ) : deriv (fun t => w (l * t + m)) = fun t => l * deriv w (l * t + m) := by
  funext t
  have h1 := deriv_comp_mul_left l (fun s => w (s + m)) t
  rw [h1, deriv_comp_add_const, smul_eq_mul]

/-- The change of variable `z = lt + m`. -/
theorem isEntireSol_affine (q w : ℂ → ℂ) {l : ℂ} (hl : l ≠ 0) (m : ℂ) :
    IsEntireSol q w ↔ IsEntireSol (fun t => l ^ 2 * q (l * t + m)) (fun t => w (l * t + m)) := by
  have hd2 (t : ℂ) : deriv (deriv fun t => w (l * t + m)) t = l ^ 2 * deriv (deriv w) (l * t + m) := by
    rw [deriv_comp_affine, deriv_const_mul_field]
    have := congrFun (deriv_comp_affine (deriv w) l m) t
    rw [this]; ring
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.comp (by fun_prop), fun t => by rw [hd2]; linear_combination l ^ 2 * h2 (l * t + m)⟩
  · rintro ⟨h1, h2⟩
    have hinv (z : ℂ) : l * (l⁻¹ * z - l⁻¹ * m) + m = z := by field_simp; ring
    refine ⟨?_, fun z => ?_⟩
    · have := h1.comp (by fun_prop : Differentiable ℂ fun z : ℂ => l⁻¹ * z - l⁻¹ * m)
      simpa only [Function.comp_def, hinv] using this
    · have h := h2 (l⁻¹ * z - l⁻¹ * m)
      simp only [hd2, hinv] at h
      refine mul_left_cancel₀ (pow_ne_zero 2 hl) ?_
      linear_combination h

/-- **DLMF 12.2.2**: `w″ − (¼z² + a)w = 0`. -/
def IsWeber (a : ℂ) (w : ℂ → ℂ) : Prop := IsEntireSol (fun z => -(1 / 4 * z ^ 2 + a)) w
/-- **DLMF 12.2.3**: `w″ + (¼z² − a)w = 0`. -/
def IsWeberW (a : ℂ) (w : ℂ → ℂ) : Prop := IsEntireSol (fun z => 1 / 4 * z ^ 2 - a) w
/-- **DLMF 12.2.4**: `w″ + (ν + ½ − ¼z²)w = 0`. -/
def IsWeberD (ν : ℂ) (w : ℂ → ℂ) : Prop := IsEntireSol (fun z => ν + 1 / 2 - 1 / 4 * z ^ 2) w

/-- 12.2.4 is 12.2.2 with `a = −½ − ν`. -/
theorem dlmf_12_2_4 (ν : ℂ) (w : ℂ → ℂ) : IsWeberD ν w ↔ IsWeber (-(1 / 2) - ν) w := by
  unfold IsWeberD IsWeber
  rw [show (fun z : ℂ => ν + 1 / 2 - 1 / 4 * z ^ 2) = fun z => -(1 / 4 * z ^ 2 + (-(1 / 2) - ν)) from funext fun z => by ring]

/-- 12.2.2 and 12.2.3 are carried into each other by `z ↦ lz`, `l⁴ = −1` (`l = e^{πi/4}`). -/
theorem dlmf_12_2_2_3 {l : ℂ} (hl : l ^ 4 = -1) (a : ℂ) (w : ℂ → ℂ) : IsWeber a w ↔ IsWeberW (l ^ 2 * a) fun t => w (l * t) := by
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have h := isEntireSol_affine (fun z => -(1 / 4 * z ^ 2 + a)) w hl0 0
  simp only [add_zero] at h
  unfold IsWeber IsWeberW
  rw [h, show (fun t : ℂ => l ^ 2 * -(1 / 4 * (l * t) ^ 2 + a)) = fun t => 1 / 4 * t ^ 2 - l ^ 2 * a from funext fun t => by
    linear_combination -(1 / 4 * t ^ 2) * hl]

/-- **DLMF 12.2.1** with `a ≠ 0`: `w″ + (az² + bz + c)w = 0` is carried into 12.2.2 by `z = lt − b/(2a)`, `al⁴ = −¼`, and into 12.2.3 if `al⁴ = ¼`. -/
theorem dlmf_12_2_1 {a : ℂ} (ha : a ≠ 0) (b c : ℂ) (w : ℂ → ℂ) :
    (∀ l : ℂ, a * l ^ 4 = -(1 / 4) → (IsEntireSol (fun z => a * z ^ 2 + b * z + c) w ↔
      IsWeber (l ^ 2 * (b ^ 2 / (4 * a) - c)) fun t => w (l * t - b / (2 * a)))) ∧
    (∀ l : ℂ, a * l ^ 4 = 1 / 4 → (IsEntireSol (fun z => a * z ^ 2 + b * z + c) w ↔
      IsWeberW (l ^ 2 * (b ^ 2 / (4 * a) - c)) fun t => w (l * t - b / (2 * a)))) ∧
    (∃ l : ℂ, a * l ^ 4 = -(1 / 4)) ∧ ∃ l : ℂ, a * l ^ 4 = 1 / 4 := by
  have hex (k : ℂ) : ∃ l : ℂ, a * l ^ 4 = k :=
    ⟨(k / a) ^ (((4 : ℕ) : ℂ)⁻¹), by rw [cpow_nat_inv_pow _ (by norm_num)]; field_simp⟩
  have e (l t : ℂ) : l ^ 2 * (a * (l * t + -(b / (2 * a))) ^ 2 + b * (l * t + -(b / (2 * a))) + c) = a * l ^ 4 * t ^ 2 - l ^ 2 * (b ^ 2 / (4 * a) - c) := by
    field_simp; ring
  refine ⟨fun l hl => ?_, fun l hl => ?_, hex _, hex _⟩
  all_goals
    have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
    rw [isEntireSol_affine _ _ hl0 (-(b / (2 * a)))]
    simp only [e, hl]
    simp only [← sub_eq_add_neg]
  · unfold IsWeber
    rw [show (fun t : ℂ => -(1 / 4) * t ^ 2 - l ^ 2 * (b ^ 2 / (4 * a) - c)) = fun z => -(1 / 4 * z ^ 2 + l ^ 2 * (b ^ 2 / (4 * a) - c)) from funext fun t => by ring]
  · rfl

/-! ### Solutions with their derivatives -/

/-- `w″ = (¼z² + a)w` on `D`, `w₁ = w′`. -/
def IsPCFOn (D : Set ℂ) (a : ℂ) (w w₁ : ℂ → ℂ) : Prop := ∀ z ∈ D, HasDerivAt w (w₁ z) z ∧ HasDerivAt w₁ ((1 / 4 * z ^ 2 + a) * w z) z

theorem isPCFOn_univ_iff (a : ℂ) (w : ℂ → ℂ) : IsWeber a w ↔ IsPCFOn univ a w (deriv w) := by
  constructor
  · rintro ⟨h1, h2⟩ z -
    refine ⟨(h1 z).hasDerivAt, ?_⟩
    have h3 : DifferentiableAt ℂ (deriv w) z := (h1.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem
    exact h3.hasDerivAt.congr_deriv (by linear_combination h2 z)
  · intro h
    exact ⟨fun z => (h z (mem_univ z)).1.differentiableAt, fun z => by rw [(h z (mem_univ z)).2.deriv]; ring⟩

theorem IsPCFOn.isWeber {a : ℂ} {w w₁ : ℂ → ℂ} (h : IsPCFOn univ a w w₁) : IsWeber a w := by
  have e : deriv w = w₁ := funext fun z => (h z (mem_univ z)).1.deriv
  exact (isPCFOn_univ_iff a w).2 (by rwa [e])

theorem IsPCFOn.comb {D : Set ℂ} {a : ℂ} {u u₁ v v₁ : ℂ → ℂ} (hu : IsPCFOn D a u u₁) (hv : IsPCFOn D a v v₁) (A B : ℂ) :
    IsPCFOn D a (fun z => A * u z + B * v z) (fun z => A * u₁ z + B * v₁ z) := fun z hz =>
  ⟨((hu z hz).1.const_mul A).add ((hv z hz).1.const_mul B), (((hu z hz).2.const_mul A).add ((hv z hz).2.const_mul B)).congr_deriv (by ring)⟩

/-- `w(sz)`, `s⁴ = 1`. -/
theorem IsPCFOn.comp_mul {a : ℂ} {w w₁ : ℂ → ℂ} (h : IsPCFOn univ a w w₁) {s : ℂ} (hs : s ^ 4 = 1) :
    IsPCFOn univ (s ^ 2 * a) (fun z => w (s * z)) (fun z => s * w₁ (s * z)) := fun z _ => by
  have hm : HasDerivAt (fun z : ℂ => s * z) s z := by simpa using (hasDerivAt_id z).const_mul s
  refine ⟨((h (s * z) (mem_univ _)).1.comp z hm).congr_deriv (by ring), (((h (s * z) (mem_univ _)).2.comp z hm).const_mul s).congr_deriv ?_⟩
  linear_combination (1 / 4 * z ^ 2 * w (s * z)) * hs

/-- The Wronskian of two solutions is constant on a connected open set. -/
theorem IsPCFOn.wronskian_const {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {a : ℂ} {u u₁ v v₁ : ℂ → ℂ} (hu : IsPCFOn D a u u₁)
    (hv : IsPCFOn D a v v₁) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) : u z * v₁ z - u₁ z * v z = u z' * v₁ z' - u₁ z' * v z' := by
  have hd : ∀ z ∈ D, HasDerivAt (fun z => u z * v₁ z - u₁ z * v z) 0 z := fun z hz =>
    (((hu z hz).1.mul (hv z hz).2).sub ((hu z hz).2.mul (hv z hz).1)).congr_deriv (by ring)
  exact hD.is_const_of_deriv_eq_zero hc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz hz'

/-! ### The even and the odd solution -/

theorem half_ne_neg_nat (n : ℕ) : (1 / 2 : ℂ) ≠ -n := fun h => by
  have := congrArg re h; simp at this; have h2 : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
theorem three_half_ne_neg_nat (n : ℕ) : (3 / 2 : ℂ) ≠ -n := fun h => by
  have := congrArg re h; simp at this; have h2 : (0 : ℝ) ≤ n := n.cast_nonneg; linarith

/-- `u₁(a, z) = e^{−¼z²}M(½a + ¼, ½, ½z²)`, the even solution of 12.2.2. -/
noncomputable def pcu1 (a z : ℂ) : ℂ := cexp (-(1 / 4 * z ^ 2)) * kummerM (a / 2 + 1 / 4) (1 / 2) (1 / 2 * z ^ 2)
/-- `u₂(a, z) = ze^{−¼z²}M(½a + ¾, 3/2, ½z²)`, the odd solution of 12.2.2. -/
noncomputable def pcu2 (a z : ℂ) : ℂ := z * (cexp (-(1 / 4 * z ^ 2)) * kummerM (a / 2 + 3 / 4) (3 / 2) (1 / 2 * z ^ 2))
/-- `u₁′`. -/
noncomputable def pcu1D (a z : ℂ) : ℂ := cexp (-(1 / 4 * z ^ 2)) *
  (z * pseries (pshift (kmC (a / 2 + 1 / 4) (1 / 2))) (1 / 2 * z ^ 2) - z / 2 * pseries (kmC (a / 2 + 1 / 4) (1 / 2)) (1 / 2 * z ^ 2))
/-- `u₂′`. -/
noncomputable def pcu2D (a z : ℂ) : ℂ := cexp (-(1 / 4 * z ^ 2)) *
  ((1 - z ^ 2 / 2) * pseries (kmC (a / 2 + 3 / 4) (3 / 2)) (1 / 2 * z ^ 2) + z ^ 2 * pseries (pshift (kmC (a / 2 + 3 / 4) (3 / 2))) (1 / 2 * z ^ 2))

theorem hasDerivAt_exp_quarter (z : ℂ) : HasDerivAt (fun z : ℂ => cexp (-(1 / 4 * z ^ 2))) (-(z / 2) * cexp (-(1 / 4 * z ^ 2))) z := by
  have h : HasDerivAt (fun z : ℂ => -(1 / 4 * z ^ 2)) (-(z / 2)) z := (hasDerivAt_quarter_sq z).neg.congr_deriv (by ring)
  exact h.cexp.congr_deriv (by ring)

theorem IsEntireCoeff.hasDerivAt_half_sq {c : ℕ → ℂ} (hc : IsEntireCoeff c) (z : ℂ) :
    HasDerivAt (fun z : ℂ => pseries c (1 / 2 * z ^ 2)) (z * pseries (pshift c) (1 / 2 * z ^ 2)) z := by
  have h : HasDerivAt (fun z : ℂ => 1 / 2 * z ^ 2) z z := by
    refine ((hasDerivAt_pow 2 z).const_mul (1 / 2)).congr_deriv ?_
    push_cast; ring
  exact ((hc.hasDerivAt (1 / 2 * z ^ 2)).comp z h).congr_deriv (mul_comm _ _)

theorem isPCFOn_pcu1 (a : ℂ) : IsPCFOn univ a (pcu1 a) (pcu1D a) := fun z _ => by
  have hc := kmC_entire (a / 2 + 1 / 4) half_ne_neg_nat
  have h0 := hc.hasDerivAt_half_sq z
  have h1 := hc.shift.hasDerivAt_half_sq z
  have hE := hasDerivAt_exp_quarter z
  have hode := kummer_pseries_ode (a / 2 + 1 / 4) half_ne_neg_nat (1 / 2 * z ^ 2)
  constructor
  · rw [show pcu1 a = fun z => cexp (-(1 / 4 * z ^ 2)) * pseries (kmC (a / 2 + 1 / 4) (1 / 2)) (1 / 2 * z ^ 2) from
      funext fun z => by rw [pcu1, kummerM_eq_pseries]]
    exact (hE.mul h0).congr_deriv (by rw [pcu1D]; ring)
  · have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    refine (hE.mul (((hasDerivAt_id z).mul h1).sub (h2.mul h0))).congr_deriv ?_
    rw [pcu1, kummerM_eq_pseries]
    simp only [id, Pi.sub_apply, Pi.mul_apply]
    linear_combination 2 * cexp (-(1 / 4 * z ^ 2)) * hode

theorem isPCFOn_pcu2 (a : ℂ) : IsPCFOn univ a (pcu2 a) (pcu2D a) := fun z _ => by
  have hc := kmC_entire (a / 2 + 3 / 4) three_half_ne_neg_nat
  have h0 := hc.hasDerivAt_half_sq z
  have h1 := hc.shift.hasDerivAt_half_sq z
  have hE := hasDerivAt_exp_quarter z
  have hode := kummer_pseries_ode (a / 2 + 3 / 4) three_half_ne_neg_nat (1 / 2 * z ^ 2)
  have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := (hasDerivAt_pow 2 z).congr_deriv (by push_cast; ring)
  constructor
  · rw [show pcu2 a = fun z => z * (cexp (-(1 / 4 * z ^ 2)) * pseries (kmC (a / 2 + 3 / 4) (3 / 2)) (1 / 2 * z ^ 2)) from
      funext fun z => by rw [pcu2, kummerM_eq_pseries]]
    refine ((hasDerivAt_id z).mul (hE.mul h0)).congr_deriv ?_
    simp only [id, Pi.mul_apply]; rw [pcu2D]; ring
  · refine (hE.mul ((((hsq.div_const 2).const_sub 1).mul h0).add (hsq.mul h1))).congr_deriv ?_
    rw [pcu2, kummerM_eq_pseries]
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination 2 * z * cexp (-(1 / 4 * z ^ 2)) * hode

theorem kmC_zero (a b : ℂ) : kmC a b 0 = 1 := by simp [kmC]

theorem pcu_zero (a : ℂ) : (pcu1 a 0 = 1 ∧ pcu1D a 0 = 0) ∧ pcu2 a 0 = 0 ∧ pcu2D a 0 = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [pcu1, kummerM_eq_pseries, pseries_zero', kmC_zero]
  · simp [pcu1D]
  · simp [pcu2]
  · simp [pcu2D, pseries_zero', kmC_zero]

theorem pcu_wronskian (a z : ℂ) : pcu1 a z * pcu2D a z - pcu1D a z * pcu2 a z = 1 := by
  rw [(isPCFOn_pcu1 a).wronskian_const isOpen_univ isPreconnected_univ (isPCFOn_pcu2 a) (mem_univ z) (mem_univ 0),
    (pcu_zero a).1.1, (pcu_zero a).1.2, (pcu_zero a).2.1, (pcu_zero a).2.2]; ring

/-- **§12.2(i)**: every solution of 12.2.2 on a connected open set is `Au₁ + Bu₂`; in particular it is the restriction of an entire function. -/
theorem IsPCFOn.eq_comb {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {a : ℂ} {w w₁ : ℂ → ℂ} (hw : IsPCFOn D a w w₁) :
    ∃ A B : ℂ, ∀ z ∈ D, w z = A * pcu1 a z + B * pcu2 a z ∧ w₁ z = A * pcu1D a z + B * pcu2D a z := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun z hz => absurd hz (notMem_empty z)⟩
  refine ⟨w z₀ * pcu2D a z₀ - w₁ z₀ * pcu2 a z₀, -(w z₀ * pcu1D a z₀ - w₁ z₀ * pcu1 a z₀), fun z hz => ?_⟩
  have h1 := hw.wronskian_const hD hc (fun z _ => isPCFOn_pcu1 a z (mem_univ z)) hz₀ hz
  have h2 := hw.wronskian_const hD hc (fun z _ => isPCFOn_pcu2 a z (mem_univ z)) hz₀ hz
  have h3 := pcu_wronskian a z
  rw [h1, h2]
  exact ⟨by linear_combination -w z * h3, by linear_combination -w₁ z * h3⟩

/-- An entire solution is determined by its values at `0`: `w = w(0)u₁ + w′(0)u₂`. -/
theorem IsPCFOn.eq_values {a : ℂ} {w w₁ : ℂ → ℂ} (hw : IsPCFOn univ a w w₁) (z : ℂ) :
    w z = w 0 * pcu1 a z + w₁ 0 * pcu2 a z ∧ w₁ z = w 0 * pcu1D a z + w₁ 0 * pcu2D a z := by
  obtain ⟨A, B, h⟩ := hw.eq_comb isOpen_univ isPreconnected_univ
  have h0 := h 0 (mem_univ 0)
  rw [(pcu_zero a).1.1, (pcu_zero a).1.2, (pcu_zero a).2.1, (pcu_zero a).2.2] at h0
  have hA : w 0 = A := by linear_combination h0.1
  have hB : w₁ 0 = B := by linear_combination h0.2
  rw [hA, hB]; exact h z (mem_univ z)

theorem IsPCFOn.ext {a : ℂ} {u u₁ v v₁ : ℂ → ℂ} (hu : IsPCFOn univ a u u₁) (hv : IsPCFOn univ a v v₁) (h0 : u 0 = v 0) (h1 : u₁ 0 = v₁ 0) (z : ℂ) : u z = v z := by
  rw [(hu.eq_values z).1, (hv.eq_values z).1, h0, h1]

/-! ### `U`, `V`, `D` -/

/-- `U(a, 0)`, 12.2.6. -/
noncomputable def pcfU0 (a : ℂ) : ℂ := √π / (2 ^ (a / 2 + 1 / 4) * Gamma (3 / 4 + a / 2))
/-- `U′(a, 0)`, 12.2.7. -/
noncomputable def pcfU1 (a : ℂ) : ℂ := -(√π / (2 ^ (a / 2 - 1 / 4) * Gamma (1 / 4 + a / 2)))
/-- `V(a, 0)`, 12.2.8. -/
noncomputable def pcfV0 (a : ℂ) : ℂ := π * 2 ^ (a / 2 + 1 / 4) / (Gamma (3 / 4 - a / 2) ^ 2 * Gamma (1 / 4 + a / 2))
/-- `V′(a, 0)`, 12.2.9. -/
noncomputable def pcfV1 (a : ℂ) : ℂ := π * 2 ^ (a / 2 + 3 / 4) / (Gamma (1 / 4 - a / 2) ^ 2 * Gamma (3 / 4 + a / 2))

/-- The parabolic cylinder function `U(a, z)`: the solution of 12.2.2 with the values 12.2.6, 12.2.7. -/
noncomputable def pcfU (a z : ℂ) : ℂ := pcfU0 a * pcu1 a z + pcfU1 a * pcu2 a z
/-- `U′(a, z)`. -/
noncomputable def pcfUD (a z : ℂ) : ℂ := pcfU0 a * pcu1D a z + pcfU1 a * pcu2D a z
/-- The parabolic cylinder function `V(a, z)`: the solution of 12.2.2 with the values 12.2.8, 12.2.9. -/
noncomputable def pcfV (a z : ℂ) : ℂ := pcfV0 a * pcu1 a z + pcfV1 a * pcu2 a z
/-- `V′(a, z)`. -/
noncomputable def pcfVD (a z : ℂ) : ℂ := pcfV0 a * pcu1D a z + pcfV1 a * pcu2D a z

/-- **DLMF 12.2.5**: Whittaker's `D_ν(z) = U(−½ − ν, z)`. -/
noncomputable def whittakerD (ν z : ℂ) : ℂ := pcfU (-(1 / 2) - ν) z

theorem isPCFOn_pcfU (a : ℂ) : IsPCFOn univ a (pcfU a) (pcfUD a) := (isPCFOn_pcu1 a).comb (isPCFOn_pcu2 a) _ _
theorem isPCFOn_pcfV (a : ℂ) : IsPCFOn univ a (pcfV a) (pcfVD a) := (isPCFOn_pcu1 a).comb (isPCFOn_pcu2 a) _ _

theorem deriv_pcfU (a : ℂ) : deriv (pcfU a) = pcfUD a := funext fun z => (isPCFOn_pcfU a z (mem_univ z)).1.deriv
theorem deriv_pcfV (a : ℂ) : deriv (pcfV a) = pcfVD a := funext fun z => (isPCFOn_pcfV a z (mem_univ z)).1.deriv

theorem pcf_values (a : ℂ) : (pcfU a 0 = pcfU0 a ∧ pcfUD a 0 = pcfU1 a) ∧ pcfV a 0 = pcfV0 a ∧ pcfVD a 0 = pcfV1 a := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pcu_zero a
  simp [pcfU, pcfUD, pcfV, pcfVD, h1, h2, h3, h4]

/-- **DLMF 12.2.6**: `U(a, 0) = √π/(2^{½a+¼}Γ(¾ + ½a))`. -/
theorem dlmf_12_2_6 (a : ℂ) : pcfU a 0 = √π / (2 ^ (a / 2 + 1 / 4) * Gamma (3 / 4 + a / 2)) := (pcf_values a).1.1
/-- **DLMF 12.2.7**: `U′(a, 0) = −√π/(2^{½a−¼}Γ(¼ + ½a))`. -/
theorem dlmf_12_2_7 (a : ℂ) : deriv (pcfU a) 0 = -(√π / (2 ^ (a / 2 - 1 / 4) * Gamma (1 / 4 + a / 2))) := by rw [deriv_pcfU]; exact (pcf_values a).1.2
/-- **DLMF 12.2.8**: `V(a, 0) = π2^{½a+¼}/(Γ(¾ − ½a)²Γ(¼ + ½a))`. -/
theorem dlmf_12_2_8 (a : ℂ) : pcfV a 0 = π * 2 ^ (a / 2 + 1 / 4) / (Gamma (3 / 4 - a / 2) ^ 2 * Gamma (1 / 4 + a / 2)) := (pcf_values a).2.1
/-- **DLMF 12.2.9**: `V′(a, 0) = π2^{½a+¾}/(Γ(¼ − ½a)²Γ(¾ + ½a))`. -/
theorem dlmf_12_2_9 (a : ℂ) : deriv (pcfV a) 0 = π * 2 ^ (a / 2 + 3 / 4) / (Gamma (1 / 4 - a / 2) ^ 2 * Gamma (3 / 4 + a / 2)) := by
  rw [deriv_pcfV]; exact (pcf_values a).2.2

/-- `U`, `V` are the only entire solutions of 12.2.2 with the values 12.2.6–12.2.9. -/
theorem pcf_unique {a : ℂ} {w : ℂ → ℂ} (hw : IsWeber a w) :
    (w 0 = pcfU a 0 → deriv w 0 = deriv (pcfU a) 0 → w = pcfU a) ∧ (w 0 = pcfV a 0 → deriv w 0 = deriv (pcfV a) 0 → w = pcfV a) := by
  have h := (isPCFOn_univ_iff a w).1 hw
  exact ⟨fun h0 h1 => funext (h.ext (isPCFOn_pcfU a) h0 (by rw [h1, deriv_pcfU])), fun h0 h1 => funext (h.ext (isPCFOn_pcfV a) h0 (by rw [h1, deriv_pcfV]))⟩

/-- **§12.2(i)**, standard solutions: `U(a, ±z)`, `V(a, ±z)`, `U(−a, ±iz)` solve 12.2.2; `D_ν(±z)` solve 12.2.4. -/
theorem dlmf_12_2_i_solutions (a ν : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : IsWeber a (fun z => pcfU a (σ * z)) ∧ IsWeber a (fun z => pcfV a (σ * z)) ∧
    IsWeber a (fun z => pcfU (-a) (σ * I * z)) ∧ IsWeberD ν (fun z => whittakerD ν (σ * z)) := by
  have h2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h4 : σ ^ 4 = 1 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, h2, one_pow]
  have key {b : ℂ} {w w₁ : ℂ → ℂ} (h : IsPCFOn univ b w w₁) : IsWeber b fun z => w (σ * z) := by
    have := (h.comp_mul h4).isWeber
    rwa [h2, one_mul] at this
  refine ⟨key (isPCFOn_pcfU a), key (isPCFOn_pcfV a), ?_, (dlmf_12_2_4 _ _).2 (key (isPCFOn_pcfU _))⟩
  have h := ((isPCFOn_pcfU (-a)).comp_mul (s := σ * I) (by rw [mul_pow, h4, I_pow_four, one_mul])).isWeber
  rwa [mul_pow, h2, I_sq, one_mul, neg_one_mul, neg_neg] at h

/-! ### Entire functions of the parameter -/

theorem norm_kmC_le (a b : ℂ) {r : ℝ} (hr : ‖a‖ ≤ r) (s : ℕ) : ‖kmC a b s‖ ≤ ‖kmC r b s‖ := by
  have h : ∀ s : ℕ, ‖(ascPochhammer ℂ s).eval a‖ ≤ ‖(ascPochhammer ℂ s).eval (r : ℂ)‖ := fun s => by
    have hr0 : 0 ≤ r := (norm_nonneg a).trans hr
    induction s with
    | zero => simp
    | succ s ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul]
      refine mul_le_mul ih ?_ (norm_nonneg _) (norm_nonneg _)
      rw [show (r : ℂ) + s = ((r + s : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
      exact (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
  unfold kmC
  rw [norm_div, norm_div, norm_div, norm_div]
  gcongr
  exact h s

/-- `M(a, b, w)` is entire in `a`. -/
theorem differentiable_kummerM_left {b : ℂ} (hb : ∀ n : ℕ, b ≠ -n) (w : ℂ) : Differentiable ℂ fun a => kummerM a b w := by
  have key (r : ℝ) (hr : 0 < r) : DifferentiableOn ℂ (fun a => ∑' s, kmC a b s * w ^ s) (Metric.ball 0 r) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun s => ‖kmC r b s‖ * ‖w‖ ^ s) (kmC_entire r hb ‖w‖ (norm_nonneg w)) (fun s => ?_) Metric.isOpen_ball
      fun s a ha => ?_
    · unfold kmC
      exact ((((ascPochhammer ℂ s).differentiable.div_const _).div_const _).mul_const _).differentiableOn
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_kmC_le a b (by simpa using (Metric.mem_ball.1 ha).le) s) (by positivity)
  intro a
  have h := (key (‖a‖ + 1) (by positivity)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp : a ∈ Metric.ball 0 (‖a‖ + 1)))
  simpa only [kummerM_eq_pseries, pseries] using h

theorem differentiable_pcu_left (z : ℂ) : Differentiable ℂ (fun a => pcu1 a z) ∧ Differentiable ℂ fun a => pcu2 a z :=
  ⟨((differentiable_kummerM_left half_ne_neg_nat _).comp (by fun_prop : Differentiable ℂ fun a : ℂ => a / 2 + 1 / 4)).const_mul _,
    (((differentiable_kummerM_left three_half_ne_neg_nat _).comp (by fun_prop : Differentiable ℂ fun a : ℂ => a / 2 + 3 / 4)).const_mul _).const_mul z⟩

theorem differentiable_pcf_values : (Differentiable ℂ pcfU0 ∧ Differentiable ℂ pcfU1) ∧ Differentiable ℂ pcfV0 ∧ Differentiable ℂ pcfV1 := by
  have hG {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun a => (Gamma (f a))⁻¹ := differentiable_one_div_Gamma.comp hf
  have h2 {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun a => (2 : ℂ) ^ f a := fun a => (hf a).const_cpow (Or.inl two_ne_zero)
  have h2i {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun a => ((2 : ℂ) ^ f a)⁻¹ := fun a =>
    ((h2 hf) a).inv fun h => two_ne_zero ((cpow_eq_zero_iff _ _).1 h).1
  have cg {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (e : ∀ a, g a = f a) : Differentiable ℂ g := by rwa [funext e]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine cg (((h2i (f := fun a => a / 2 + 1 / 4) (by fun_prop)).mul (hG (f := fun a => 3 / 4 + a / 2) (by fun_prop))).const_mul ((√π : ℝ) : ℂ)) fun a => ?_
    rw [pcfU0, div_eq_mul_inv, mul_inv]; rfl
  · refine cg (((h2i (f := fun a => a / 2 - 1 / 4) (by fun_prop)).mul (hG (f := fun a => 1 / 4 + a / 2) (by fun_prop))).const_mul (-((√π : ℝ) : ℂ))) fun a => ?_
    rw [pcfU1, div_eq_mul_inv, mul_inv]; simp only [Pi.mul_apply]; ring
  · refine cg (((h2 (f := fun a => a / 2 + 1 / 4) (by fun_prop)).const_mul (π : ℂ)).mul (((hG (f := fun a => 3 / 4 - a / 2) (by fun_prop)).pow 2).mul
      (hG (f := fun a => 1 / 4 + a / 2) (by fun_prop)))) fun a => ?_
    rw [pcfV0, div_eq_mul_inv, mul_inv, ← inv_pow]; rfl
  · refine cg (((h2 (f := fun a => a / 2 + 3 / 4) (by fun_prop)).const_mul (π : ℂ)).mul (((hG (f := fun a => 1 / 4 - a / 2) (by fun_prop)).pow 2).mul
      (hG (f := fun a => 3 / 4 + a / 2) (by fun_prop)))) fun a => ?_
    rw [pcfV1, div_eq_mul_inv, mul_inv, ← inv_pow]; rfl

/-- **§12.2(i)**: "All solutions are entire functions of `z` and entire functions of `a` or `ν`". -/
theorem dlmf_12_2_i_entire (a ν z : ℂ) : (Differentiable ℂ (pcfU a) ∧ Differentiable ℂ (pcfV a) ∧ Differentiable ℂ (whittakerD ν)) ∧
    Differentiable ℂ (fun a => pcfU a z) ∧ Differentiable ℂ (fun a => pcfV a z) ∧ Differentiable ℂ fun ν => whittakerD ν z := by
  have hz (a : ℂ) : Differentiable ℂ (pcfU a) := fun z => (isPCFOn_pcfU a z (mem_univ z)).1.differentiableAt
  obtain ⟨u1, u2⟩ := differentiable_pcu_left z
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := differentiable_pcf_values
  have hU : Differentiable ℂ fun a => pcfU a z := (c1.mul u1).add (c2.mul u2)
  exact ⟨⟨hz a, fun z => (isPCFOn_pcfV a z (mem_univ z)).1.differentiableAt, hz _⟩, hU, (c3.mul u1).add (c4.mul u2),
    hU.comp (by fun_prop : Differentiable ℂ fun ν : ℂ => -(1 / 2) - ν)⟩

end Azurite.DLMF
