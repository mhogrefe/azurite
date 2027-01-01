/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section13
public import Azurite.Texts.DLMF.Chapter12.Section7Bessel
public import Azurite.Texts.DLMF.Chapter12.Section2Phase

@[expose] public section

/-!
# DLMF §12.14(i), (ii), (v), (vii): the function `W(a, x)`

`w″ + (¼x² − a)w = 0` (12.2.3) for real `a`, `x`.

* `w₁(a, z)`, `w₂(a, z)` (`pcw1`, `pcw2`): the even and the odd solution, `u₁`, `u₂` of 12.2.2 with `ia` for `a` at `ze^{−πi/4}`. They are entire in `z` and real for real `a`, `z`.
* `W(a, z)` (`pcfWz`, for real arguments `pcfWr`) is defined by its values 12.14.1, 12.14.2 at `0`.
* 12.14.3 (`dlmf_12_14_3`), the power series 12.14.8–12.14.12, the Bessel functions for `a = 0` (12.14.13, 12.14.14; also 10.16.3, 10.16.4) and Kummer's function (12.14.15, 12.14.16).
-/

open Complex Set Filter Topology
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### Solutions of 12.2.3 -/

/-- `e^{−πi/4}`. -/
noncomputable def pcwω : ℂ := cexp (-(π / 4 * I))

theorem pcwω_facts : pcwω ≠ 0 ∧ pcwω ^ 2 = -I ∧ pcwω⁻¹ = I * pcwω ∧ cexp (π / 4 * I) = I * pcwω ∧ conj pcwω = I * pcwω ∧ ‖pcwω‖ = 1 := by
  have h0 : pcwω ≠ 0 := exp_ne_zero _
  have h2 : pcwω ^ 2 = -I := by
    rw [pcwω, ← exp_natCast_mul, show ((2 : ℕ) : ℂ) * -(π / 4 * I) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hi : pcwω⁻¹ = I * pcwω := inv_eq_of_mul_eq_one_right (by linear_combination I * h2 - I_sq)
  have he : cexp (π / 4 * I) = I * pcwω := by rw [← hi, pcwω, Complex.exp_neg, inv_inv]
  refine ⟨h0, h2, hi, he, ?_, ?_⟩
  · rw [← he, pcwω, ← Complex.exp_conj]; congr 1; simp [map_ofNat]
  · rw [pcwω, show -((π : ℂ) / 4 * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- `f` solves 12.2.3, `f₁ = f′`. -/
def IsPCW (a : ℂ) (f f₁ : ℂ → ℂ) : Prop := ∀ z, HasDerivAt f (f₁ z) z ∧ HasDerivAt f₁ ((a - 1 / 4 * z ^ 2) * f z) z

/-- 12.2.2 becomes 12.2.3. -/
theorem IsPCFOn.toW {A a l : ℂ} {w w₁ : ℂ → ℂ} (h : IsPCFOn univ A w w₁) (hl : l ^ 4 = -1) (hA : l ^ 2 * A = a) (κ : ℂ) : IsPCW a (fun z => κ * w (l * z)) (fun z => κ * (l * w₁ (l * z))) := fun z => by
  have hm : HasDerivAt (fun z : ℂ => l * z) l z := by simpa using (hasDerivAt_id z).const_mul l
  obtain ⟨h1, h2⟩ := h (l * z) (mem_univ _)
  refine ⟨((h1.comp z hm).const_mul κ).congr_deriv (by ring), (((h2.comp z hm).const_mul l).const_mul κ).congr_deriv ?_⟩
  linear_combination (κ * w (l * z)) * hA + (1 / 4 * κ * z ^ 2 * w (l * z)) * hl

theorem pcwω_pow_four : pcwω ^ 4 = -1 := by
  rw [show pcwω ^ 4 = (pcwω ^ 2) ^ 2 by ring, pcwω_facts.2.1, neg_sq, I_sq]

theorem IsPCW.neg {a : ℂ} {f f₁ : ℂ → ℂ} (h : IsPCW a f f₁) : IsPCW a (fun z => f (-z)) (fun z => -f₁ (-z)) := fun z => by
  refine ⟨((h (-z)).1.comp z (hasDerivAt_neg z)).congr_deriv (by ring), ((h (-z)).2.comp z (hasDerivAt_neg z)).neg.congr_deriv (by ring)⟩

theorem IsPCW.comb {a : ℂ} {f f₁ g g₁ : ℂ → ℂ} (hf : IsPCW a f f₁) (hg : IsPCW a g g₁) (A B : ℂ) : IsPCW a (fun z => A * f z + B * g z) (fun z => A * f₁ z + B * g₁ z) := fun z =>
  ⟨((hf z).1.const_mul A).add ((hg z).1.const_mul B), (((hf z).2.const_mul A).add ((hg z).2.const_mul B)).congr_deriv (by ring)⟩

/-- The Wronskian is constant. -/
theorem IsPCW.wronskian {a : ℂ} {f f₁ g g₁ : ℂ → ℂ} (hf : IsPCW a f f₁) (hg : IsPCW a g g₁) (z : ℂ) : f z * g₁ z - f₁ z * g z = f 0 * g₁ 0 - f₁ 0 * g 0 := by
  have hd (z : ℂ) : HasDerivAt (fun z => f z * g₁ z - f₁ z * g z) 0 z := (((hf z).1.mul (hg z).2).sub ((hf z).2.mul (hg z).1)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0

/-- **`w₁(a, z)`** (12.14.9). -/
noncomputable def pcw1 (a z : ℂ) : ℂ := pcu1 (I * a) (pcwω * z)
noncomputable def pcw1D (a z : ℂ) : ℂ := pcwω * pcu1D (I * a) (pcwω * z)
/-- **`w₂(a, z)`** (12.14.10). -/
noncomputable def pcw2 (a z : ℂ) : ℂ := pcwω⁻¹ * pcu2 (I * a) (pcwω * z)
noncomputable def pcw2D (a z : ℂ) : ℂ := pcu2D (I * a) (pcwω * z)

theorem isPCW_pcw (a : ℂ) : IsPCW a (pcw1 a) (pcw1D a) ∧ IsPCW a (pcw2 a) (pcw2D a) := by
  obtain ⟨h0, h2, -⟩ := pcwω_facts
  have hA : pcwω ^ 2 * (I * a) = a := by rw [h2]; linear_combination (-a) * I_sq
  constructor
  · have h := (isPCFOn_pcu1 (I * a)).toW pcwω_pow_four hA 1
    simp only [one_mul] at h; exact h
  · have h := (isPCFOn_pcu2 (I * a)).toW pcwω_pow_four hA pcwω⁻¹
    have e : (fun z => pcwω⁻¹ * (pcwω * pcu2D (I * a) (pcwω * z))) = pcw2D a := funext fun z => by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul, pcw2D]
    rw [e] at h; exact h

theorem pcw_zero (a : ℂ) : (pcw1 a 0 = 1 ∧ pcw1D a 0 = 0) ∧ pcw2 a 0 = 0 ∧ pcw2D a 0 = 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pcu_zero (I * a)
  simp [pcw1, pcw1D, pcw2, pcw2D, h1, h2, h3, h4]

/-- A solution is determined by its values at `0`. -/
theorem IsPCW.eq_values {a : ℂ} {f f₁ : ℂ → ℂ} (h : IsPCW a f f₁) (z : ℂ) : f z = f 0 * pcw1 a z + f₁ 0 * pcw2 a z ∧ f₁ z = f 0 * pcw1D a z + f₁ 0 * pcw2D a z := by
  obtain ⟨h1, h2⟩ := isPCW_pcw a
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pcw_zero a
  have w0 := h1.wronskian h2 z
  have w1 := h.wronskian h1 z
  have w2 := h.wronskian h2 z
  rw [a1, a2, a3, a4] at w0
  rw [a1, a2] at w1
  rw [a3, a4] at w2
  constructor
  · linear_combination (-f z) * w0 + pcw1 a z * w2 - pcw2 a z * w1
  · linear_combination (-f₁ z) * w0 + pcw1D a z * w2 - pcw2D a z * w1

/-- `w₁` is even, `w₂` is odd. -/
theorem pcw_parity (a z : ℂ) : (pcw1 a (-z) = pcw1 a z ∧ pcw1D a (-z) = -pcw1D a z) ∧ pcw2 a (-z) = -pcw2 a z ∧ pcw2D a (-z) = pcw2D a z := by
  obtain ⟨h1, h2⟩ := isPCW_pcw a
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pcw_zero a
  obtain ⟨e1, e2⟩ := h1.neg.eq_values z
  obtain ⟨e3, e4⟩ := h2.neg.eq_values z
  simp only [neg_zero, a1, a2, a3, a4] at e1 e2 e3 e4
  refine ⟨⟨by linear_combination e1, by linear_combination -e2⟩, by linear_combination e3, by linear_combination -e4⟩

theorem pcw_conj (a z : ℂ) : (conj (pcw1 a z) = pcw1 (conj a) (conj z) ∧ conj (pcw1D a z) = pcw1D (conj a) (conj z)) ∧ conj (pcw2 a z) = pcw2 (conj a) (conj z) ∧ conj (pcw2D a z) = pcw2D (conj a) (conj z) := by
  have hc {f f₁ : ℂ → ℂ} (h : IsPCW (conj a) f f₁) : IsPCW a (fun z => conj (f (conj z))) (fun z => conj (f₁ (conj z))) := fun z => by
    have k1 := (h (conj z)).1.conj_conj
    have k2 := (h (conj z)).2.conj_conj
    rw [conj_conj] at k1 k2
    refine ⟨k1, k2.congr_deriv ?_⟩
    simp [map_mul, map_sub, map_ofNat]
  obtain ⟨h1, h2⟩ := isPCW_pcw (conj a)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pcw_zero (conj a)
  obtain ⟨e1, e2⟩ := (hc h1).eq_values z
  obtain ⟨e3, e4⟩ := (hc h2).eq_values z
  simp only [map_zero, a1, a2, a3, a4, map_one, one_mul, zero_mul, add_zero, zero_add] at e1 e2 e3 e4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← e1, conj_conj]
  · rw [← e2, conj_conj]
  · rw [← e3, conj_conj]
  · rw [← e4, conj_conj]

/-! ### `W(a, x)` -/

/-- **DLMF 12.14.1**: `W(a, 0) = 2^{−¾}|Γ(¼ + ½ia)/Γ(¾ + ½ia)|^{½}`. -/
noncomputable def pcfW0 (a : ℝ) : ℝ := 2 ^ (-(3 / 4) : ℝ) * ‖Gamma (1 / 4 + 1 / 2 * I * a) / Gamma (3 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ)
/-- **DLMF 12.14.2**: `W′(a, 0) = −2^{−¼}|Γ(¾ + ½ia)/Γ(¼ + ½ia)|^{½}`. -/
noncomputable def pcfW1 (a : ℝ) : ℝ := -2 ^ (-(1 / 4) : ℝ) * ‖Gamma (3 / 4 + 1 / 2 * I * a) / Gamma (1 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ)

/-- **`W(a, z)`**, `a` real: the solution of 12.2.3 with the values 12.14.1, 12.14.2 (**12.14.8**). -/
noncomputable def pcfWz (a : ℝ) (z : ℂ) : ℂ := pcfW0 a * pcw1 a z + pcfW1 a * pcw2 a z
/-- `W′(a, z)`. -/
noncomputable def pcfWD (a : ℝ) (z : ℂ) : ℂ := pcfW0 a * pcw1D a z + pcfW1 a * pcw2D a z
/-- `W(a, x)`, `W′(a, x)` for real `x`. -/
noncomputable def pcfWr (a x : ℝ) : ℝ := (pcfWz a x).re
noncomputable def pcfWDr (a x : ℝ) : ℝ := (pcfWD a x).re

theorem isPCW_pcfW (a : ℝ) : IsPCW a (pcfWz a) (pcfWD a) := (isPCW_pcw a).1.comb (isPCW_pcw a).2 _ _

/-- `W(a, z)` solves **DLMF 12.2.3**. -/
theorem isWeberW_pcfW (a : ℝ) : IsWeberW a (pcfWz a) := by
  have h := isPCW_pcfW a
  have e : deriv (pcfWz a) = pcfWD a := funext fun z => (h z).1.deriv
  refine ⟨fun z => (h z).1.differentiableAt, fun z => ?_⟩
  rw [e, (h z).2.deriv]; ring

theorem pcfW_ofReal (a x : ℝ) : pcfWz a x = pcfWr a x ∧ pcfWD a x = pcfWDr a x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pcw_conj a x
  simp only [conj_ofReal] at h1 h2 h3 h4
  constructor
  · refine (conj_eq_iff_re.1 ?_).symm
    rw [pcfWz, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, h1, h3]
  · refine (conj_eq_iff_re.1 ?_).symm
    rw [pcfWD, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, h2, h4]

theorem hasDerivAt_pcfWr (a x : ℝ) : HasDerivAt (pcfWr a) (pcfWDr a x) x ∧ HasDerivAt (pcfWDr a) ((a - 1 / 4 * x ^ 2) * pcfWr a x) x := by
  obtain ⟨h1, h2⟩ := isPCW_pcfW a (x : ℂ)
  have k2 := h2.real_of_complex
  rw [(pcfW_ofReal a x).1, show ((a : ℂ) - 1 / 4 * (x : ℂ) ^ 2) * (pcfWr a x : ℝ) = (((a - 1 / 4 * x ^ 2) * pcfWr a x : ℝ) : ℂ) by push_cast; ring, ofReal_re] at k2
  exact ⟨h1.real_of_complex, k2⟩

theorem Gamma_quarter_ne (a : ℝ) : Gamma (1 / 4 + 1 / 2 * I * a) ≠ 0 ∧ Gamma (3 / 4 + 1 / 2 * I * a) ≠ 0 := by
  constructor <;> refine Complex.Gamma_ne_zero_of_re_pos ?_
  · rw [show (1 / 4 + 1 / 2 * I * a : ℂ) = ((1 / 4 : ℝ) : ℂ) + ((1 / 2 * a : ℝ) : ℂ) * I by push_cast; ring]; simp
  · rw [show (3 / 4 + 1 / 2 * I * a : ℂ) = ((3 / 4 : ℝ) : ℂ) + ((1 / 2 * a : ℝ) : ℂ) * I by push_cast; ring]; simp

theorem pcfW0_pos (a : ℝ) : 0 < pcfW0 a ∧ pcfW1 a < 0 ∧ pcfW0 a * pcfW1 a = -(1 / 2) := by
  obtain ⟨h1, h2⟩ := Gamma_quarter_ne a
  have n1 := norm_pos_iff.2 h1
  have n2 := norm_pos_iff.2 h2
  have p0 : 0 < pcfW0 a := by unfold pcfW0; rw [norm_div]; positivity
  have p1 : pcfW1 a < 0 := by unfold pcfW1; rw [norm_div, neg_mul]; exact neg_neg_of_pos (by positivity)
  refine ⟨p0, p1, ?_⟩
  have e : ‖Gamma (1 / 4 + 1 / 2 * I * a) / Gamma (3 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ) * ‖Gamma (3 / 4 + 1 / 2 * I * a) / Gamma (1 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_div, norm_div, div_mul_div_cancel₀ n2.ne', div_self n1.ne', Real.one_rpow]
  have e2 : (2 : ℝ) ^ (-(3 / 4) : ℝ) * 2 ^ (-(1 / 4) : ℝ) = 1 / 2 := by rw [← Real.rpow_add two_pos]; norm_num [Real.rpow_neg_one]
  rw [pcfW0, pcfW1]
  linear_combination (-(2 : ℝ) ^ (-(3 / 4) : ℝ) * 2 ^ (-(1 / 4) : ℝ)) * e - e2

/-- **DLMF 12.14.1, 12.14.2.** -/
theorem dlmf_12_14_1_2 (a : ℝ) : pcfWr a 0 = 2 ^ (-(3 / 4) : ℝ) * ‖Gamma (1 / 4 + 1 / 2 * I * a) / Gamma (3 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ) ∧
    deriv (pcfWr a) 0 = -2 ^ (-(1 / 4) : ℝ) * ‖Gamma (3 / 4 + 1 / 2 * I * a) / Gamma (1 / 4 + 1 / 2 * I * a)‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pcw_zero a
  rw [(hasDerivAt_pcfWr a 0).1.deriv, pcfWr, pcfWDr, pcfWz, pcfWD, ofReal_zero, a1, a2, a3, a4]
  simp [pcfW0, pcfW1]

theorem pcfW_zero (a : ℝ) : pcfWz a 0 = pcfW0 a ∧ pcfWD a 0 = pcfW1 a := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pcw_zero a
  rw [pcfWz, pcfWD, a1, a2, a3, a4]; simp

/-- **DLMF 12.14.3**: `𝒲{W(a, x), W(a, −x)} = 1`. -/
theorem dlmf_12_14_3 (a x : ℝ) : pcfWr a x * deriv (fun x => pcfWr a (-x)) x - deriv (pcfWr a) x * pcfWr a (-x) = 1 := by
  have h := isPCW_pcfW a
  have hw := h.wronskian h.neg (x : ℂ)
  obtain ⟨z1, z2⟩ := pcfW_zero a
  have h01 := (pcfW0_pos a).2.2
  have h01c : (pcfW0 a : ℂ) * pcfW1 a = -(1 / 2) := by have := congrArg Complex.ofReal h01; push_cast at this; exact this
  rw [neg_zero, z1, z2, ← ofReal_neg, (pcfW_ofReal a x).1, (pcfW_ofReal a x).2, (pcfW_ofReal a (-x)).1, (pcfW_ofReal a (-x)).2] at hw
  have hd : deriv (fun x => pcfWr a (-x)) x = -pcfWDr a (-x) := ((hasDerivAt_pcfWr a (-x)).1.comp x (hasDerivAt_neg x)).congr_deriv (by ring) |>.deriv
  rw [hd, (hasDerivAt_pcfWr a x).1.deriv]
  apply ofReal_injective
  push_cast
  linear_combination hw - 2 * h01c

/-! ### Power series -/

/-- **DLMF 12.14.11, 12.14.12**: `αₙ(a)`, `βₙ(a)`. -/
noncomputable def pcwα (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n + 2 => a * pcwα a (n + 1) - 1 / 2 * (n + 1) * (2 * n + 1) * pcwα a n
noncomputable def pcwβ (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n + 2 => a * pcwβ a (n + 1) - 1 / 2 * (n + 1) * (2 * n + 3) * pcwβ a n

theorem IsPCW.iterated {a : ℂ} {f f₁ : ℂ → ℂ} (h : IsPCW a f f₁) : (∀ z, iteratedDeriv 1 f z = f₁ z) ∧ (∀ z, iteratedDeriv 2 f z = (a - 1 / 4 * z ^ 2) * f z) ∧
    (∀ z, iteratedDeriv 3 f z = (a - 1 / 4 * z ^ 2) * f₁ z - 1 / 2 * z * f z) ∧
    ∀ (m : ℕ) (z : ℂ), iteratedDeriv (m + 4) f z = (a - 1 / 4 * z ^ 2) * iteratedDeriv (m + 2) f z - (m + 2) / 2 * z * iteratedDeriv (m + 1) f z - (m + 2) * (m + 1) / 4 * iteratedDeriv m f z := by
  have hf : ContDiff ℂ ⊤ f := Differentiable.contDiff fun z => (h z).1.differentiableAt
  have hd (m : ℕ) (z : ℂ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f z) z := by
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)) z).hasDerivAt
  have e0 : iteratedDeriv 0 f = f := iteratedDeriv_zero
  have hq (z : ℂ) : HasDerivAt (fun z : ℂ => a - 1 / 4 * z ^ 2) (-(1 / 2 * z)) z := (((hasDerivAt_pow 2 z).const_mul (1 / 4)).const_sub a).congr_deriv (by push_cast; ring)
  have e1 (z : ℂ) : iteratedDeriv 1 f z = f₁ z := by have := hd 0 z; rw [e0] at this; exact this.unique (h z).1
  have e2 (z : ℂ) : iteratedDeriv 2 f z = (a - 1 / 4 * z ^ 2) * f z := by have := hd 1 z; rw [funext e1] at this; exact this.unique (h z).2
  have e3 (z : ℂ) : iteratedDeriv 3 f z = (a - 1 / 4 * z ^ 2) * f₁ z - 1 / 2 * z * f z := by
    have := hd 2 z; rw [funext e2] at this; exact this.unique (((hq z).mul (h z).1).congr_deriv (by ring))
  refine ⟨e1, e2, e3, fun m => ?_⟩
  induction m with
  | zero =>
    intro z
    have := hd 3 z
    rw [funext e3] at this
    have hz : HasDerivAt (fun z : ℂ => 1 / 2 * z * f z) (1 / 2 * f z + 1 / 2 * z * f₁ z) z := (((hasDerivAt_id z).const_mul (1 / 2)).mul (h z).1).congr_deriv (by simp only [id]; ring)
    have k := this.unique (((hq z).mul (h z).2).sub hz)
    rw [show 0 + 4 = 3 + 1 by rfl, k, show 0 + 2 = 2 by rfl, show 0 + 1 = 1 by rfl, e2, e1, e0]; push_cast; ring
  | succ m ih =>
    intro z
    have := hd (m + 4) z
    rw [funext ih] at this
    have hz : HasDerivAt (fun z : ℂ => ((m : ℂ) + 2) / 2 * z) (((m : ℂ) + 2) / 2) z := by simpa using (hasDerivAt_id z).const_mul (((m : ℂ) + 2) / 2)
    have k := this.unique ((((hq z).mul (hd (m + 2) z)).sub (hz.mul (hd (m + 1) z))).sub ((hd m z).const_mul (((m : ℂ) + 2) * (m + 1) / 4)))
    rw [show m + 1 + 4 = m + 4 + 1 by ring, k, show m + 1 + 2 = m + 2 + 1 by ring, show m + 1 + 1 = m + 2 by ring]; push_cast; ring

theorem pcw_iteratedDeriv_zero (a : ℝ) (n : ℕ) : (iteratedDeriv (2 * n) (pcw1 a) 0 = pcwα a n ∧ iteratedDeriv (2 * n + 1) (pcw1 a) 0 = 0) ∧ iteratedDeriv (2 * n) (pcw2 a) 0 = 0 ∧ iteratedDeriv (2 * n + 1) (pcw2 a) 0 = pcwβ a n := by
  obtain ⟨h1, h2⟩ := isPCW_pcw a
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pcw_zero a
  obtain ⟨p1, p2, p3, p4⟩ := h1.iterated
  obtain ⟨q1, q2, q3, q4⟩ := h2.iterated
  have key : ∀ n : ℕ, ((iteratedDeriv (2 * n) (pcw1 a) 0 = pcwα a n ∧ iteratedDeriv (2 * n + 1) (pcw1 a) 0 = 0) ∧ iteratedDeriv (2 * n) (pcw2 a) 0 = 0 ∧ iteratedDeriv (2 * n + 1) (pcw2 a) 0 = pcwβ a n) ∧
      (iteratedDeriv (2 * (n + 1)) (pcw1 a) 0 = pcwα a (n + 1) ∧ iteratedDeriv (2 * (n + 1) + 1) (pcw1 a) 0 = 0) ∧ iteratedDeriv (2 * (n + 1)) (pcw2 a) 0 = 0 ∧ iteratedDeriv (2 * (n + 1) + 1) (pcw2 a) 0 = pcwβ a (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [mul_zero, iteratedDeriv_zero, a1]; simp [pcwα]
      · rw [mul_zero, zero_add, p1, a2]
      · rw [mul_zero, iteratedDeriv_zero, a3]
      · rw [mul_zero, zero_add, q1, a4]; simp [pcwβ]
      · rw [zero_add, mul_one, p2, a1]; simp [pcwα]
      · rw [zero_add, mul_one, p3, a2, a1]; simp
      · rw [zero_add, mul_one, q2, a3]; simp
      · rw [zero_add, mul_one, q3, a3, a4]; simp [pcwβ]
    | succ n ih =>
      obtain ⟨⟨⟨i1, i2⟩, i3, i4⟩, ⟨j1, j2⟩, j3, j4⟩ := ih
      have e1 : 2 * (n + 1 + 1) = 2 * n + 4 := by ring
      have e2 : 2 * (n + 1 + 1) + 1 = 2 * n + 1 + 4 := by ring
      have e3 : 2 * n + 2 = 2 * (n + 1) := by ring
      have e4 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by ring
      have e5 : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
      refine ⟨⟨⟨j1, j2⟩, j3, j4⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e1, p4, e3, i1, i2, j1, pcwα]; push_cast; ring
      · rw [e2, p4, e4, e5, i2, j1, j2]; ring
      · rw [e1, q4, e3, i3, i4, j3]; ring
      · rw [e2, q4, e4, e5, i4, j3, j4, pcwβ]; push_cast; ring
  exact (key n).1

/-- **DLMF 12.14.9, 12.14.10**, for all complex `z`. -/
theorem dlmf_12_14_9_10 (a : ℝ) (z : ℂ) : HasSum (fun n : ℕ => (pcwα a n : ℂ) * (z ^ (2 * n) / (2 * n)!)) (pcw1 a z) ∧ HasSum (fun n : ℕ => (pcwβ a n : ℂ) * (z ^ (2 * n + 1) / (2 * n + 1)!)) (pcw2 a z) := by
  obtain ⟨h1, h2⟩ := isPCW_pcw a
  have s1 := hasSum_of_iteratedDeriv (f := pcw1 a) (fun z => (h1 z).1.differentiableAt) (x := 0) (y := z) fun m => rfl
  have s2 := hasSum_of_iteratedDeriv (f := pcw2 a) (fun z => (h2 z).1.differentiableAt) (x := 0) (y := z) fun m => rfl
  rw [zero_add] at s1 s2
  have hk (n : ℕ) := pcw_iteratedDeriv_zero a n
  constructor
  · have inj : Function.Injective fun n : ℕ => 2 * n := fun a b h => by simpa using h
    refine ((inj.hasSum_iff fun m hm => ?_).2 s1).congr_fun fun n => ?_
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := by
        rcases Nat.even_or_odd' m with ⟨n, h | h⟩
        · exact absurd ⟨n, h.symm⟩ hm
        · exact ⟨n, h⟩
      rw [(hk n).1.2, mul_zero]
    · rw [Function.comp_apply, (hk n).1.1]; ring
  · have inj : Function.Injective fun n : ℕ => 2 * n + 1 := fun a b h => by simpa using h
    refine ((inj.hasSum_iff fun m hm => ?_).2 s2).congr_fun fun n => ?_
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := by
        rcases Nat.even_or_odd' m with ⟨n, h | h⟩
        · exact ⟨n, h⟩
        · exact absurd ⟨n, h.symm⟩ hm
      rw [(hk n).2.1, mul_zero]
    · rw [Function.comp_apply, (hk n).2.2]; ring

/-- **DLMF 12.14.8.** -/
theorem dlmf_12_14_8 (a x : ℝ) : pcfWr a x = pcfWr a 0 * (pcw1 a x).re + deriv (pcfWr a) 0 * (pcw2 a x).re := by
  rw [(dlmf_12_14_1_2 a).1, (dlmf_12_14_1_2 a).2, ← pcfW0, ← pcfW1, pcfWr, pcfWz, add_re, re_ofReal_mul, re_ofReal_mul]

/-- **DLMF 12.14.15, 12.14.16.** -/
theorem dlmf_12_14_15_16 (a z : ℂ) : (pcw1 a z = cexp (-(1 / 4 * I * z ^ 2)) * kummerM (1 / 4 - 1 / 2 * I * a) (1 / 2) (1 / 2 * I * z ^ 2) ∧
      pcw1 a z = cexp (1 / 4 * I * z ^ 2) * kummerM (1 / 4 + 1 / 2 * I * a) (1 / 2) (-(1 / 2 * I * z ^ 2))) ∧
    pcw2 a z = z * (cexp (-(1 / 4 * I * z ^ 2)) * kummerM (3 / 4 - 1 / 2 * I * a) (3 / 2) (1 / 2 * I * z ^ 2)) ∧
    pcw2 a z = z * (cexp (1 / 4 * I * z ^ 2) * kummerM (3 / 4 + 1 / 2 * I * a) (3 / 2) (-(1 / 2 * I * z ^ 2))) := by
  obtain ⟨h0, h2, -⟩ := pcwω_facts
  obtain ⟨m1, m2⟩ := pcu_mul_I (I * a) (pcwω * z)
  have s1 : (I * (pcwω * z)) ^ 2 = I * z ^ 2 := by rw [mul_pow, mul_pow, h2, I_sq]; ring
  have s2 : (pcwω * z) ^ 2 = -(I * z ^ 2) := by rw [mul_pow, h2]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [pcw1, m1, pcu1, s1]; congr 2 <;> ring
  · rw [pcw1, pcu1, s2]; congr 2 <;> ring
  · rw [pcw2, m2, pcu2, s1, show -(1 / 4 * (I * z ^ 2)) = -(1 / 4 * I * z ^ 2) by ring, show -(I * a) / 2 + 3 / 4 = 3 / 4 - 1 / 2 * I * a by ring, show 1 / 2 * (I * z ^ 2) = 1 / 2 * I * z ^ 2 by ring]
    generalize cexp _ * kummerM _ _ _ = K
    field_simp; linear_combination (-(z * K)) * I_sq
  · rw [pcw2, pcu2, s2, show -(1 / 4 * -(I * z ^ 2)) = 1 / 4 * I * z ^ 2 by ring, show I * a / 2 + 3 / 4 = 3 / 4 + 1 / 2 * I * a by ring, show 1 / 2 * -(I * z ^ 2) = -(1 / 2 * I * z ^ 2) by ring]
    field_simp

end Azurite.DLMF
