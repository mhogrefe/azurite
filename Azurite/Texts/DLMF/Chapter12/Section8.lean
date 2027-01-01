/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section7

@[expose] public section

/-!
# DLMF §12.8: Recurrence relations and derivatives

Every formula holds for all complex `a`, `z`.

* 12.8.2, 12.8.3 are `pcfU_raise`, `pcfU_lower` (§12.5), 12.8.1 is `pcfU_three_term` (§12.7). For `V` the same method: `½zV(a, z) ± V′(a, z)` solves
  12.2.2 with `a ± 1`, and the values at `0` agree (`pcfV_raise`, `pcfV_lower`).
* For `Ū(a, x) = Γ(½ − a)V(a, x)` (12.2.21) the formulas 12.8.1–12.8.4 hold wherever the functions in them are defined (`dlmf_12_8_i_Ubar`): `Ū(a + 1, x)` is
  undefined at `a = −½`, `Ū(a, x)` at `a = ½`.
* 12.8.9–12.8.12 by induction on `m` from the first-order relations (DLMF differentiates integral representations, which restricts `a`).
-/

open Complex Set
open scoped Real

namespace Azurite.DLMF

/-! ### (i) Recurrence relations -/

/-- **DLMF 12.8.1**: `zU(a, z) − U(a − 1, z) + (a + ½)U(a + 1, z) = 0`. -/
theorem dlmf_12_8_1 (a z : ℂ) : z * pcfU a z - pcfU (a - 1) z + (a + 1 / 2) * pcfU (a + 1) z = 0 := pcfU_three_term a z

/-- **DLMF 12.8.2**: `U′(a, z) + ½zU(a, z) + (a + ½)U(a + 1, z) = 0`. -/
theorem dlmf_12_8_2 (a z : ℂ) : deriv (pcfU a) z + 1 / 2 * z * pcfU a z + (a + 1 / 2) * pcfU (a + 1) z = 0 := by
  rw [deriv_pcfU]; linear_combination pcfU_raise a z

/-- **DLMF 12.8.3**: `U′(a, z) − ½zU(a, z) + U(a − 1, z) = 0`. -/
theorem dlmf_12_8_3 (a z : ℂ) : deriv (pcfU a) z - 1 / 2 * z * pcfU a z + pcfU (a - 1) z = 0 := by
  rw [deriv_pcfU]; linear_combination pcfU_lower a z

/-- **DLMF 12.8.4**: `2U′(a, z) + U(a − 1, z) + (a + ½)U(a + 1, z) = 0`. -/
theorem dlmf_12_8_4 (a z : ℂ) : 2 * deriv (pcfU a) z + pcfU (a - 1) z + (a + 1 / 2) * pcfU (a + 1) z = 0 := by
  linear_combination dlmf_12_8_2 a z + dlmf_12_8_3 a z

/-- `w′ + σ½zw`, `σ = ±1`, solves 12.2.2 with `a + σ`. -/
theorem IsPCFOn.shift {a : ℂ} {w w₁ : ℂ → ℂ} (h : IsPCFOn univ a w w₁) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    IsPCFOn univ (a + σ) (fun z => w₁ z + σ * (z / 2 * w z)) (fun z => (1 / 4 * z ^ 2 + a) * w z + σ * (1 / 2 * w z + z / 2 * w₁ z)) := fun z _ => by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := h z (mem_univ z)
  have hz : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have hq : HasDerivAt (fun z : ℂ => 1 / 4 * z ^ 2 + a) (z / 2) z := ((hasDerivAt_quarter_sq z).add_const a).congr_deriv (by ring)
  exact ⟨(h2.add ((hz.mul h1).const_mul σ)).congr_deriv (by ring),
    ((hq.mul h1).add (((h1.const_mul (1 / 2)).add (hz.mul h2)).const_mul σ)).congr_deriv (by linear_combination (-(z / 2 * w z)) * hs)⟩

/-- **DLMF 12.8.7**: `V′(a, z) + ½zV(a, z) = V(a + 1, z)`. -/
theorem pcfV_raise (a z : ℂ) : pcfVD a z + z / 2 * pcfV a z = pcfV (a + 1) z := by
  have h := (isPCFOn_pcfV a).shift (Or.inl rfl)
  obtain ⟨-, u0, u1⟩ := pcf_values a
  obtain ⟨-, v0, v1⟩ := pcf_values (a + 1)
  have e := h.ext (isPCFOn_pcfV (a + 1)) ?_ ?_ z
  · linear_combination e
  · rw [u0, u1, v0, pcfV1, pcfV0, pcfV0, show (a + 1) / 2 + 1 / 4 = a / 2 + 3 / 4 by ring, show 3 / 4 - (a + 1) / 2 = 1 / 4 - a / 2 by ring,
      show 1 / 4 + (a + 1) / 2 = 3 / 4 + a / 2 by ring]; ring
  · have g1 := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 4 - (a + 1) / 2)
    have g2 := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 4 + a / 2)
    rw [show 1 / 4 - (a + 1) / 2 + 1 = 3 / 4 - a / 2 by ring] at g1
    rw [show 1 / 4 + a / 2 + 1 = 3 / 4 + (a + 1) / 2 by ring] at g2
    have hp : (2 : ℂ) ^ ((a + 1) / 2 + 3 / 4) = 2 * 2 ^ (a / 2 + 1 / 4) := by
      rw [show (a + 1) / 2 + 3 / 4 = a / 2 + 1 / 4 + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one, mul_comm]
    rw [u0, u1, v1, pcfV1, pcfV1, pcfV0, div_eq_mul_inv _ (_ * Gamma (1 / 4 + a / 2)), mul_inv, g2, hp, div_eq_mul_inv _ (_ * Gamma (3 / 4 + (a + 1) / 2)), mul_inv,
      ← inv_pow (Gamma (1 / 4 - (a + 1) / 2)), g1]
    ring

/-- **DLMF 12.8.6**: `V′(a, z) − ½zV(a, z) = (a − ½)V(a − 1, z)`. -/
theorem pcfV_lower (a z : ℂ) : pcfVD a z - z / 2 * pcfV a z = (a - 1 / 2) * pcfV (a - 1) z := by
  have h := (isPCFOn_pcfV a).shift (Or.inr rfl)
  rw [← sub_eq_add_neg] at h
  obtain ⟨-, u0, u1⟩ := pcf_values a
  obtain ⟨-, v0, v1⟩ := pcf_values (a - 1)
  have e := pcf_comb_eq h (isPCFOn_pcfV (a - 1)) (isPCFOn_pcfV (a - 1)) (A := 1) (B := a - 1 / 2) (C := 0) ?_ ?_ z
  · linear_combination e
  · have g1 := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 4 - a / 2)
    have g2 := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 4 + (a - 1) / 2)
    rw [show 1 / 4 - a / 2 + 1 = 3 / 4 - (a - 1) / 2 by ring] at g1
    rw [show 1 / 4 + (a - 1) / 2 + 1 = 3 / 4 + a / 2 by ring] at g2
    have hp : (2 : ℂ) ^ (a / 2 + 3 / 4) = 2 * 2 ^ ((a - 1) / 2 + 1 / 4) := by
      rw [show a / 2 + 3 / 4 = (a - 1) / 2 + 1 / 4 + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one, mul_comm]
    rw [u0, u1, v0, pcfV1, pcfV0, pcfV0, div_eq_mul_inv _ (_ * Gamma (3 / 4 + a / 2)), mul_inv, ← inv_pow (Gamma (1 / 4 - a / 2)), g1, hp,
      div_eq_mul_inv _ (_ * Gamma (1 / 4 + (a - 1) / 2)), mul_inv, g2]
    ring
  · rw [u0, u1, v1, pcfV1, pcfV0, pcfV1, show (a - 1) / 2 + 3 / 4 = a / 2 + 1 / 4 by ring, show 1 / 4 - (a - 1) / 2 = 3 / 4 - a / 2 by ring,
      show 3 / 4 + (a - 1) / 2 = 1 / 4 + a / 2 by ring]; ring

/-- **DLMF 12.8.5**: `zV(a, z) − V(a + 1, z) + (a − ½)V(a − 1, z) = 0`. -/
theorem dlmf_12_8_5 (a z : ℂ) : z * pcfV a z - pcfV (a + 1) z + (a - 1 / 2) * pcfV (a - 1) z = 0 := by
  linear_combination pcfV_raise a z - pcfV_lower a z

/-- **DLMF 12.8.6**: `V′(a, z) − ½zV(a, z) − (a − ½)V(a − 1, z) = 0`. -/
theorem dlmf_12_8_6 (a z : ℂ) : deriv (pcfV a) z - 1 / 2 * z * pcfV a z - (a - 1 / 2) * pcfV (a - 1) z = 0 := by
  rw [deriv_pcfV]; linear_combination pcfV_lower a z

/-- **DLMF 12.8.7**: `V′(a, z) + ½zV(a, z) − V(a + 1, z) = 0`. -/
theorem dlmf_12_8_7 (a z : ℂ) : deriv (pcfV a) z + 1 / 2 * z * pcfV a z - pcfV (a + 1) z = 0 := by
  rw [deriv_pcfV]; linear_combination pcfV_raise a z

/-- **DLMF 12.8.8**: `2V′(a, z) − V(a + 1, z) − (a − ½)V(a − 1, z) = 0`. -/
theorem dlmf_12_8_8 (a z : ℂ) : 2 * deriv (pcfV a) z - pcfV (a + 1) z - (a - 1 / 2) * pcfV (a - 1) z = 0 := by
  linear_combination dlmf_12_8_6 a z + dlmf_12_8_7 a z

/-! ### `Ū(a, x)` -/

/-- 12.8.6, 12.8.7 for real `a`, `x`. -/
theorem pcfVr_shift (a x : ℝ) : pcfVDr a x - x / 2 * pcfVr a x = (a - 1 / 2) * pcfVr (a - 1) x ∧ pcfVDr a x + x / 2 * pcfVr a x = pcfVr (a + 1) x := by
  have hD : pcfVD a x = pcfVDr a x := by
    have h1 := (isPCFOn_pcfV a x (mem_univ _)).1.comp_ofReal
    have h2 := (hasDerivAt_pcf_real a x).2.1.ofReal_comp
    exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (pcf_ofReal a y).2))
  have h1 := pcfV_lower a x
  have h2 := pcfV_raise a x
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl, hD, (pcf_ofReal _ x).2, (pcf_ofReal _ x).2] at h1
  rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl, hD, (pcf_ofReal _ x).2, (pcf_ofReal _ x).2] at h2
  exact ⟨ofReal_injective (by push_cast; exact h1), ofReal_injective (by push_cast; exact h2)⟩

/-- 12.8.3 for `Ū`, `a ≠ ½`. -/
theorem pcfUbar_lower {a : ℝ} (ha : a ≠ 1 / 2) (x : ℝ) : deriv (pcfUbar a) x - 1 / 2 * x * pcfUbar a x + pcfUbar (a - 1) x = 0 := by
  have hG : Real.Gamma (1 / 2 - (a - 1)) = (1 / 2 - a) * Real.Gamma (1 / 2 - a) := by
    rw [show 1 / 2 - (a - 1) = 1 / 2 - a + 1 by ring, Real.Gamma_add_one (sub_ne_zero.2 ha.symm)]
  rw [(hasDerivAt_pcfUbar a x).1.deriv, pcfUbarD, pcfUbar, pcfUbar, hG]
  linear_combination Real.Gamma (1 / 2 - a) * (pcfVr_shift a x).1

/-- 12.8.2 for `Ū`, `a ≠ −½`. -/
theorem pcfUbar_raise {a : ℝ} (ha : a ≠ -(1 / 2)) (x : ℝ) : deriv (pcfUbar a) x + 1 / 2 * x * pcfUbar a x + (a + 1 / 2) * pcfUbar (a + 1) x = 0 := by
  have hG : Real.Gamma (1 / 2 - a) = (1 / 2 - (a + 1)) * Real.Gamma (1 / 2 - (a + 1)) := by
    rw [← Real.Gamma_add_one (fun h => ha (by linarith)), show 1 / 2 - (a + 1) + 1 = 1 / 2 - a by ring]
  rw [(hasDerivAt_pcfUbar a x).1.deriv, pcfUbarD, pcfUbar, pcfUbar]
  linear_combination Real.Gamma (1 / 2 - a) * (pcfVr_shift a x).2 + pcfVr (a + 1) x * hG

/-- "12.8.1–12.8.4 are also satisfied by `Ū(a, x)`": 12.8.1 and 12.8.4 for `a ≠ ±½`, 12.8.2 for `a ≠ −½`, 12.8.3 for `a ≠ ½`. -/
theorem dlmf_12_8_i_Ubar (a x : ℝ) :
    (a ≠ 1 / 2 → a ≠ -(1 / 2) → x * pcfUbar a x - pcfUbar (a - 1) x + (a + 1 / 2) * pcfUbar (a + 1) x = 0) ∧
    (a ≠ -(1 / 2) → deriv (pcfUbar a) x + 1 / 2 * x * pcfUbar a x + (a + 1 / 2) * pcfUbar (a + 1) x = 0) ∧
    (a ≠ 1 / 2 → deriv (pcfUbar a) x - 1 / 2 * x * pcfUbar a x + pcfUbar (a - 1) x = 0) ∧
    (a ≠ 1 / 2 → a ≠ -(1 / 2) → 2 * deriv (pcfUbar a) x + pcfUbar (a - 1) x + (a + 1 / 2) * pcfUbar (a + 1) x = 0) :=
  ⟨fun h1 h2 => by linear_combination pcfUbar_raise h2 x - pcfUbar_lower h1 x, fun h2 => pcfUbar_raise h2 x, fun h1 => pcfUbar_lower h1 x,
    fun h1 h2 => by linear_combination pcfUbar_raise h2 x + pcfUbar_lower h1 x⟩

/-! ### (ii) Derivatives -/

/-- If `Fₘ′ = cₘFₘ₊₁` then `F₀⁽ᵐ⁾ = c₀⋯cₘ₋₁Fₘ`. -/
theorem iteratedDeriv_eq_of_step {F : ℕ → ℂ → ℂ} {c C : ℕ → ℂ} (h : ∀ m z, HasDerivAt (F m) (c m * F (m + 1) z) z) (h0 : C 0 = 1)
    (hC : ∀ m, C (m + 1) = C m * c m) (m : ℕ) (z : ℂ) : iteratedDeriv m (F 0) z = C m * F m z := by
  induction m generalizing z with
  | zero => rw [iteratedDeriv_zero, h0, one_mul]
  | succ m ih => rw [iteratedDeriv_succ, funext ih, ((h m z).const_mul (C m)).deriv, hC, mul_assoc]

/-- **DLMF 12.8.9**: `dᵐ/dzᵐ(e^{¼z²}U(a, z)) = (−1)ᵐ(½ + a)ₘe^{¼z²}U(a + m, z)`. -/
theorem dlmf_12_8_9 (m : ℕ) (a z : ℂ) : iteratedDeriv m (fun z => cexp (1 / 4 * z ^ 2) * pcfU a z) z =
    (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a) * (cexp (1 / 4 * z ^ 2) * pcfU (a + m) z) := by
  have h := iteratedDeriv_eq_of_step (F := fun m z => cexp (1 / 4 * z ^ 2) * pcfU (a + m) z) (c := fun m => -(1 / 2 + a + m))
    (C := fun m => (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a)) (fun m z => ?_) (by simp) (fun m => by rw [ascPochhammer_succ_eval]; ring) m z
  · simpa using h
  · refine ((hasDerivAt_exp_quarter_pos z).mul (isPCFOn_pcfU (a + m) z (mem_univ z)).1).congr_deriv ?_
    rw [show a + ((m + 1 : ℕ) : ℂ) = a + m + 1 by push_cast; ring]
    linear_combination cexp (1 / 4 * z ^ 2) * pcfU_raise (a + m) z

/-- **DLMF 12.8.10**: `dᵐ/dzᵐ(e^{−¼z²}U(a, z)) = (−1)ᵐe^{−¼z²}U(a − m, z)`. -/
theorem dlmf_12_8_10 (m : ℕ) (a z : ℂ) : iteratedDeriv m (fun z => cexp (-(1 / 4 * z ^ 2)) * pcfU a z) z =
    (-1) ^ m * (cexp (-(1 / 4 * z ^ 2)) * pcfU (a - m) z) := by
  have h := iteratedDeriv_eq_of_step (F := fun m z => cexp (-(1 / 4 * z ^ 2)) * pcfU (a - m) z) (c := fun _ => -1)
    (C := fun m => (-1) ^ m) (fun m z => ?_) (by simp) (fun m => pow_succ _ _) m z
  · simpa using h
  · refine ((hasDerivAt_exp_quarter z).mul (isPCFOn_pcfU (a - m) z (mem_univ z)).1).congr_deriv ?_
    rw [show a - ((m + 1 : ℕ) : ℂ) = a - m - 1 by push_cast; ring]
    linear_combination cexp (-(1 / 4 * z ^ 2)) * pcfU_lower (a - m) z

/-- **DLMF 12.8.11**: `dᵐ/dzᵐ(e^{¼z²}V(a, z)) = e^{¼z²}V(a + m, z)`. -/
theorem dlmf_12_8_11 (m : ℕ) (a z : ℂ) : iteratedDeriv m (fun z => cexp (1 / 4 * z ^ 2) * pcfV a z) z = cexp (1 / 4 * z ^ 2) * pcfV (a + m) z := by
  have h := iteratedDeriv_eq_of_step (F := fun m z => cexp (1 / 4 * z ^ 2) * pcfV (a + m) z) (c := fun _ => 1)
    (C := fun _ => 1) (fun m z => ?_) rfl (fun m => (mul_one _).symm) m z
  · simpa using h
  · refine ((hasDerivAt_exp_quarter_pos z).mul (isPCFOn_pcfV (a + m) z (mem_univ z)).1).congr_deriv ?_
    rw [show a + ((m + 1 : ℕ) : ℂ) = a + m + 1 by push_cast; ring]
    linear_combination cexp (1 / 4 * z ^ 2) * pcfV_raise (a + m) z

/-- **DLMF 12.8.12**: `dᵐ/dzᵐ(e^{−¼z²}V(a, z)) = (−1)ᵐ(½ − a)ₘe^{−¼z²}V(a − m, z)`. -/
theorem dlmf_12_8_12 (m : ℕ) (a z : ℂ) : iteratedDeriv m (fun z => cexp (-(1 / 4 * z ^ 2)) * pcfV a z) z =
    (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a) * (cexp (-(1 / 4 * z ^ 2)) * pcfV (a - m) z) := by
  have h := iteratedDeriv_eq_of_step (F := fun m z => cexp (-(1 / 4 * z ^ 2)) * pcfV (a - m) z) (c := fun m => -(1 / 2 - a + m))
    (C := fun m => (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a)) (fun m z => ?_) (by simp) (fun m => by rw [ascPochhammer_succ_eval]; ring) m z
  · simpa using h
  · refine ((hasDerivAt_exp_quarter z).mul (isPCFOn_pcfV (a - m) z (mem_univ z)).1).congr_deriv ?_
    rw [show a - ((m + 1 : ℕ) : ℂ) = a - m - 1 by push_cast; ring]
    linear_combination cexp (-(1 / 4 * z ^ 2)) * pcfV_lower (a - m) z

end Azurite.DLMF
