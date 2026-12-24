/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# DLMF §10.41(ii): Debye's polynomials `U_k(p)`, `V_k(p)`

Defined by DLMF's recurrence 10.41.9:
`U_{k+1}(p) = ½p²(1 − p²)U_k′(p) + ⅛∫₀^p (1 − 5t²)U_k(t) dt`,
`V_{k+1}(p) = U_{k+1}(p) − ½p(1 − p²)U_k(p) − p²(1 − p²)U_k′(p)`, `U_0 = V_0 = 1`.
Each `U_k` is `C^∞` (`contDiff_debyeU`), vanishes at `0` for `k ≥ 1` (`debyeU_zero_at`), and
satisfies the differentiated recurrence `U_{k+1}′ = ½(p²(1 − p²)U_k′)′ + ⅛(1 − 5p²)U_k`
(`deriv_debyeU_succ`), the form used by the Liouville–Green expansions (2.8.13). The first terms
10.41.10–10.41.11 are `dlmf_10_41_10`, `dlmf_10_41_11`.

These are needed early, for Debye's expansions 10.19.3–10.19.7.
-/

open Set intervalIntegral
open scoped Real ContDiff

namespace Azurite.DLMF

/-- **DLMF 10.41.9** (first line): Debye's polynomials `U_k(p)`. -/
noncomputable def debyeU : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun p => 1 / 2 * p ^ 2 * (1 - p ^ 2) * deriv (debyeU k) p +
      1 / 8 * ∫ t in (0 : ℝ)..p, (1 - 5 * t ^ 2) * debyeU k t

/-- **DLMF 10.41.9** (second line): Debye's polynomials `V_k(p)`. -/
noncomputable def debyeV : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun p => debyeU (k + 1) p - 1 / 2 * p * (1 - p ^ 2) * debyeU k p -
      p ^ 2 * (1 - p ^ 2) * deriv (debyeU k) p

theorem debyeU_zero : debyeU 0 = fun _ => 1 := rfl

/-- `p ↦ ∫₀^p g` has derivative `g` for continuous `g`. -/
theorem hasDerivAt_integral_zero {g : ℝ → ℝ} (hg : Continuous g) (p : ℝ) :
    HasDerivAt (fun p => ∫ t in (0 : ℝ)..p, g t) (g p) p :=
  integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _)
    hg.continuousAt

theorem contDiff_integral_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => ∫ t in (0 : ℝ)..p, g t := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun p => (hasDerivAt_integral_zero hg.continuous p).differentiableAt, ?_⟩
  have : deriv (fun p => ∫ t in (0 : ℝ)..p, g t) = g :=
    funext fun p => (hasDerivAt_integral_zero hg.continuous p).deriv
  rw [this]; exact hg

/-- Every `U_k` is `C^∞`. -/
theorem contDiff_debyeU (k : ℕ) : ContDiff ℝ ∞ (debyeU k) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    have hd : ContDiff ℝ ∞ (deriv (debyeU k)) := (contDiff_infty_iff_deriv.1 ih).2
    have hg : ContDiff ℝ ∞ fun t : ℝ => (1 - 5 * t ^ 2) * debyeU k t := by
      exact (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).mul ih
    have hi := contDiff_integral_zero hg
    have hp : ContDiff ℝ ∞ fun p : ℝ => 1 / 2 * p ^ 2 * (1 - p ^ 2) :=
      (contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_const.sub (contDiff_id.pow 2))
    exact (hp.mul hd).add (contDiff_const.mul hi)

theorem differentiable_debyeU (k : ℕ) : Differentiable ℝ (debyeU k) :=
  (contDiff_debyeU k).differentiable (by simp)

theorem contDiff_deriv_debyeU (k : ℕ) : ContDiff ℝ ∞ (deriv (debyeU k)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_debyeU k)).2

/-- `U_k(0) = 0` for `k ≥ 1`. -/
theorem debyeU_zero_at (k : ℕ) : debyeU (k + 1) 0 = 0 := by
  simp [debyeU]

/-- The differentiated recurrence: `U_{k+1}′ = ½(p²(1 − p²)U_k′)′ + ⅛(1 − 5p²)U_k`. -/
theorem hasDerivAt_debyeU_succ (k : ℕ) (p : ℝ) :
    HasDerivAt (debyeU (k + 1))
      (1 / 2 * deriv (fun q => q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) p +
        1 / 8 * ((1 - 5 * p ^ 2) * debyeU k p)) p := by
  have hd : Differentiable ℝ (fun q => q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) :=
    ((differentiable_id.pow 2).mul ((differentiable_const _).sub (differentiable_id.pow 2))).mul
      ((contDiff_deriv_debyeU k).differentiable (by simp))
  have hc : Continuous fun t => (1 - 5 * t ^ 2) * debyeU k t :=
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).mul
      (contDiff_debyeU k).continuous
  have h := ((hd p).hasDerivAt.const_mul (1 / 2)).add
    ((hasDerivAt_integral_zero hc p).const_mul (1 / 8))
  convert h using 1
  funext q
  simp only [debyeU, Pi.add_apply]
  ring

theorem deriv_debyeU_succ (k : ℕ) (p : ℝ) :
    deriv (debyeU (k + 1)) p =
      1 / 2 * deriv (fun q => q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) p +
        1 / 8 * ((1 - 5 * p ^ 2) * debyeU k p) :=
  (hasDerivAt_debyeU_succ k p).deriv

/-- Integral of `g` from an antiderivative `G` (`G′ = g`, `g` continuous). -/
theorem integral_zero_eq_of_hasDerivAt {G g : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (g t) t)
    (hg : Continuous g) (p : ℝ) : ∫ t in (0 : ℝ)..p, g t = G p - G 0 :=
  integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hg.intervalIntegrable _ _)

theorem debyeU_one : debyeU 1 = fun p => (3 * p - 5 * p ^ 3) / 24 := by
  funext p
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - 5 / 3 * t ^ 3) ((1 - 5 * t ^ 2) * 1) t := by
    intro t
    have := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (5 / 3))
    convert this using 1
    · funext y; simp only [Pi.sub_apply, id]
    · norm_num; ring
  simp only [debyeU, deriv_const, mul_zero, zero_add]
  rw [integral_zero_eq_of_hasDerivAt hG (by fun_prop)]
  ring

theorem deriv_debyeU_one (p : ℝ) : deriv (debyeU 1) p = (3 - 15 * p ^ 2) / 24 := by
  rw [debyeU_one]
  have := ((hasDerivAt_id p).const_mul 3 |>.sub ((hasDerivAt_pow 3 p).const_mul 5)).div_const 24
  convert this.deriv using 1
  · congr 1
  · norm_num; ring

theorem debyeU_two : debyeU 2 = fun p => (81 * p ^ 2 - 462 * p ^ 4 + 385 * p ^ 6) / 1152 := by
  funext p
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (3 / 2 * t ^ 2 - 5 * t ^ 4 + 25 / 6 * t ^ 6) / 24)
      ((1 - 5 * t ^ 2) * debyeU 1 t) t := by
    intro t
    have := (((hasDerivAt_pow 2 t).const_mul (3 / 2)).sub ((hasDerivAt_pow 4 t).const_mul 5)
      |>.add ((hasDerivAt_pow 6 t).const_mul (25 / 6))).div_const 24
    rw [debyeU_one]
    convert this using 1
    norm_num; ring
  have hc : Continuous fun t => (1 - 5 * t ^ 2) * debyeU 1 t := by rw [debyeU_one]; fun_prop
  simp only [debyeU.eq_2 1]
  rw [deriv_debyeU_one, integral_zero_eq_of_hasDerivAt hG hc]
  ring

theorem deriv_debyeU_two (p : ℝ) :
    deriv (debyeU 2) p = (162 * p - 1848 * p ^ 3 + 2310 * p ^ 5) / 1152 := by
  rw [debyeU_two]
  have := ((((hasDerivAt_pow 2 p).const_mul 81).sub ((hasDerivAt_pow 4 p).const_mul 462)).add
    ((hasDerivAt_pow 6 p).const_mul 385)).div_const 1152
  convert this.deriv using 1
  norm_num; ring

theorem debyeU_three : debyeU 3 = fun p =>
    (30375 * p ^ 3 - 369603 * p ^ 5 + 765765 * p ^ 7 - 425425 * p ^ 9) / 414720 := by
  funext p
  have hG : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (27 * t ^ 3 - 867 / 5 * t ^ 5 + 385 * t ^ 7 - 1925 / 9 * t ^ 9) / 1152)
      ((1 - 5 * t ^ 2) * debyeU 2 t) t := by
    intro t
    have := ((((hasDerivAt_pow 3 t).const_mul 27).sub ((hasDerivAt_pow 5 t).const_mul (867 / 5))
      |>.add ((hasDerivAt_pow 7 t).const_mul 385)).sub
        ((hasDerivAt_pow 9 t).const_mul (1925 / 9))).div_const 1152
    rw [debyeU_two]
    convert this using 1
    norm_num; ring
  have hc : Continuous fun t => (1 - 5 * t ^ 2) * debyeU 2 t := by rw [debyeU_two]; fun_prop
  simp only [debyeU.eq_2 2]
  rw [deriv_debyeU_two, integral_zero_eq_of_hasDerivAt hG hc]
  ring

/-- **DLMF 10.41.10**. -/
theorem dlmf_10_41_10 (p : ℝ) :
    debyeU 0 p = 1 ∧ debyeU 1 p = (3 * p - 5 * p ^ 3) / 24 ∧
      debyeU 2 p = (81 * p ^ 2 - 462 * p ^ 4 + 385 * p ^ 6) / 1152 ∧
      debyeU 3 p = (30375 * p ^ 3 - 369603 * p ^ 5 + 765765 * p ^ 7 - 425425 * p ^ 9) / 414720 :=
  ⟨rfl, by rw [debyeU_one], by rw [debyeU_two], by rw [debyeU_three]⟩

/-- **DLMF 10.41.11**. -/
theorem dlmf_10_41_11 (p : ℝ) :
    debyeV 0 p = 1 ∧ debyeV 1 p = (-9 * p + 7 * p ^ 3) / 24 ∧
      debyeV 2 p = (-135 * p ^ 2 + 594 * p ^ 4 - 455 * p ^ 6) / 1152 ∧
      debyeV 3 p =
        (-42525 * p ^ 3 + 451737 * p ^ 5 - 883575 * p ^ 7 + 475475 * p ^ 9) / 414720 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [debyeV, debyeU_zero, deriv_const]; rw [debyeU_one]; ring
  · simp only [debyeV]; rw [deriv_debyeU_one, debyeU_two, debyeU_one]; ring
  · simp only [debyeV]; rw [deriv_debyeU_two, debyeU_three, debyeU_two]; ring

end Azurite.DLMF
