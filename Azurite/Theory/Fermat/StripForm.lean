/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Primitive
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The differentials of the Fermat curve on the strip

`docs/schneider_beta_plan.md`, F3.  With `x = sin²φ` a sheet of the Fermat curve over the doubly
slit `x`-plane is the strip `0 < Re φ < π/2`, and `x^{a−1}(1−x)^{b−1}dx = 2 sin^α φ cos^β φ dφ`
with `α = 2a − 1`, `β = 2b − 1` (principal powers).

* `Sdom`: the strip `−π/2 < Re φ < π` slit along `(−π/2, 0]` and `[π/2, π)`; open, star-convex
  about `π/4`, and `sin φ`, `cos φ` lie in the slit plane there.
* `sF α β φ = 2 sin^α φ cos^β φ`, holomorphic on `Sdom`.
* `uF α β`: the primitive along segments from `π/4`, normalized by `uF α β 0 = 0`;
  `hasDerivAt_uF`.
-/

namespace Azurite.Fermat

open Complex Set
open scoped Real

/-! ### Sine and cosine -/

theorem sin_re' (φ : ℂ) : (Complex.sin φ).re = Real.sin φ.re * Real.cosh φ.im := by
  conv_lhs => rw [Complex.sin_eq φ]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

theorem sin_im' (φ : ℂ) : (Complex.sin φ).im = Real.cos φ.re * Real.sinh φ.im := by
  conv_lhs => rw [Complex.sin_eq φ]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

theorem cos_re' (φ : ℂ) : (Complex.cos φ).re = Real.cos φ.re * Real.cosh φ.im := by
  conv_lhs => rw [Complex.cos_eq φ]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

theorem cos_im' (φ : ℂ) : (Complex.cos φ).im = -(Real.sin φ.re * Real.sinh φ.im) := by
  conv_lhs => rw [Complex.cos_eq φ]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]

theorem norm_sin_sq (φ : ℂ) :
    ‖Complex.sin φ‖ ^ 2 = Real.sin φ.re ^ 2 + Real.sinh φ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sin_re', sin_im']
  have h1 := Real.cosh_sq φ.im
  have h2 := Real.sin_sq_add_cos_sq φ.re
  nlinarith

theorem norm_cos_sq (φ : ℂ) :
    ‖Complex.cos φ‖ ^ 2 = Real.cos φ.re ^ 2 + Real.sinh φ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cos_re', cos_im']
  have h1 := Real.cosh_sq φ.im
  have h2 := Real.sin_sq_add_cos_sq φ.re
  nlinarith

/-! ### The domain -/

/-- The strip `−π/2 < Re φ < π`, slit along `(−π/2, 0]` and `[π/2, π)`. -/
def Sdom : Set ℂ :=
  {φ | -(π / 2) < φ.re ∧ φ.re < π ∧ (φ.im ≠ 0 ∨ (0 < φ.re ∧ φ.re < π / 2))}

theorem isOpen_Sdom : IsOpen Sdom := by
  have h1 : IsOpen {φ : ℂ | -(π / 2) < φ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {φ : ℂ | φ.re < π} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {φ : ℂ | φ.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have h4 : IsOpen {φ : ℂ | 0 < φ.re} := isOpen_lt continuous_const Complex.continuous_re
  have h5 : IsOpen {φ : ℂ | φ.re < π / 2} := isOpen_lt Complex.continuous_re continuous_const
  exact h1.inter (h2.inter (h3.union (h4.inter h5)))

theorem pi_div_four_mem_Sdom : ((π / 4 : ℝ) : ℂ) ∈ Sdom := by
  have := Real.pi_pos
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> simp <;> linarith

theorem starConvex_Sdom : StarConvex ℝ ((π / 4 : ℝ) : ℂ) Sdom := by
  have hπ := Real.pi_pos
  intro φ hφ a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hφ
  have hre : (a • ((π / 4 : ℝ) : ℂ) + b • φ).re = a * (π / 4) + b * φ.re := by simp
  have him : (a • ((π / 4 : ℝ) : ℂ) + b • φ).im = b * φ.im := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    nlinarith
  · rw [hre]
    nlinarith
  · rw [hre, him]
    by_cases hb0 : b = 0
    · right
      have : a = 1 := by linarith
      subst hb0
      subst this
      constructor <;> linarith
    · rcases h3 with h3 | h3
      · left
        exact mul_ne_zero hb0 h3
      · right
        constructor <;> nlinarith [h3.1, h3.2]

theorem sin_mem_slitPlane {φ : ℂ} (hφ : φ ∈ Sdom) : Complex.sin φ ∈ slitPlane := by
  obtain ⟨h1, h2, h3⟩ := hφ
  rw [mem_slitPlane_iff, sin_re', sin_im']
  by_cases h0 : 0 < φ.re
  · left
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 h2) (Real.cosh_pos _)
  · right
    push Not at h0
    have him : φ.im ≠ 0 := by
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd h3.1 (not_lt.mpr h0)
    have hc : 0 < Real.cos φ.re :=
      Real.cos_pos_of_mem_Ioo ⟨h1, by linarith [Real.pi_pos]⟩
    exact mul_ne_zero hc.ne' (by rwa [ne_eq, Real.sinh_eq_zero])

theorem cos_mem_slitPlane {φ : ℂ} (hφ : φ ∈ Sdom) : Complex.cos φ ∈ slitPlane := by
  obtain ⟨h1, h2, h3⟩ := hφ
  rw [mem_slitPlane_iff, cos_re', cos_im']
  by_cases h0 : φ.re < π / 2
  · left
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨h1, h0⟩) (Real.cosh_pos _)
  · right
    push Not at h0
    have him : φ.im ≠ 0 := by
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd h3.2 (not_lt.mpr h0)
    have hs : 0 < Real.sin φ.re :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h2
    exact neg_ne_zero.mpr (mul_ne_zero hs.ne' (by rwa [ne_eq, Real.sinh_eq_zero]))

/-! ### The integrand and its primitive -/

/-- The integrand `2 sin^α φ cos^β φ`. -/
noncomputable def sF (α β : ℝ) (φ : ℂ) : ℂ :=
  2 * Complex.sin φ ^ (α : ℂ) * Complex.cos φ ^ (β : ℂ)

theorem differentiableOn_sF (α β : ℝ) : DifferentiableOn ℂ (sF α β) Sdom := by
  intro φ hφ
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold sF
  exact ((differentiableAt_const _).mul
    (Complex.differentiable_sin.differentiableAt.cpow (differentiableAt_const _)
      (sin_mem_slitPlane hφ))).mul
    (Complex.differentiable_cos.differentiableAt.cpow (differentiableAt_const _)
      (cos_mem_slitPlane hφ))

theorem norm_sF (α β : ℝ) (φ : ℂ) :
    ‖sF α β φ‖ = 2 * ‖Complex.sin φ‖ ^ α * ‖Complex.cos φ‖ ^ β := by
  simp [sF, Complex.norm_cpow_real]

/-- The primitive of `sF α β` along segments from `π/4`, normalized at `0`. -/
noncomputable def uF (α β : ℝ) (φ : ℂ) : ℂ :=
  segInt (sF α β) ((π / 4 : ℝ) : ℂ) φ - segInt (sF α β) ((π / 4 : ℝ) : ℂ) 0

theorem uF_zero (α β : ℝ) : uF α β 0 = 0 := by simp [uF]

theorem hasDerivAt_uF (α β : ℝ) {φ : ℂ} (hφ : φ ∈ Sdom) :
    HasDerivAt (uF α β) (sF α β φ) φ :=
  (hasDerivAt_segInt isOpen_Sdom starConvex_Sdom (differentiableOn_sF α β) hφ).sub_const _

end Azurite.Fermat
