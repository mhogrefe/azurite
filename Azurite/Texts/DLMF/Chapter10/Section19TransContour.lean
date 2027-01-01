/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransBounds
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Deforming the Sommerfeld contour (transition region)

For an entire `f`, the part `0 → πi → ∞ + πi` of the contour of 10.9.18 may be replaced by any
polygon from `0` that rejoins `ℑt = π` at a point `X + πi` with `X ≥ 0`: both finite parts equal
`g(X + πi) − g(0)` for a primitive `g` of `f` (`Differentiable.isExactOn_univ`), and the tails
beyond `X + πi` coincide. `deform_neg`: the steepest ray to `2e^{iψ}`, then vertical to
`ℑt = π`; `deform_pos`: the ray to `v₁ + πi/2`, horizontal to `U + πi/2`, vertical to `U + πi`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **Segment integrals by a primitive**: `∫_α^β f(p + ud) d du = g(p + βd) − g(p + αd)`. -/
theorem integral_segment_primitive {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : ∀ z, HasDerivAt g (f z) z) (p d : ℂ) (α β : ℝ) :
    ∫ u in α..β, f (p + u * d) * d = g (p + β * d) - g (p + α * d) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => g (p + u * d)) (f (p + u * d) * d) u := fun u => by
    refine ((hg (p + u * d)).comp u
      ((((hasDerivAt_id u).ofReal_comp).mul_const d).const_add p)).congr_deriv ?_
    simp
  have hc : Continuous fun u : ℝ => f (p + u * d) * d :=
    (hf.comp (by fun_prop)).mul continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)

/-- The finite part of 10.9.18's path, `0 → πi → X + πi`, by a primitive. -/
theorem sommerfeld_finite {f g : ℂ → ℂ} (hf : Continuous f) (hg : ∀ z, HasDerivAt g (f z) z)
    (X : ℝ) :
    I * (∫ y in (0 : ℝ)..π, f (y * I)) + ∫ u in (0 : ℝ)..X, f (u + π * I) =
      g (X + π * I) - g 0 := by
  have h1 := integral_segment_primitive hf hg 0 I 0 π
  have h2 := integral_segment_primitive hf hg (π * I) 1 0 X
  have e1 : I * (∫ y in (0 : ℝ)..π, f (y * I)) = ∫ u in (0 : ℝ)..π, f (0 + u * I) * I := by
    rw [intervalIntegral.integral_mul_const, mul_comm]; simp
  have e2 : ∫ u in (0 : ℝ)..X, f (u + π * I) = ∫ u in (0 : ℝ)..X, f (π * I + u * 1) * 1 :=
    intervalIntegral.integral_congr fun u _ => by simp only [mul_one]; rw [add_comm]
  rw [e1, e2, h1, h2]
  simp only [zero_add, ofReal_zero, zero_mul, mul_one, add_zero]
  rw [add_comm (π * I : ℂ)]
  ring

/-- **The deformation for `φ ≤ 0`**: ray `0 → 2e^{iψ}`, vertical to `2cos ψ + πi`, tail. -/
theorem deform_neg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ψ : ℝ) (hv : 0 ≤ Real.cos ψ)
    (hint : IntegrableOn (fun u : ℝ => f (u + π * I)) (Ioi 0)) :
    I * (∫ y in (0 : ℝ)..π, f (y * I)) + ∫ u in Ioi (0 : ℝ), f (u + π * I) =
      (∫ u in (0 : ℝ)..2, f (u * cexp (ψ * I)) * cexp (ψ * I)) +
        (∫ y in (2 * Real.sin ψ)..π, f ((2 * Real.cos ψ : ℝ) + y * I) * I) +
          ∫ u in Ioi (2 * Real.cos ψ), f (u + π * I) := by
  obtain ⟨g, hg⟩ := hf.isExactOn_univ
  have hg' : ∀ z, HasDerivAt g (f z) z := fun z => hg z (mem_univ z)
  have hX : (0 : ℝ) ≤ 2 * Real.cos ψ := by linarith
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hX))
  rw [← hsplit, ← add_assoc, sommerfeld_finite hf.continuous hg']
  congr 1
  have h1 := integral_segment_primitive hf.continuous hg' 0 (cexp (ψ * I)) 0 2
  have h2 := integral_segment_primitive hf.continuous hg' ((2 * Real.cos ψ : ℝ) : ℂ) I
    (2 * Real.sin ψ) π
  have e1 : ∫ u in (0 : ℝ)..2, f (u * cexp (ψ * I)) * cexp (ψ * I) =
      ∫ u in (0 : ℝ)..2, f (0 + u * cexp (ψ * I)) * cexp (ψ * I) :=
    intervalIntegral.integral_congr fun u _ => by simp
  rw [e1, h1, h2]
  simp only [zero_add, ofReal_zero, zero_mul]
  have hP : ((2 : ℝ) : ℂ) * cexp (ψ * I) = ((2 * Real.cos ψ : ℝ) : ℂ) + ((2 * Real.sin ψ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; push_cast; ring
  push_cast at hP ⊢
  rw [hP]
  ring

/-- **The deformation for `φ ≥ 0`**: ray `0 → v₁ + πi/2` (`v₁ = (π/2)cot ψ`), horizontal to
`U + πi/2`, vertical to `U + πi`, tail. -/
theorem deform_pos {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ψ : ℝ} (hψ : 0 < Real.sin ψ) {U : ℝ}
    (hU : 0 ≤ U) (hint : IntegrableOn (fun u : ℝ => f (u + π * I)) (Ioi 0)) :
    I * (∫ y in (0 : ℝ)..π, f (y * I)) + ∫ u in Ioi (0 : ℝ), f (u + π * I) =
      (∫ u in (0 : ℝ)..(π / 2 / Real.sin ψ), f (u * cexp (ψ * I)) * cexp (ψ * I)) +
        (∫ v in (π / 2 * Real.cos ψ / Real.sin ψ)..U, f (v + (π / 2 : ℝ) * I) * 1) +
          (∫ y in (π / 2)..π, f (U + y * I) * I) + ∫ u in Ioi U, f (u + π * I) := by
  obtain ⟨g, hg⟩ := hf.isExactOn_univ
  have hg' : ∀ z, HasDerivAt g (f z) z := fun z => hg z (mem_univ z)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hU))
  rw [← hsplit, ← add_assoc, sommerfeld_finite hf.continuous hg']
  congr 1
  have h1 := integral_segment_primitive hf.continuous hg' 0 (cexp (ψ * I)) 0 (π / 2 / Real.sin ψ)
  have h2 := integral_segment_primitive hf.continuous hg' (((π / 2 : ℝ) : ℂ) * I) 1
    (π / 2 * Real.cos ψ / Real.sin ψ) U
  have h3 := integral_segment_primitive hf.continuous hg' (U : ℂ) I (π / 2) π
  have e1 : ∫ u in (0 : ℝ)..(π / 2 / Real.sin ψ), f (u * cexp (ψ * I)) * cexp (ψ * I) =
      ∫ u in (0 : ℝ)..(π / 2 / Real.sin ψ), f (0 + u * cexp (ψ * I)) * cexp (ψ * I) :=
    intervalIntegral.integral_congr fun u _ => by simp
  have e2 : ∫ v in (π / 2 * Real.cos ψ / Real.sin ψ)..U, f (v + (π / 2 : ℝ) * I) * 1 =
      ∫ v in (π / 2 * Real.cos ψ / Real.sin ψ)..U, f (((π / 2 : ℝ) : ℂ) * I + v * 1) * 1 :=
    intervalIntegral.integral_congr fun v _ => by simp only [mul_one]; rw [add_comm]
  rw [e1, e2, h1, h2, h3]
  simp only [zero_add, ofReal_zero, zero_mul, mul_one]
  have hP : ((π / 2 / Real.sin ψ : ℝ) : ℂ) * cexp (ψ * I) =
      ((π / 2 : ℝ) : ℂ) * I + ((π / 2 * Real.cos ψ / Real.sin ψ : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have : Complex.sin (ψ : ℂ) ≠ 0 := by rw [← ofReal_sin]; exact_mod_cast hψ.ne'
    push_cast; field_simp; ring
  rw [hP]
  push_cast
  ring

end Azurite.DLMF
