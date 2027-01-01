/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/SL2.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option linter.all false -- as in the upstream build

section

/-! # Coordinates on SL₂(ℝ)

Public definitions for expanding arcs and related dynamics. See SL2 for theorems.
Matrices act on the left on columns. `geo` uses time base 2.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Matrix

abbrev G := SpecialLinearGroup (Fin 2) ℝ

/-- ℝ² realized by ℂ. -/
def act (g : G) : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
  toFun z := ⟨g 0 0 * z.re + g 0 1 * z.im, g 1 0 * z.re + g 1 1 * z.im⟩
  map_add' := by intros; apply Complex.ext <;> simp <;> ring
  map_smul' := by intros; apply Complex.ext <;> simp <;> ring
}

def stretch (g : G) : ℝ := ‖act g‖

open scoped Matrix.Norms.Elementwise in
/-- The elementwise (max) ambient distance on G. -/
scoped instance : MetricSpace G :=
  inferInstanceAs <| MetricSpace (Subtype _)

end OAI.NumberTheory.Transcendence.SL2
end
end

end

/-! # Coordinates on SL₂(ℝ)

See `SL2Defs` for conventions. Cartan and Iwasawa decompositions; estimates.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Filter Function Set Topology Matrix
open scoped Matrix.Norms.Elementwise Real

variable (g h : G) (t s r : ℝ)

protected lemma mul_apply (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

variable (z : ℂ)

lemma re_act : (act g z).re = g 0 0 * z.re + g 0 1 * z.im := rfl
lemma im_act : (act g z).im = g 1 0 * z.re + g 1 1 * z.im := rfl

lemma act_mul : act (g*h) = (act g).comp (act h) := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;>
    simp only [ContinuousLinearMap.comp_apply, re_act, im_act, SL2.mul_apply] <;> ring

lemma act_mul_apply : act (g*h) z = act g (act h z) := by rw [act_mul]; rfl

@[simp] lemma act_one : act 1 = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;> simp [re_act, im_act]

@[simp] lemma act_inv_act : act g⁻¹ (act g z) = z := by simp [← act_mul_apply]

@[simp] lemma act_act_inv : act g (act g⁻¹ z) = z := by simp [← act_mul_apply]

end OAI.NumberTheory.Transcendence.SL2
