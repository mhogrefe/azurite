/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/FilterAverage.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.Filter.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.Germ.Basic

set_option linter.all false -- as in the upstream build

/-! # Averaging along a filter

Given a proper filter, construct "averaging" linear maps on all families
of vectors (finite-dimensional target space), commuting with all linear
maps and picking out the eventual value on eventually constant families.
This is algebraic only. Useful to solve systems of linear equations for
vectors in possibly infinitely many different finite-dimensional spaces:
if for each finite set of constraints we have some solution on those,
averaging over the finite sets gives a simultaneous solution.
-/

open Filter

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {ι : Type*} (F : Filter ι) [NeBot F] (K : Type*) [Field K]

private theorem exists_scalarAverage :
    ∃ A : (ι → K) →ₗ[K] K, ∀ (f : ι → K) (c : K), (∀ᶠ i in F, f i = c) → A f = c := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := Germ F K))
  let π : (ι → K) →ₗ[K] Germ F K := ⟨⟨fun f => ↑f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨L.comp π, fun f c h => ?_⟩
  have : π f = c • 1 := by
    exact Germ.coe_eq (g := fun _ => c • 1) |>.mpr <| by simpa [EventuallyEq] using h
  rw [LinearMap.comp_apply, this, map_smul, hL, smul_eq_mul, mul_one]

private def scalarAverage := (exists_scalarAverage F K).choose

variable {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

private theorem exists_average (f : ι → V) :
    ∃ v, ∀ φ : V →ₗ[K] K, φ v = scalarAverage F K (fun i => φ (f i)) := by
  let test : Module.Dual K V →ₗ[K] (ι → K) :=
    ⟨⟨fun φ i => φ (f i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact ⟨(Module.evalEquiv K V).symm ((scalarAverage F K).comp test),
    fun φ => Module.apply_evalEquiv_symm_apply ..⟩

private theorem dual_ext {v w : V} (h : ∀ φ : V →ₗ[K] K, φ v = φ w) : v = w :=
  (Module.evalEquiv K V).injective <| LinearMap.ext h

public section

/-- Algebraic averaging along a proper filter, natural in finite-dimensional vector spaces.
For an improper filter, any family would have every possible eventual value; we do not
define that case. -/
def filterAverage : (ι → V) →ₗ[K] V where
  toFun f := (exists_average F K f).choose
  map_add' f g := by
    apply dual_ext K
    intro φ
    rw [map_add, (exists_average ..).choose_spec, (exists_average ..).choose_spec,
      (exists_average ..).choose_spec, ← map_add]
    exact congrArg _ (funext fun i => map_add φ (f i) (g i))
  map_smul' c f := by
    apply dual_ext K
    intro φ
    rw [RingHom.id_apply, map_smul, (exists_average ..).choose_spec,
      (exists_average ..).choose_spec, ← map_smul]
    exact congrArg _ (funext fun i => map_smul φ c (f i))

theorem filterAverage_eq {f : ι → V} {v : V} (h : ∀ᶠ i in F, f i = v) :
    filterAverage F K f = v :=
  dual_ext K fun φ =>
    ((exists_average F K f).choose_spec φ).trans
      ((exists_scalarAverage F K).choose_spec _ _ (h.mono fun _ => congrArg φ))

end

end OAI.NumberTheory.Transcendence
