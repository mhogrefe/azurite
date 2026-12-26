/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Circuit/Metric.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Basic

set_option linter.all false -- as in the upstream build

/-!
# Metric wire spaces

`IsometricGates X` expresses the compatibility of the metric with monoidal operations.
`Nice X` is an additional orthogonality property.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) [∀ A, MetricSpace (X A)] [Wires X]

class IsometricGates : Prop where
  dist_run {A B} (g : A ⇝ B) (x y : X A) : dist (run g x) (run g y) = dist x y
  dist_pack_right {A B} (x y : X A) (z : X B) : dist (x ⊠ z) (y ⊠ z) = dist x y

export IsometricGates (dist_run dist_pack_right)
attribute [simp] dist_run dist_pack_right

class Nice : Prop where
  sq_pack {A B} (x y : X A) (x' y' : X B) :
    dist (x ⊠ x') (y ⊠ y') ^ 2 = dist x y ^ 2 + dist x' y' ^ 2

export Nice (sq_pack)

/-- Saturation property: swapping out a subsystem with an independent
reference copy tests closeness to being a product with that reference. -/
class Saturated : Prop where
  split {A B} (x : X (A ◇ B)) (y : X B) :
    ∃ z : X A, dist x (z ⊠ y) ≤
      dist (x ⊠ y) (run (assocG ⨟ (idG ⨷ swapG) ⨟ invG assocG) (x ⊠ y))

variable {X} [IsometricGates X] {A B : R}

@[simp] theorem dist_pack_left (z : X A) (x y : X B) :
    dist (z ⊠ x) (z ⊠ y) = dist x y := by
  rw [← dist_run swapG, run_swap, run_swap, dist_pack_right]

theorem dist_pack_le (x y : X A) (x' y' : X B) :
    dist (x ⊠ x') (y ⊠ y') ≤ dist x y + dist x' y' :=
  (dist_triangle _ (y ⊠ x') _).trans_eq (by simp)

theorem isometry_run (g : A ⇝ B) : Isometry (run g : X A → X B) :=
  Isometry.of_dist_eq (dist_run g)

theorem isometry_pack_left (z : X A) : Isometry (fun x : X B => z ⊠ x) :=
  Isometry.of_dist_eq (dist_pack_left z)

theorem isometry_pack_right (z : X B) : Isometry (fun x : X A => x ⊠ z) :=
  Isometry.of_dist_eq (fun x y => dist_pack_right x y _)

@[fun_prop] theorem continuous_run (g : A ⇝ B) :
    Continuous (run g : X A → X B) :=
  (isometry_run g).continuous

@[fun_prop] theorem continuous_pack :
    Continuous (fun p : X A × X B => p.1 ⊠ p.2) := by
  suffices LipschitzWith 2 (fun p : X A × X B => p.1 ⊠ p.2) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro p q
  apply (dist_pack_le _ _ _ _).trans
  rw [NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
