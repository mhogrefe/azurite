/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Drift.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ActionLaws
public import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.Moments

set_option linter.all false -- as in the upstream build

/-!
# Exact and upper bounds for the drift
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

/-- Exact distance formula for phase-invariant states under diagonals. -/
def DiagonalLaw (X : ThermalReg w → Type*) [Wiring X] [∀ a, MetricSpace (X a)] : Prop :=
  ∀ {A : ThermalReg w} {x : X A}, PhaseInvariant x →
    ∀ {s} (h : Admissible w.U A.toFrame s),
      (∃ C : ℝ, ∀ᶠ i in w.U, 𝔼 j, (s i j)^4 ≤ C) →
      Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 (dist x (run (dial A h) x)^2))

lemma invG_dial (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s) :
    invG (A := A) (B := A) (dial A h : A ⇝ A) = dial A h.neg :=
  ext rfl

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]

section

variable {X} {x : X A}

omit [∀ a, MetricSpace (X a)] [∀ a, Priced (X a)] in
lemma PhaseInvariant.hinges (hx : PhaseInvariant x) (sp : SpanLaw X)
    {s} (h : Admissible w.U A.toFrame s) :
    HingeLaw w.U s (ShiftedLattice.call x (run (dial A h) x)) ∧
      HingeLaw w.U (-s) (ShiftedLattice.call (run (dial A h) x) x) := by
  refine ⟨⟨hx.call_of_span sp (fun _ => LatticeAction.vol_run ..) h, h.bdd⟩, ?_⟩
  rw [← LatticeAction.call_run (invG (A := A) (B := A) (dial A h : A ⇝ A)), run_inv, invG_dial]
  exact ⟨hx.call_of_span sp (fun _ => LatticeAction.vol_run ..) h.neg, h.neg.bdd⟩

lemma PhaseInvariant.dist_sq_le_of_span (hx : PhaseInvariant x) (sp : SpanLaw X)
    {s} (h : Admissible w.U A.toFrame s)
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x (run (dial A h) x)^2 ≤ C :=
  (hx.hinges sp h).1.dist_sq_le (hx.hinges sp h).2 b

end

variable [Anchor X] [Gallery X]

lemma dialLaw : DiagonalLaw X := fun hx _ h =>
  (hx.hinges Gallery.span h).1.tendsto_dist_sq (hx.hinges Gallery.span h).2

lemma dialLaw_core [IsometricGates X] [∀ a, CAT.Space (X a)] : DiagonalLaw (CoreState X) := by
  intro A x hx s h
  have hx' : PhaseInvariant x.val := fun _ _ => congrArg CoreState.val (hx _ _)
  exact dialLaw X hx' h

variable {X}

lemma PhaseInvariant.dist_sq_le {x : X A} (hx : PhaseInvariant x) {s} (h : Admissible w.U A.toFrame s)
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x (run (dial A h) x)^2 ≤ C :=
  hx.dist_sq_le_of_span Gallery.span h b
