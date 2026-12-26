/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/ActionLaws.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Phase
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Center
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Lattice

set_option linter.all false -- as in the upstream build

/-!
# Span and origin laws for gate actions

The two basic laws of the action packaged as a mixin, for use together
with `LatticeAction` and `Anchor`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}
open LatticeAction

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]

section

variable {X} [LatticeAction X] {o : ∀ a, X a}

lemma OriginLaw.tight_self (ho : OriginLaw X o) (d : A ⇝ A)
    (h : Tight w.U w.temp d.mat) : run d (o A) = o A :=
  eq_of_le_of_vol (ho.tight d h) (vol_run _ _).symm.le

lemma OriginLaw.phaseInvariant (ho : OriginLaw X o) (A : ThermalReg w) : PhaseInvariant (o A) :=
  fun _ h => ho.tight_self _ (.unitary _ _ (phase_rot _ _ h))

lemma OriginLaw.perm (ho : OriginLaw X o) (e : ∀ i, A i ≃ B i) :
    run (MatrixIso.perm (Y := B) e) (o A) = o B := by
  apply le_antisymm
  · exact ho.tight _ (.of_norm_le (fun i => (w.temp_pos i).le)
      (.of_forall fun _ => Equiv.norm_pmat_le _))
  · rw [← le_run (invG (MatrixIso.perm (X := A) (Y := B) e)), run_inv]
    exact ho.tight _ (.of_norm_le (fun i => (w.temp_pos i).le)
      (.of_forall fun _ => Equiv.norm_pmat_le _))

lemma card_eq (d : A ⇝ B) (i) : Fintype.card (A i) = Fintype.card (B i) :=
  Matrix.square_of_invertible _ _ (d.backward i) (d.forward i)

lemma OriginLaw.of_tight (ho : OriginLaw X o) (d : A ⇝ B)
    (h : Tight w.U w.temp d.mat) : run d (o A) = o B :=
  eq_of_le_of_vol (ho.tight d h) (by
    rw [vol_run, ← ho.perm (A := A) (fun i => Fintype.equivOfCardEq (d.card_eq i)), vol_run])

end

variable [∀ a, MetricSpace (X a)] [Anchor X]

class Gallery : Prop where
  span : SpanLaw X
  origin : OriginLaw X basePt

variable [Gallery X]

section
variable {X}

lemma run_congr (d e : A ⇝ B)
    (h : ∀ᶠ i in w.U, d.mat i = e.mat i) (x : X A) :
    run d x = run e x :=
  Gallery.span.congr _ _ h _

end

variable [LatticeAction X]

lemma run_base_of_tight (d : A ⇝ B)
    (h : Tight w.U w.temp d.mat) :
    run d (basePt A) = (basePt B : X B) :=
  Gallery.origin.of_tight d h

lemma run_perm_base (e : ∀ i, A i ≃ B i) :
    run (perm (X := A) e) (basePt A) = (basePt B : X B) :=
  Gallery.origin.perm e

lemma run_unitary_base (M : Mats A.toFrame A) (h) :
    run (unitary A M h) (basePt A) = (basePt A : X A) :=
  run_base_of_tight X _ (.unitary _ _ h)

lemma phaseInvariant_base (A : ThermalReg w) : PhaseInvariant (basePt A : X A) :=
  Gallery.origin.phaseInvariant A

lemma strip_base (d : A ⇝ B) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / w.temp i))
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.back i‖ ≤ Real.exp ((r + ε) / w.temp i)) :
    Strip (run d (basePt A)) (basePt B : X B) r := by
  refine ⟨Gallery.origin d r h, ?_⟩
  rw [← le_run (invG d), run_shift, run_inv]
  exact Gallery.origin (invG d) r k
