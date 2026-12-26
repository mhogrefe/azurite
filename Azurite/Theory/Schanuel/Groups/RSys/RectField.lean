/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Groups/RSys/RectField.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Matrix.PEquiv
public import Azurite.Theory.Schanuel.MatrixApprox.Factor
public import Azurite.Theory.Schanuel.Groups.RSys.Matrix
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Azurite.Theory.Schanuel.Groups.Affine.Defs

set_option linter.all false -- as in the upstream build

/-!
# More matrix linear algebra

Pivots, reindexing, and duality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox

variable {l m n p R K : Type*} [CommRing R] [Field K]

variable [Fintype m] [Fintype n]

open Module (finrank)

/-! ## Dot-product annihilator -/

/-- Annihilator via the dot product, i.e. coordinate description of
`Submodule.dualAnnihilator`. -/
def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)

lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl

section
variable {S T : Submodule R (n → R)}

lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _

lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)

lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl

end

lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp,
    add_comm, finrank_add_finrank_dotPerp]

end OAI.NumberTheory.Transcendence.Groups
