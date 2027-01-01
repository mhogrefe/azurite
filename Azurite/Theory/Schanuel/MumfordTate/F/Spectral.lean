/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MumfordTate/F/Spectral.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.all false -- as in the upstream build

/-!
# Spectral lemmas for F

Multiplicity bounds that generate a rank gap. Polynomial slot calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix Module Polynomial

variable {K L r : Type*} [Field K] [Field L] [DecidableEq r] [Fintype r]

/-! ## Slot polynomials

We use `T × Fin s → K` as the measurement space consisting of `s`
copies of `T → K`. A point in it is interpreted as a polynomial of
degree less than `s`. We develop the coordinate change around a scalar
`α` and the Taylor formula at a matrix, as needed for spectral
projections. -/

variable {T : Type*} {s : ℕ}

variable [Fintype T]

/-! ## Some linear algebra and scalar extension -/

section
variable {n m u : Type*} [Fintype n] [Fintype m] [Fintype u]

lemma exists_range (S : Submodule K (m → K)) (h : finrank K S ≤ Fintype.card n) :
    ∃ A : Matrix m n K, A.mulVecLin.range = S := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (finrank K S)) ≤ Fintype.card n by simpa using h)
  let f := LinearMap.funLeft K K e
  have hf : Function.Surjective f := e.injective.surjective_comp_right
  let g := (finBasis K S).equivFun.symm
  classical
  refine ⟨LinearMap.toMatrix' (S.subtype ∘ₗ g.toLinearMap ∘ₗ f), ?_⟩
  change LinearMap.range (toLin' _) = _
  rw [toLin'_toMatrix', LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (show Function.Surjective (g.toLinearMap ∘ₗ f) from g.surjective.comp hf)]
  simp

end

end OAI.NumberTheory.Transcendence.MumfordTate.F
