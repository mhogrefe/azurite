/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/RCost/TaylorSplit.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Taylor.Basic
public import Azurite.Theory.Schanuel.Curves.Cover.FrameDefs
public import Azurite.Theory.Schanuel.Curves.Cover.Splitting

set_option linter.all false -- as in the upstream build

/-!
# Taylor expansion of a splitting and trace identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open scoped Polynomial
open PowerSeries

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

def fiberTaylor (p : A.Fiber σ z) : A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1, by change A.taylor p.1 A.t = _; rw [A.taylor_t, p.2]⟩

namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
include h

variable [Nontrivial R]

theorem taylor : A.IsSplitting (fun i => fiberTaylor (x i)) := by
  classical
  have hz : IsUnit (L.d.eval₂ (C.comp σ) (C z + X)) := by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, ← RingHom.comp_assoc]
    simpa using h.good
  let b := (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz, isUnit_iff_constantCoeff, RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  ext i j
  exact A.constantCoeff_taylor _ _

end IsSplitting

end Cover
end OAI.NumberTheory.Transcendence.Curves
