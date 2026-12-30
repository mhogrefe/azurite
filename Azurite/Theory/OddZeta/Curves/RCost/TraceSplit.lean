/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/RCost/TraceSplit.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.RCost.TracePoly
public import Azurite.Theory.OddZeta.Curves.Cover.Splitting

set_option linter.all false -- as in the upstream build

/-!
# Trace-polynomial identities over split fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ZetaValues.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]

theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp

variable {K : Type} [Field K] {M : Line K} {B : Cover M} {τ : k →+* K}

theorem Change.tracePoly (e : Change τ A B) (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) : B.tracePoly (e u) = (A.tracePoly u).map τ := by
  change M.poly (Algebra.trace M.R B (e u)) = _
  rw [e.trace, ← F.algebraMap_tracePoly hu, e.line.hom_poly, M.poly_algebraMap]

/-- Trace vs all frame elements separates regular sections. -/
theorem Frame.zero_of_tracePoly (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (h : ∀ i, A.tracePoly (u * F i) = 0) :
    u = 0 := by
  apply (A.traceDual F.toBasis).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply, ← (A.dual F.toBasis).symm.trace,
    ← F.algebraMap_tracePoly (A.reg.mul_mem hu (F.mem_reg i)), h, map_zero]

end Cover
end OAI.NumberTheory.ZetaValues.Curves
