/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/RCost/TracePoly.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Cover.FrameDefs
public import Mathlib.RingTheory.Trace.Defs

set_option linter.all false -- as in the upstream build

/-!
# Trace of sections on a finite cover

Trace on `A` of an integral element is a polynomial (integrality over k[X]).
With a frame, this is immediate from coordinates. Here we record API using that argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

/-- Trace as polynomial; only canonical on integral elements. -/
def tracePoly : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (Algebra.trace L.R A).restrictScalars k

namespace Frame

variable {A} {ι : Type} (F : A.Frame ι)

include F

theorem trace_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) : Algebra.trace L.R A u ∈ L.Bdd n := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace F.toBasis]
  apply (L.Bdd n).sum_mem
  intro i _
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using F.mem_W_iff.mp (mul_mem_W hu (F.mem_W i)) i

theorem algebraMap_tracePoly {u : A} (hu : u ∈ A.reg) :
    algebraMap k[X] L.R (A.tracePoly u) = Algebra.trace L.R A u := by
  obtain ⟨_, hn⟩ := F.mem_reg_iff_exists_mem_W.mp hu
  exact L.algebraMap_poly (F.trace_mem hn)

theorem tracePoly_degree {u : A} {n : ℤ} (hu : u ∈ A.W n) (h : A.tracePoly u ≠ 0) :
    ((A.tracePoly u).natDegree : ℤ) ≤ n :=
  L.poly_degree (F.trace_mem hu) h

variable {R : Type*} [CommRing R] {σ : k →+* R}

theorem eval₂_tracePoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ (p L.t) = p (Algebra.trace L.R A u) := by
  rw [← L.sol_poly, F.algebraMap_tracePoly hu]

end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
