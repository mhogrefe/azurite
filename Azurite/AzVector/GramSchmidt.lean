/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzVector.Dot
public import Azurite.AzVector.Operations
public import Azurite.AzVector.Parse
public import Azurite.AzRat.Instances
public import Azurite.AzRat.ParsableElement
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
# Gram–Schmidt orthogonalization of a list of `AzVector`s

A computable Gram–Schmidt over a field `R` (intended `R = AzRat`, an ordered
field). Given a list of vectors `v₁, …, v_k`, it returns `w₁, …, w_k` where each
`wᵢ = vᵢ − ∑_{j<i} (vᵢ · wⱼ)/‖wⱼ‖² · wⱼ` — the projections onto the already
orthogonalized `wⱼ` subtracted off. The vectors are processed left to right with
a `List.foldl` accumulating the running orthogonal family.

Over an ordered field with linearly independent input, the output is a list of
linearly independent, pairwise orthogonal vectors (the computational counterpart
of BPR Proposition 4.41).
-/

namespace Azurite

variable {R : Type*} [Field R] {n : Nat}

/-- **Gram–Schmidt orthogonalization** of a list of `AzVector`s over a field.
Each input vector `v` is replaced by `v − ∑ⱼ (v · wⱼ)/‖wⱼ‖² · wⱼ`, the sum over
the already-orthogonalized vectors `wⱼ` accumulated so far. -/
def AzVector.gramSchmidt (vs : List (AzVector R n)) : List (AzVector R n) :=
  vs.foldl
    (fun acc v => acc ++ [acc.foldl (fun u w => u - ((v.dot w / w.normSq : R) • w)) v])
    []

end Azurite
