/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/MomentPacking/Bound.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.MomentPacking.Evaluation
public import Azurite.Theory.Schanuel.Schanuel.DiskDiagram.Bandwidth
public import Azurite.Theory.Schanuel.Schanuel.ArithmeticPlane.Displacements
public import Azurite.Theory.Schanuel.Schanuel.Specialization.Relabeling
public import Azurite.Theory.Schanuel.Schanuel.Growth.PushPull

set_option linter.all false -- as in the upstream build

/-!
# Packing bound for arithmetic moment states

`PackingBound` rules out a simultaneous strict length inequality at every sample point. It
compares each state restricted to the arithmetic plane with its evaluation at zero, assuming
the transported states are related at the center.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Growth Growth.LimitState Filter Places PolyAction ArithmeticPlane Kummer DiskDiagram
open scoped Matrix Alphabet

class PackingBound : Prop where
  clash [StateSpace.Facts] {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {K : IntermediateField ℚ ℂ} {y z : Option I → K} {U : Ultrafilter ℕ}
      (P : ApproxData J y z U) (d : ℕ) {R : DiagramScale ι (Mon J d)}
      (ht : Tendsto R.k R.U U)
      (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)
      {b : ℕ → ℕ} (B : Bandwidth R b) (S : Center R)
      (σ : Mon J d → ι → Arch)
      (mem : ∀ v, ∀ᶠ i in R.U, σ v i ∈ P.packet (R.k i) (samplePoints J d v))
      (s : Mon J d → ι → ℤ_[2]ˣ)
      (x : (B.wire (Mon (Option I) d)).States id)
      (band : ∀ v, Band 0 1 (x v))
      (rel : S.Related (B.wire (Mon (Option I) d)) (fun v => relabel
        (fun i => (Specialization.returning _ (momentTransport d (χ (σ v i)) (s v i)
          (P.b (R.k i) (σ v i)))).toEquiv) (x v)))
      (gap : ∀ v,
        let y := forward (fun i =>
          ⇑(ComplexDigits.iAct (b (R.k i)) (momentMap d (P.p (R.k i) : ℤ) (P.W (R.k i)))ᵀ)) 1 (x v)
        length y < Fintype.card (Mon J d) *
          length (forward (fun i => ⇑(ComplexDigits.iAct (b (R.k i)) (evalColumn d 0)ᵀ)) 1 y)) :
    False

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking
