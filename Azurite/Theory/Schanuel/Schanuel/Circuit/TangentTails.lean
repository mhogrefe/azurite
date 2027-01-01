/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Circuit/TangentTails.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.TailLimit
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.TailBounds
public import Azurite.Theory.Schanuel.Schanuel.StateLimit

set_option linter.all false -- as in the upstream build

/-!
# Tails in tangent wire spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Filter
open scoped Topology

section

variable {ι : Type*} (U : Ultrafilter ι) {R : Type*} [GateSystem R]
    (X : ι → R → Type*) [∀ i A, MetricSpace (X i A)] [∀ i, Wires (X i)]
    [∀ i, IsometricGates (X i)] [∀ i A, Space (X i A)] [∀ i A, Tail (X i A)]
    [∀ i, MassTail (X i)]
    (o : ∀ A i, X i A) [Pointed U X o]

instance : MassTail (Tangent U X o) where
  tailNorm_run g a b s := tendsto_nhds_unique
    ((a.lim_rep.run g).tailNorm (b.lim_rep.run g) s)
    (by simpa only [tailNorm_run] using a.lim_rep.tailNorm b.lim_rep s)
  tailNorm_pack_right a b c s := tendsto_nhds_unique
    ((a.lim_rep.pack c.lim_rep).tailNorm (b.lim_rep.pack c.lim_rep) s)
    (by simpa only [tailNorm_pack_right] using a.lim_rep.tailNorm b.lim_rep s)

end

namespace StateLimit
open Presentation
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) [E.Buffered] {A : ThermalReg w}

@[simp] lemma tailNorm_pure (x y : E A) (s : ℝ) : tailNorm (pure E x) (pure E y) s = tailNorm x y s :=
  tendsto_nhds_unique ((lim_pure E x).tailNorm (lim_pure E y) s) tendsto_const_nhds

end StateLimit

end OAI.NumberTheory.Transcendence.Schanuel
