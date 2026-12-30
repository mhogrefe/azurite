/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Peak/Path.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.Peak.Defs
public import Azurite.Theory.OddZeta.Curves.Integrals.Frame

set_option linter.all false -- as in the upstream build

/-!
# Peak path presentations

Assembly target: for every set of primes, the systems of a peak datum
are path-generated over some finite extension.
-/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.Exponential

open Curves Drive

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Peak K ι} {V : Vertex K ι}

class PeakPath : Prop where
  lambda {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Peak K ι} {V : Vertex K ι} :
    P.IsLambda V → ∀ S, PotentialPathGenerated (V.sys S)
  letter {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Peak K ι} {V : Vertex K ι} :
    P.IsLetter V → ∀ S, PotentialPathGenerated (V.sys S)

variable [PeakPath]

lemma Peak.IsLambda.potential (h : P.IsLambda V) (S) :
    PotentialPathGenerated (V.sys S) :=
  PeakPath.lambda h S

lemma Peak.IsLetter.potential (h : P.IsLetter V) (S) :
    PotentialPathGenerated (V.sys S) :=
  PeakPath.letter h S

end OAI.NumberTheory.ZetaValues.Exponential
