/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Weighted.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.MixedTate.Elliptic.Upper

set_option linter.all false -- as in the upstream build

/-!
# Weight-normalized elliptic functions

`weierX`, `weierY` are ℘ and its derivative normalized with powers
of 2πi, so they admit the arithmetic Lambert series expansions.

Interface with modular q-expansions, joint holomorphicity.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane CongruenceSubgroup PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod

def weierX (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).weierstrassP t / ω ^ 2

def weierY (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).derivWeierstrassP t / ω ^ 3

/-- Analytic input. -/
class Weighted : Prop where
  analytic_X {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierX (ofComplex p.1) p.2) ((τ : ℂ), t)
  analytic_Y {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierY (ofComplex p.1) p.2) ((τ : ℂ), t)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
