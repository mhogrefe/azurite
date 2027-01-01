/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Shared/Liouville.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
public import Azurite.Theory.Schanuel.Shared.Liouville

set_option linter.all false -- as in the upstream build

/-!
# Entire functions of polynomial growth are polynomials
-/

public section
noncomputable section

open Bornology Filter Asymptotics Polynomial

namespace Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [CompleteSpace E]

end Differentiable
