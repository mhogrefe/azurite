/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel

@[expose] public section

/-!
# Schanuel's conjecture

`Azurite.schanuel`: for complex numbers `z₁, …, zₙ` that are linearly independent over `ℚ`, the field
`ℚ(z₁, …, zₙ, e^{z₁}, …, e^{zₙ})` has transcendence degree at least `n` over `ℚ`.

The proof was found in 2026 by an OpenAI model and formalized in the OpenAI mathematics repository
(<https://github.com/openai/math>, family 382).  Its import closure, as trimmed, changed and ported to
Lean 4.36 in OpenAIproofs (<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7; 1052 files), is
vendored unchanged, up to import paths and a linter option, in `Azurite/Theory/Schanuel/`; its conclusion is
`OAI.NumberTheory.Transcendence.schanuel`.  The Lean kernel checks the proof; the manuscripts had not
been reviewed by mathematicians when it was vendored (2026-12-25).
-/

namespace Azurite

open IntermediateField

/-- **Schanuel's conjecture.** -/
theorem schanuel (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) :
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  OAI.NumberTheory.Transcendence.schanuel n z h

end Azurite
