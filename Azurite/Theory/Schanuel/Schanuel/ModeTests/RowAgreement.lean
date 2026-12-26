/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ModeTests/RowAgreement.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ModeTests.HeightBounds
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Selection
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Volume

set_option linter.all false -- as in the upstream build

/-! # Packet matching criterion on arithmetic rows (§K5)

This is an input for the arithmetic compiler. It suffices to arrange a
coupling tested just on certain prescribed row probes (not on arbitrary
positive-primitive expressions that may vary after seeing samples).
The compiler is responsible for showing *which* distance comparisons
this licenses; selection is responsible for setting up the matching in
the first place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Calibration Filter

variable {p : Plan}

/-- Samples agree on prescribed row tests satisfying the validity
and cost bounds. Agreement is up to an error decaying relative to
the dimension allowance d. -/
def Matched (f : SelectedScales p) : Prop :=
  ∀ (X : ℕ → ℕ → Type) [∀ n b, Fintype (X n b)] (r : ∀ n b, RowTest (X n b))
    (d e c : ℕ → ℕ → ℝ),
    p.Fits d → p.Budget e → p.Cheap c →
    (∀ᶠ n in p.U, ∀ᶠ b in cloud, (r n b).Valid (p.μ n) (d n b) (e n b) (c n b)) →
    ∀ᶠ i in f.V, ∀ s s', ∀ᶠ b in cloud,
      |((r (f.n i) b).eval (f.σ i s b)).total ⟨_, f.price i s b, .east⟩ -
       ((r (f.n i) b).eval (f.σ i s' b)).total ⟨_, f.price i s' b, .east⟩|
       ≤ d (f.n i) b / p.h (f.n i)^4

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
