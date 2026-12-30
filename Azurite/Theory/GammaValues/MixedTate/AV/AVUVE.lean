/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/AVUVE.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.MixedTate.AV.ExtExp

set_option linter.all false -- as in the upstream build

/-!
# Vector extensions of abelian varieties

Intermediate node. See `UVE` for more general theory.
-/

public section
open AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.AGp

class AVUVETheory : Prop where
  exists_balanced {k : Type} [Field k] {A : AGp (Sp k)}
      (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ E : A.VecExt, E.Universal ∧ E.total.Balanced s

end OAI.NumberTheory.ZetaValues.AGp
