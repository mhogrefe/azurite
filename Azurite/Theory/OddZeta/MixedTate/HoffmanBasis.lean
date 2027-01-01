/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Proofs.HoffmanBasis

set_option linter.all false -- as in the upstream build

/-! # The Hoffman basis and its free generators -/

public section

local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace OAI.NumberTheory.ZetaValues.MixedTate

theorem Hoffman.algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent ℚ̄ (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) :=
  Hoffman.PiOddIndependent.assembled

theorem Hoffman.hoffman_basis : Hoffman.HoffmanBasisOver ℚ ∧ Hoffman.HoffmanBasisOver ℚ̄ :=
  Hoffman.HoffmanBasis.assembled

theorem Hoffman.hoffman_basis_rat : Hoffman.HoffmanBasisOver ℚ :=
  Hoffman.hoffman_basis.1

theorem Hoffman.hoffman_basis_alg : Hoffman.HoffmanBasisOver ℚ̄ :=
  Hoffman.hoffman_basis.2

theorem Hoffman.free_generators :
    Hoffman.FreeGeneratorsOver ℚ ∧ Hoffman.FreeGeneratorsOver ℚ̄ :=
  OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.FreeGenerators.assembled

theorem Hoffman.free_generators_rat : Hoffman.FreeGeneratorsOver ℚ :=
  Hoffman.free_generators.1

theorem Hoffman.free_generators_alg : Hoffman.FreeGeneratorsOver ℚ̄ :=
  Hoffman.free_generators.2

end OAI.NumberTheory.ZetaValues.MixedTate
