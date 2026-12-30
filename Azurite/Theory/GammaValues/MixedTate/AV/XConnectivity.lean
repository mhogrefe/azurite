/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/XConnectivity.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.MixedTate.AV.XExponential
public import Azurite.Theory.GammaValues.Geo.An.ConnectivitySpec

set_option linter.all false -- as in the upstream build

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.AGp

theorem FibreConnectivity.assemblyStep [Analytic.Connectivity] : FibreConnectivity :=
  fun X _ => Analytic.Connectivity.connected X

end OAI.NumberTheory.ZetaValues.AGp
