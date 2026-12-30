/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/Scheme/GenerationStep.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Curves.Scheme.Paths
public import Azurite.Theory.OddZeta.Curves.Scheme.ComponentSpec
public import Azurite.Theory.GammaValues.Geo.An.ConnectivitySpec
import Azurite.Theory.GammaValues.Curves.Scheme.Generation
import Azurite.Theory.OddZeta.Curves.PathTopology
import Azurite.Theory.GammaValues.Geo.An.Smooth

set_option linter.all false -- as in the upstream build

/-! # Curve path generation: assembly -/

namespace OAI.NumberTheory.ZetaValues.Curves
open AlgebraicGeometry Analytic

public theorem CurvePathGeneration.assemblyStep [CurveComponents] [Connectivity] :
    CurvePathGeneration :=
  curvePathGeneration
    (fun f _ => f.hom.isLocalHomeomorph_an f.over)
    (fun X _ => CManifold.lpc (X.π.An _))
    (fun X _ => Connectivity.dense_rat X _)

end OAI.NumberTheory.ZetaValues.Curves
