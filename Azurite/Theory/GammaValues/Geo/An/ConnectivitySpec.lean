/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/An/ConnectivitySpec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Geo.An.Basic
public import Azurite.Theory.GammaValues.Geo.Point.RatPt
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

set_option linter.all false -- as in the upstream build

/-!
# Connectivity comparison — assembly interface
-/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.Analytic

class Connectivity : Prop where
  connected {S : Scheme.{0}} (X : SFT S) [GeometricallyConnected X.π] (s : S.pt ℂ) :
    ConnectedSpace (X.pt s)
  preconn_iff {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ) :
    PreconnectedSpace (X.pt s) ↔ PreconnectedSpace X.X
  conn_iff {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ) :
    ConnectedSpace (X.pt s) ↔ ConnectedSpace X.X
  dense_rat {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) (s : (Sp k).pt ℂ) :
    DenseRange (X.ratMap s)

end OAI.NumberTheory.ZetaValues.Analytic
