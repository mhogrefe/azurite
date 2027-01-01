/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/Paths/VanishSpec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.AlgebraDefs
public import Azurite.Theory.OddZeta.Geo.An.SolAff
public import Azurite.Theory.OddZeta.Geo.Betti.Wrapper

set_option linter.all false -- as in the upstream build

/-! # Vanishing of higher Betti cohomology of smooth affine curves (target) -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.Curves

open Betti Cell

class CurveVanish : Prop where
  cohom {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type) [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R (Sol s A) i)

namespace CurveVanish

variable [CurveVanish] {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type)

lemma aff [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R ((SFT.aff k A).pt (Sp.pt s)) i) := by
  let := cohom s A R hi
  exact (Betti.pull_qiso_equiv (A := R) (Sol.affPtHomeo s A).toHomotopyEquiv i).1.subsingleton

lemma single [Ring R] {i : ℤ} (hi : 1 < i) :
    Subsingleton ((Cell.single (SFT.aff k A)).HB (Sp.pt s) R i) :=
  letI := aff s A R hi
  (singleB ..).injective.subsingleton

end CurveVanish
end OAI.NumberTheory.ZetaValues.Curves
