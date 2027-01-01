/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/XFamily.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.MixedTate.AV.LatticeQ
public import Azurite.Theory.GammaValues.MixedTate.AV.Motive
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Connected.PathConnected

set_option linter.all false -- as in the upstream build

/-!
# Local continuation of an AV marking

On a suitable neighborhood in the base we can extend any given marking
to a continuous family satisfying real-analytic continuation for the J
matrices. The neighborhood can be taken path-connected, arbitrarily small.
The joint continuity statement can also be used to trivialize all torus
fibres in that neighborhood.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.AGp

open Set Filter Topology

variable {B : Scheme.{0}} {S : SFT B} {b : B.pt ℂ}

/-- A local family of markings with the continuation property. -/
structure Moving (A : AGp S.X) (U : Set (S.pt b)) (n : Type) [Fintype n] where
  mark (x : U) : A.Mark x.val.val n
  continuous : Continuous (fun p : U × (n → ℝ) =>
    (A.exp _ ((mark p.1).real p.2)).val)
  continuous_J (i j : n) : Continuous (fun x => (mark x).J i j)
  propagate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (n → n → ℝ) → E)
    (hf : ∀ y, AnalyticAt ℝ f y)
    (x : U) (hx : ∀ᶠ y in 𝓝 x, f (fun i j => (mark y).J i j) = 0)
    (y : U) : f (fun i j => (mark y).J i j) = 0

/-- Assembly point for local continuation. -/
class FamilyTheory : Prop where
  extend {B : Scheme.{0}} {S : SFT B} [Smooth S.π] {b : B.pt ℂ}
      {n : Type} [Fintype n] {A : AGp S.X} (hA : A.AbVar)
      (s : S.pt b) (m : A.Mark s.val n)
      (V : Set (S.pt b)) (hV : V ∈ 𝓝 s) :
    ∃ (U : Set (S.pt b)) (p : s ∈ U) (d : Moving A U n), U ⊆ V ∧
      IsOpen U ∧ IsPathConnected U ∧ d.mark ⟨s,p⟩ = m ∧
      (m.Integral → ∀ x, (d.mark x).Integral)

end OAI.NumberTheory.ZetaValues.AGp
