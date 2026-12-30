/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/Hoffman/KZ.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.MixedTate.Hoffman.Defs
public import Azurite.Theory.OddZeta.Curves.Integrals.Shuffle
public import Azurite.Theory.OddZeta.Curves.Paths.TWordsCore

set_option linter.all false -- as in the upstream build

/-!
# Analytic input for the Hoffman argument

The two-letter alphabet here indexes the two forms `dt/t` (false) and
`dt/(t-1)` (true). Words in iterated integrals run in **reverse**
chronological order. (They should not be confused with the other use of
Bool, in *indices* for the Hoffman family.)

`IsKZ` collects the properties of KZ endpoint integrals used here;
`Realization` links them to multiple zeta values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.MixedTate.Hoffman

open OAI.NumberTheory.ZetaValues.Curves Filter Topology

/-- The regularized limit at 1 (from the left). -/
def RegAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = z ∧
    Tendsto (fun t => f t - p.eval (Real.log (1 - t) : ℂ)) (𝓝[<] 1) (𝓝 0)

/-- Properties of the single-variable family used to identify KZ values. -/
structure IsKZPath (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) : Prop where
  nil {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : F [] t = 1
  deriv (b : Bool) (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (F (b :: w)) (F w t / (t - (if b then 1 else 0 : ℂ))) t
  at_zero (w : List Bool) (hw : w.getLast? = some true) :
    Tendsto (F w) (𝓝[>] 0) (𝓝 0)
  regularize (w : List Bool) : RegAt (F w) (A w)

def dual (w : List Bool) : List Bool := w.reverse.map Bool.not

/-- Properties used of the analytic associator. -/
structure IsKZ (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  duality (w : List Bool) : A w = (-1) ^ w.length * A (dual w)
  path : ∃ F, IsKZPath A F

/-- Symbol of an index (entries are positive). -/
def code (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k - 1) false ++ [true])

/-- Assembly node: coefficient formula. -/
def Realization : Prop :=
  ∀ A, IsKZ A → ∀ s, Admissible s →
    A (code s) = (-1) ^ s.length * (mzv s : ℂ)

end OAI.NumberTheory.ZetaValues.MixedTate.Hoffman
