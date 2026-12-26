/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Cylinder/Holomorphic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Cylinder.Basic
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Stream
public import Azurite.Theory.Schanuel.Schanuel.Leakage.ModeLimit
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.TailTransport
public import Azurite.Theory.Schanuel.Schanuel.Leakage.AnalyticData
public import Azurite.Theory.Schanuel.Schanuel.Leakage.ErrorBounds
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Modes

set_option linter.all false -- as in the upstream build

/-!
# Holomorphic actuators for a cylinder

Interface. HolomorphicGain here is a calibration *ingredient* for the cylinder
rule, not a result claim on its own.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

open CAT Circuit Presentation Leakage
open Filter Metric Set
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
variable {P : Pattern w} {B : Broadcast} {A : StateSpace}

/-- Analytic matrix disk with low boundary leakage between specified states.
Leakage's matrix argument is evaluated at a *cloud* circle point near
the nominal circle point. Leakage's state arguments are representatives at
the nominal point. -/
structure Gain (S : Transmission E P B A) (pal : RowMaps E.cold)
    (D : ι → ℕ) [∀ i, NeZero (D i)] (η : ℝ)
    {X : Type} [Alphabet X] (a b : Circle → A X) where
  mat (i : ι) : ℂ → ModeMat (P.block X i) (D i)
  analytic (i : ι) : AnalyticOnNhd ℂ (mat i) (closedBall 0 1)
  moderate (z : ι → ℂ) : (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => mat i (z i))
  center (i : ι) : mat i 0 = 1
  boundary (p : Circle) (x y : ℕ → E (P.block X))
    (hx : UL.Lim x (S.stone 0 (a p))) (hy : UL.Lim y (S.stone 0 (b p))) :
    ∃ s ∈ 𝓝 p, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ z : ι → Circle,
      (∀ᶠ i in w.U, z i ∈ s) →
      pal.modeLeak (mode w D) (fun i => mat i (z i)) (x n) (y n) ≤ 10^6 * η

/-- Assembly node. Holomorphic actuators from sample at u to sample at v
with the leakage property. Use ErrorBudget as in the Leakage theorem. -/
def HolomorphicGain : Prop :=
  ∀ (ω : ℝ), 0 < ω → ∃ M : ℝ, 1 ≤ M ∧
  ∀ {H η t T C ζ τ d : ℝ}, 4 ≤ H → ErrorBudget η t T C ζ τ ω → d ≤ τ / 4 →
  ∀ {ι : Type} {w : ThermalScale ι} (D : ι → ℕ) [∀ i, NeZero (D i)], Tuned w D η H →
  ∀ {E : ThermalSystem w} {P : Pattern w} {B : Broadcast} {A : StateSpace}
    [E.Buffered] [B.Buffered] [A.Buffered] [HasHol E] [TightFix E]
    (S : Transmission E P B A) [S.Buffered] (pal : RowMaps E.cold),
    pal.Tailed (fun x y s => tailNorm x y s) →
  ∀ {X : Type} [AddCommGroup X] [Alphabet X],
    (∀ x y : A X, StateSpace.Caps 0 1 x → StateSpace.Caps 0 1 y →
      dist x y ≤ C / 2 * √(Real.log P.k)) →
    (∀ x : A X, StateSpace.Caps 0 1 x →
      tailNorm x (A.anchor X 0) (t * √(Real.log P.k)) ≤ η / 2 * √(Real.log P.k)) →
    (∀ x : A X, StateSpace.Caps 0 1 x →
      tailNorm x (A.anchor X 0) (T * √(Real.log P.k)) ≤ ζ / 2 * √(Real.log P.k)) →
  ∀ (g : Equiv.Perm X) (f : Circle → ℂ → A X),
    (∀ z, Cylindrical (d * √(Real.log P.k)) (M * H) H g (f z)) →
  ∀ (u v : ℂ → ℂ), Sail (H / 2) u → Sail (H / 2) v → u 0 = v 0 →
    Nonempty (Gain S pal D η (fun z => f z (u z)) (fun z => f z (v z)))

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn
