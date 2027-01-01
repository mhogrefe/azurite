/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Leakage/CauchyBound.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Basic
public import Azurite.Theory.Schanuel.Schanuel.Leakage.AnalyticData
public import Azurite.Theory.Schanuel.Schanuel.Leakage.ErrorBounds
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Modes

set_option linter.all false -- as in the upstream build

/-!
# Cauchy bound on leakage

The structure `AnalyticData` contains analytic continuation data
(typically of regular and polar parts of interpolation rows) and finitely
many model returns (mask menu). Using geometric realizations of those
returns, a tail-fee bound on the *starting* state, and a common background
safe at all matrices in the band, this principle supplies small leakage
for the target matrix. No norm, spectrum or tail restriction on the
arriving state.

The estimate uses fees in both directions and measures leakage from x to y.
All quantitative hypotheses concern ONE level, no external limit needed
for the estimate itself. For choosing parameters see `exists_errorBudget`.

-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

variable {E : ThermalSystem w} {V : ThermalReg w}

/-- Single mask geometric test: approximate a model visit on
the good set by a loop whose W-center is near the desired arrival.
Bounded radius around the starting state, and bounded exceptional measure. -/
def Mask.Success (m : Mask V) {Y : Type*} [MetricSpace Y] [WSpace Y]
    (x y : Y) (visit : Circle → Y) (B τ ω : ℝ) : Prop :=
  circleMeasure.real m.goodᶜ ≤ ω ∧
  ∃ f : C(Circle,Y), dist (wCenter f) y ≤ τ ∧
    (∀ z, dist (f z) x ≤ B) ∧
    ∀ z ∈ m.good, dist (f z) (visit z) ≤ τ

/-- Tight transfer on band operations with arbitrarily many cold modes.
Only endomorphism matrices needed. -/
def RowMaps.BandInvariant (P : RowMaps E.cold)
    (band : ∀ i, Band (V i)) (o : E V) : Prop :=
  ∀ (M : ThermalReg w) (A : PostMat (M ◇ V)), Bound w A 0 →
    (∀ᶠ i in w.U, InBand (band i) (A i)) →
    P.leak (E.cold M ⊠ o) (E.cold M ⊠ o) A = 0

namespace RowMaps.BandInvariant

variable {band band' : ∀ i, Band (V i)} {o : E V}

theorem mono {P : RowMaps E.cold}
    (h : P.BandInvariant band o) (hb : ∀ᶠ i in w.U, band' i ≤ band i) :
    P.BandInvariant band' o := by
  intro M A ht ha
  apply h M A ht
  filter_upwards [hb, ha] with i h₁ h₂
  exact fun j k => h₁ (h₂ j k)

theorem cold [ShearLaws] [TightFix E] (P : RowMaps E.cold) (band : ∀ i, Band (V i)) :
    P.BandInvariant band (E.cold V) := by
  intro M A ht _
  rw [E.pack_cold]
  exact P.law.cold _ ht

end RowMaps.BandInvariant

/-- Assembly node for the Cauchy estimate on leaks. -/
class CauchyBound : Prop where
  /-- The span of an externally finite list of fixing permutations is self-safe. -/
  of_span {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} [TightFix E]
    (P : RowMaps E.cold) {V : ThermalReg w} {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o
  estimate {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} [TightFix E] [HasHol E]
    (P : RowMaps E.cold) {fee : ∀ {A}, E A → E A → ℝ → ℝ} (tail : P.Tailed fee)
    {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
    {band : ∀ i, Band (V i)} {η H : ℝ} {menu : Bool → Finset (Mask V)}
    {target : ∀ i, ModeMat (V i) (D i)}
    (blue : AnalyticData V D band η H menu target) (tune : Tuned w D η H)
    {t T B ζ τ ω : ℝ} (q : ErrorBudget η t T B ζ τ ω)
    (o x y : E V) (safe : P.BandInvariant band o)
    (short : max (fee x o t) (fee o x t) ≤ η)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (success : ∀ b, ∀ m ∈ menu b,
      m.Success x (if b then y else x) (fun z => run (MatrixIso.perm (m.perm z)) x) B τ ω) :
    P.leak (E.cold (mode w D) ⊠ x) (E.cold (mode w D) ⊠ y) target ≤ 10^6 * η

theorem RowMaps.BandInvariant.of_span [CauchyBound] [TightFix E]
    (P : RowMaps E.cold) {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o :=
  CauchyBound.of_span P p hb o fix
