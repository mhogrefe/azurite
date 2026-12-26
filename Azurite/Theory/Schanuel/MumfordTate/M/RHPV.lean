/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MumfordTate/M/RHPV.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Cover.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.FieldTheory.Separable
public import Azurite.Theory.Schanuel.Curves.Punctured
public import Azurite.Theory.Schanuel.MumfordTate.M.RHRadial
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
public import Azurite.Theory.Schanuel.MumfordTate.L.Space

set_option linter.all false -- as in the upstream build

/-!
# A ring of multivalued functions

Setup for paper 1 measurements. We consider algebras of multivalued
functions on a punctured plane; they are to be analytic and of moderate
growth (on chosen branches), derivative-stable and rational at a
rational basepoint. In such an algebra a single-valued function, after
multiplication by a high enough power of the denominator of the line,
is given by a rational polynomial (`PV.cleared`).
-/

@[expose] public section
noncomputable section

open Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {B : L.Base}

open Asymptotics in
theorem Moderate.of_meromorphicAt {a : ℂ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (h : MeromorphicAt f a) : Moderate f a := by
  obtain ⟨n, hn⟩ := h
  have hb := ((hn.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))).isBigO_one ℂ)
  refine ⟨n, ((isBigO_refl (fun z => (z - a)⁻¹ ^ n) _).smul hb).congr' ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  exact Eventually.of_forall fun _ => mul_one _

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
