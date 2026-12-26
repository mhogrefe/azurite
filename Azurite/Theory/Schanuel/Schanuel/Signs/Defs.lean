/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Signs/Defs.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Grading
public import Azurite.Theory.Schanuel.Schanuel.Growth.Disc

set_option linter.all false -- as in the upstream build

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open MovingFlags Growth Register Metric
open scoped Alphabet

variable {ι α : Type}

def rise {R : Type*} [One R] [Zero R] (z : R) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R :=
  Matrix.fromBlocks 1 (Matrix.of fun _ _ => z) 0 1

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}

/-- The graph of an edge, as a function of the slope. -/
def graph (x y : Register B n Unit) (z : UltraGerm B.U ℂ) : Register B n (Unit ⊕ Unit) :=
  push (rise z) (pair x y)

/-- How much of an edge is active for a scalar. -/
def active (x y : Register B n Unit) (z : UltraGerm B.U ℂ) : RealGerm B.U :=
  LimitState.D (push (z • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) y) x

/-- Positive: the graph takes holomorphic slopes to discs. -/
def Pos (x y : Register B n Unit) : Prop :=
  ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
    (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
    Disc (fun z => graph x y (seqGerm B.U fun i => f i (z i)))

/-- Negative: the graph takes antiholomorphic slopes to discs. -/
def Minus (x y : Register B n Unit) : Prop :=
  ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
    (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
    Disc (fun z => graph x y (seqGerm B.U fun i => star (f i (z i))))

def cut (M : DigitScale ι) (c : ℝ) (i : ι) : ℕ :=
  min (M.width i) (M.N i + ⌈c * M.r i⌉₊)

/-- Edge resolved: the length of the edge detected after throwing away
the tail of the scalar register beyond a finite number of widths r. -/
def Resolved {M : DigitScale ι} [Finite α] (x y : FullRegister M α) : Prop :=
  ∃ c : ℝ, LimitState.D (lowBits (cut M c) y) (lowBits (cut M c) x) = LimitState.D y x

end OAI.NumberTheory.Transcendence.Schanuel.Signs
