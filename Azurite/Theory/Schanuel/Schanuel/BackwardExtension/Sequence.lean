/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/BackwardExtension/Sequence.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.Recurrence
public import Azurite.Theory.Schanuel.Schanuel.Signs.Defs
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Liftable
public import Azurite.Theory.Schanuel.Schanuel.Return.Orbits
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Quadrilateral
public import Azurite.Theory.Schanuel.Schanuel.EllipticTest.Uniformity

set_option linter.all false -- as in the upstream build

/-!
# Descending sequences for elliptic returns

The sequence starts at the marked state and decreases in unit steps. Conjugate steps are
transverse and resolved, and each step has the activity of the initial interval.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open EllipticReturn Return Register FullRegister Signs

section
variable {ι : Type} {M : DigitScale ι} [StateSpace.Facts] [Microstates.Ready]

/-- Input scalar witnesses. -/
structure Seed (L : ι → ℕ) (a b : FullRegister M Unit) : Prop where
  le_N : L ≤ M.N
  short : M.eval (fun i => (L i : ℝ)) ≤ 3
  fits : Fits M.U (Eligible M (L + M.N) (pair a b))
  low : lowBits (M.N - L) (b ⊔ a) = LimitState.anchor _ _ 0
  meet : b ⊓ a = marker M Unit
  flip : conj b = a
  tightA : Tight a
  tightB : Tight b
  maxwellA : Maxwell M a
  maxwellB : Maxwell M b
  liftableA : Liftable a
  liftableB : Liftable b
  pos : Pos (marker M Unit) b
  cost : b.length = (marker M Unit).length + 1

/-- A descending sequence below the marked state, with prescribed meets and joins against
its conjugate. -/
structure DescendingSequence (b : FullRegister M Unit) where
  p : ℕ → FullRegister M Unit
  zero : p 0 = marker M Unit
  anti : Antitone p
  tight : ∀ j, Tight (p j)
  maxwell : ∀ j, Maxwell M (p j)
  liftable : ∀ j, Liftable (p j)
  pos : ∀ j, Pos (p (j+1)) (p j)
  cost : ∀ j, (p j).length - (p (j+1)).length = 1
  normal : ∀ j, LimitState.Normal (p 0) (p j)
  transverse : ∀ j, p j ⊔ conj (p j) = p 0
  resolved : ∀ j, Resolved (p j ⊓ conj (p j)) (p 0)
  active_eq (j : ℕ) {z : MovingFlags.UltraGerm M.U ℂ} : M.K.log.Sub z →
      active (p (j+1)) (p j) z = active (marker M Unit) b z

end

/-- The scalar hypotheses yield a descending sequence. -/
class SequenceExistence : Prop where
  exists_sequence [StateSpace.Facts] [Microstates.Ready] {ι : Type} (M : DigitScale ι)
      [∀ i, (M.arena i).Buffered] (hlit : Lit M)
      {L} {a b : FullRegister M Unit} (hs : Seed L a b) :
    Nonempty (DescendingSequence b)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
