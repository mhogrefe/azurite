/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Pairing/DiskCriterion.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Pairing.Closure

set_option linter.all false -- as in the upstream build

/-!
# Disk detection

The innovation/calibration property required of our ClosedPairs. If
the two-circle samples of a W-disk family are realized by arithmetic
constructions (expressed by hatching), and the centers are stable
on the minute scales, distances between such centers must agree
across packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter CAT Calibration

namespace Pairing.ClosedPairs

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}

abbrev DiskFamily (f : SelectedScales p) (E : StateFamily f) (X : Rack) :=
  ∀ i s, ℂ → StateLimit (E i s) (X.post p (f.n i))

abbrev stills (w : Waist p) {X : Rack} (d : DiskFamily f E X) : Family f E X :=
  fun i s θ => d i s (Phase.shrink (w.S (f.n i)) θ.tip)

structure NiceDisk (H : ClosedPairs f w E) {X : Rack} (d : DiskFamily f E X) : Prop where
  hol : ∀ i s, WHolo (d i s) (Metric.closedBall 0 1)
  admissiblePair : H.admissiblePair X (stills w d)
  stable : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in f.V, ∀ s z,
    ‖z‖ ≤ Real.exp (-C * p.K (f.n i)) → dist (d i s z) (d i s 0) ≤ ε

def Detect (H : ClosedPairs f w E) : Prop :=
  ∀ {X : Rack} {d e : DiskFamily f E X}, H.NiceDisk d → H.NiceDisk e →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s t,
    |dist (d i s 0) (e i s 0) - dist (d i t 0) (e i t 0)| ≤ ε

end Pairing.ClosedPairs

end OAI.NumberTheory.Transcendence.Schanuel
