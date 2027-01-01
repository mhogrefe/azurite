/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PathCalibration/Sampling.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.PathProfiles.Calibration

set_option linter.all false -- as in the upstream build

/-!
# Sampling paths with Galois relabeling

Sample at the phase endpoints and undo the permutation from the Galois identification.
The calibration statement gives the swapping criterion for this family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open CAT Circuit Presentation Leakage Calibration Pairing Swap PathTransport PathProfiles
open scoped PathTransport.Speed

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {P : Holonomy.Pole}
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {B : ℕ → ℕ}

abbrev twist (tw : Twists f d ι B) (i : f.I) (s : p.P) :
    (pathRack d ι B).post p (f.n i) ⇝ (pathRack d ι B).post p (f.n i) :=
  MatrixIso.perm (wordTwist tw i s)

/-- Sample the arc at phase tips, and relabel following the
Galois identifications (back from geometric to arithmetic labels). -/
def sample (χ : SiteReadout f E P d ι B) (w : Waist p)
    (X : Vertex P ι) (tw : Twists f d ι B) : Family f E (pathRack d ι B) :=
  fun i s θ => run (invG (twist tw i s))
    (χ i s (X.nominal w (f.n i) θ.tip) X.site)

end

/-- Geometric bounds and a sufficiently accurate sample imply the swapping criterion for the
family with arithmetic labels. -/
class Calibration : Prop where
  calibrate {p : Plan} {f : SelectedScales p} {E : StateFamily f} {P : Holonomy.Pole}
      {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {B : ℕ → ℕ}
      [∀ i s, (E i s).Buffered] [∀ i s, TightFix (E i s)]
      {pal : ∀ i s, RowMaps (E i s).cold} {L : Lamp (pathRack d ι B)}
      {χ : SiteReadout f E P d ι B} {X : Vertex P ι} {tw : Twists f d ι B}
      (tail : ∀ i s, (pal i s).Tailed tailNorm)
      (tall : Contract pal L χ) (w : Waist p)
      (band : BandFits p B) (seed : Seed f d B X tw) :
    CanSwap f w E (pathRack d ι B) L (sample χ w X tw)

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration
