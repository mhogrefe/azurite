/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Radius.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Small

set_option linter.all false -- as in the upstream build

/-!
# Geometry of port layouts
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PortLayout

theorem rad_emb {m n : PortLayout} (f : m.port → n.port)
    (hf : ∀ y a b, n.net.rel y (f a) (f b) → m.net.rel y a b) :
    m.rad ≤ n.rad := by
  rw [rad_le_iff]
  intro y hy
  apply n.le_rad
  rw [mem_sites] at hy ⊢
  refine hy.imp_right ?_
  rintro ⟨a,b,h⟩
  exact ⟨f a, f b, mt (hf y a b) h⟩

theorem rad_prod_l (m n : PortLayout) : m.rad ≤ (m.prod n).rad :=
  rad_emb (fun x => (x, Classical.ofNonempty)) (fun _ _ _ h => h.1)

theorem rad_prod_r (m n : PortLayout) : n.rad ≤ (m.prod n).rad :=
  rad_emb (fun x => (Classical.ofNonempty, x)) (fun _ _ _ h => h.2)

theorem rad_piece {I : Type} [Fintype I] [Nonempty I]
    (m : I → PortLayout) (i : I) : (m i).rad ≤ (sigma m).rad :=
  rad_emb (tag m i) (fun y a b => (tag_rel m i a b y).mp)

end PortLayout

variable {X Y Z : Type}

namespace Gen

variable [Fintype X] [Nonempty X]

theorem pulse_prod [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (net : Layout ℝ X) (web : Layout ℝ Y) :
    (pulse net).prod (pulse web) = pulse (net.prod web) := by
  unfold pulse prod
  congr 1
  exact one_kronecker_one

theorem wire_pulse [DecidableEq X] (w : ℝ) :
    wire w X = pulse (.atom w X) := by
  unfold wire pulse
  congr!

end Gen
