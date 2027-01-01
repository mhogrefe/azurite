/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ModeTests/Expressions.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Calibration.Selection
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Cell
public import Azurite.Theory.Schanuel.Schanuel.Window.Coordinates
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGenerator
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellRelations
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Polynomial
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Layout
public import Azurite.Theory.Schanuel.Schanuel.Winding.Basic

set_option linter.all false -- as in the upstream build

section

/-! # Array indices for mode tests (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation

variable [Sound] {p : Plan}

/-- A family of points on a given rack over the selected foam. -/
abbrev On (f : SelectedScales p) (X : Rack) :=
  ∀ i s, Cell (f.env i s) (X.post p (f.n i))

/-- Adjoin modes. -/
abbrev Modes (X : Rack) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    Rack := fun n => (Window.rack (width n)).prod (X n)

abbrev full (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun n b => P n * m n b

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

/-! # The arithmetic expressions in mode coordinates (§K5)

`ModeExpr`: arrays built from snug wires wound by arithmetic gates,
lattice operations and shifts. A gate here is the `Winding.wind`
(nilpotent-shift) matrix at the indicated radius with sampled
coefficient embedding. The family over SelectedScales is essential; all
expression formation (including shifts, gate families and layouts)
is prescribed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Circuit Window Filter

abbrev repeatVac [Sound] [HasCellAction] {W : Env ℕ} {X : ThermalReg W.thermalScale}
    (d : ℕ → ℕ) [∀ b, NeZero (d b)] (y : Cell W X) :=
  cellO W ((rack d).post _) ⊠ y

inductive ModeExpr [Sound] [HasCellAction] {p : Plan} (f : SelectedScales p) (w : Waist p) (X : Rack)
    (r : ℕ → ℝ) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    On f (Modes X width) → Prop where
  | sup {x y}
      (hx : ModeExpr f w X r width x)
      (hy : ModeExpr f w X r width y) :
      ModeExpr f w X r width (fun i s => x i s ⊔ y i s)
  | inf {x y}
      (hx : ModeExpr f w X r width x)
      (hy : ModeExpr f w X r width y) :
      ModeExpr f w X r width (fun i s => x i s ⊓ y i s)
  | shift {x} (hx : ModeExpr f w X r width x) (a : ℝ) :
      ModeExpr f w X r width (fun i s => ShiftedLattice.shift (x i s) a)
  | congr {x y} (hx : ModeExpr f w X r width x)
      (h : ∀ᶠ i in f.V, ∀ s, x i s = y i s) :
      ModeExpr f w X r width y
  | wire (x : On f (Modes X width))
      (L : Pairing.LayoutFamily X) (g : Pairing.Program X)
      (hs : Pairing.BoundedLayout p X L) (hu : Pairing.Usable w X g)
      (h : ∀ᶠ i in f.V, ∀ s,
        ∃ y : Cell (f.env i s) (X.post p (f.n i)),
          y.Play (fun b => .pulse (L (f.n i) b)) ∧
          Pushes (repeatVac (width (f.n i)) y) (x i s)
            (fun b => Winding.wind (r (f.n i)) (width (f.n i) b)
              (Pairing.PolyGate.conj (f.σ i s b) (g (f.n i) b)).val)) :
      ModeExpr f w X r width x

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
