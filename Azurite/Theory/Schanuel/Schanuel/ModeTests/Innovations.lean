/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ModeTests/Innovations.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ModeTests.Expressions
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.RowAgreement
public import Azurite.Theory.Schanuel.Schanuel.Window.Scan

set_option linter.all false -- as in the upstream build

/-! # Packet comparison of distances of innovations (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter Topology

/-- The innovations for a family of arrays. -/
abbrev innovation [Sound] {p : Plan} {f : SelectedScales p} {X : Rack}
    {P : ℕ → ℕ} {m : ℕ → ℕ → ℕ} [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
    (j : ∀ n, Fin (P n))
    (x : On f (Modes X (full P m))) :
    On f (Modes X m) :=
  fun i s => scan (W := f.env i s) (m := m (f.n i)) (X := X.post p (f.n i)) (j (f.n i))
    (x i s)

/-- Assembly specification. Given row-test matching, distances in a slot
for ribbon expressions asymptotically agree across packets. -/
class Law : Prop where
  compare {p : Plan} [Sound] [HasCellAction] (f : SelectedScales p) (w : Waist p)
      (X : Rack) (r : ℕ → ℝ)
      (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
      [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
      (j : ∀ n, Fin (P n))
      (hf : Matched f) (hX : p.Sized X) (hr : ∀ n, 0 < r n)
      (hp : ∀ᶠ n in p.U, (P n : ℝ) ≤ 2 * p.h n ^ 3)
      (hm : p.Fits (fun n b => m n b))
      (x y : On f (Modes X (full P m)))
      (hx : ModeExpr f w X r (full P m) x)
      (hy : ModeExpr f w X r (full P m) y)
      (M : ℝ) (h : ∀ᶠ i in f.V, ∀ s, ShiftedLattice.Strip (x i s) (y i s) M)
      (s s' : p.P) :
    Tendsto (fun i =>
      dist (innovation j x i s) (innovation j y i s) -
      dist (innovation j x i s') (innovation j y i s')) f.V (𝓝 0)

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
