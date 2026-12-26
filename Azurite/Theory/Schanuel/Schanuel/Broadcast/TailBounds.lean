/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Broadcast/TailBounds.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Stream
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.TailTransport

set_option linter.all false -- as in the upstream build

/-!
# Transmission of tail bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Transmission
open CAT
open scoped unitInterval

open Filter Broadcast

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace} (T : Transmission E P B A)
    [E.Buffered] [B.Buffered] [A.Buffered] [T.Buffered]
    {X : Type} [Alphabet X]
local notation "ρ" => √(Real.log P.k)

lemma tailNorm_stream {r : B.Reg} {o : ℕ → E (P.block r.X)}
    (h : UL.Near (hyperfilter ℕ) (fun n => T.early (r.base n)) o)
    (a b : B.Late r) (s : ℝ) :
    tailNorm (T.stream h a) (T.stream h b) s * ρ = tailNorm a b (s * ρ) :=
  tendsto_nhds_unique
    ((((T.lim_stream h a.lim_rep).tailNorm (T.lim_stream h b.lim_rep) s).mul_const ρ).congr
      fun _ => Buffered.tailNorm_early (T := T) _ _ _)
    (a.lim_rep.tailNorm b.lim_rep _)

lemma tailNorm_stone (t : ℝ) (x y : A X) (s : ℝ) :
    tailNorm (T.stone t x) (T.stone t y) s * ρ = tailNorm x y (s * ρ) := by
  rw [stone, stone, T.tailNorm_stream, Buffered.tailNorm_put (T := T)]

end OAI.NumberTheory.Transcendence.Schanuel.Transmission
