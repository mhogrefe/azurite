/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/CAT/TailFlow.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.Tail
public import Azurite.Theory.Schanuel.Schanuel.CAT.Rays

set_option linter.all false -- as in the upstream build

/-!
# Tails under ray flows

Contraction, and fee of a ray step independent of starting point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

open scoped NNReal

private lemma bounded_doubling {α : Type*} (f : α → ℝ) (C : ℝ) (h : ∀ a, f a ≤ C)
    (d : ∀ a, ∃ b, 2 * f a ≤ f b) (a : α) : f a ≤ 0 := by
  let : Nonempty α := ⟨a⟩
  have hb : BddAbove (Set.range f) := ⟨C, Set.forall_mem_range.mpr h⟩
  refine (le_ciSup hb a).trans ?_
  have : (⨆ a, f a) ≤ (⨆ a, f a) / 2 := ciSup_le fun a =>
    let ⟨b, e⟩ := d a
    (le_div_iff₀' zero_lt_two).mpr (e.trans (le_ciSup hb b))
  linarith

variable {X : Type*} [MetricSpace X] [Space X] [CompleteSpace X]

namespace Ray

variable (r : Ray X)

private lemma midpoint_flow (t : ℝ≥0) (x : X) :
    chord x (r.flow (t + t) x) halfTime = r.flow t x := by
  symm
  apply eq_chord
  · rw [dist_comm, dist_flow, dist_flow, NNReal.coe_add, coe_halfTime]
    exact le_of_eq (by ring)
  · rw [dist_flow, flow_add, dist_flow, NNReal.coe_add, coe_halfTime]
    exact le_of_eq (by ring)

variable [Tail X]

lemma tailNorm_flow_le (t : ℝ≥0) (x y : X) (s : ℝ) :
    tailNorm (r.flow t x) (r.flow t y) s ≤ tailNorm x y s := by
  refine sub_nonpos.mp (bounded_doubling (fun t => tailNorm (r.flow t x) (r.flow t y) s - tailNorm x y s)
    (dist x y) ?_ ?_ t)
  · exact fun t => (sub_le_self _ (tailNorm_nonneg ..)).trans
      ((tailNorm_le_dist ..).trans (r.dist_flow_le t x y))
  · intro t
    refine ⟨t+t, ?_⟩
    have h := tFee_chord_le' x (r.flow (t+t) x) y (r.flow (t+t) y) s halfTime
    rw [midpoint_flow, midpoint_flow, coe_halfTime] at h
    linear_combination 2 * h

end Ray

namespace Line

variable [Tail X] (l : Line X)

lemma tailNorm_shift_le (t : ℝ) (x y : X) (s : ℝ) :
    tailNorm (l.shift t x) (l.shift t y) s ≤ tailNorm x y s := by
  unfold shift
  split <;> exact Ray.tailNorm_flow_le ..

lemma tailNorm_shift_shift {x y : X} (hx : x ∈ l.parallel) (hy : y ∈ l.parallel)
    (t s : ℝ) :
    tailNorm (l.shift t x) (l.shift t y) s = tailNorm x y s := by
  apply le_antisymm (l.tailNorm_shift_le ..)
  simpa only [← l.shift_add hx, ← l.shift_add hy, add_neg_cancel, shift_zero] using
    l.tailNorm_shift_le (-t) (l.shift t x) (l.shift t y) s

end Line

end OAI.NumberTheory.Transcendence.Schanuel.CAT
