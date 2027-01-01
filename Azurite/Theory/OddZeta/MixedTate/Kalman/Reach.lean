/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/Kalman/Reach.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.MixedTate.Kalman

set_option linter.all false -- as in the upstream build

/-!
# The positive law of control
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.MixedTate.Kalman
open Arith Matrix

/-- Universal control law (independent of any obstruction on the world side).

For every sufficiently large scale `s`, every admissible dimension, modulus,
Galois system, etc., one has a strategy in the label game controlling all the
labels reachable by the given impulse. -/
def ReachLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes), p.val ≤ s →
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Module.finrank ℚ K ≤ 2 ^ s →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ^ 2 ≤ s →
  ∀ (gal : GK K →* GL ι (ZMod (level s p))), Continuous gal →
  ∀ e, ∃ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) ∧
    Win s p K gal e d {x | (fun i => project s p (x i)) ∈ reachable s p K gal e}

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {gal : GK K →* GL ι (ZMod (level s p))} {e : ι → ℤ}

lemma self_mem_reachable :
    (fun i => (e i : ZMod (primary s p))) ∈ reachable s p K gal e := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  simp

lemma project_mul_mem {v : ι → ℤ}
    (h : (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K gal e) (t : ℕ) :
    (fun i => project s p (t * (v i : ZMod (level s p)))) ∈ reachable s p K gal e := by
  simp only [map_mul, map_natCast, map_intCast]
  exact Submodule.smul_mem _ (t : ZMod (primary s p)) h

theorem ControlLaw.assemblyStep (h : ReachLaw) : ControlLaw := by
  filter_upwards [h] with s h
  intro p K hK ι _ _ P gal continuous B obs f e v test reaches
  obtain ⟨d, hd, win⟩ := h p test.prime_le K test.field_le ι test.dim_le gal continuous e
  exact obs f e v test d hd _ (fun t => project_mul_mem reaches t) win

end OAI.NumberTheory.ZetaValues.MixedTate.Kalman
