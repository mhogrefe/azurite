/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MumfordTate/M/RHRadial.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Punctured
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.all false -- as in the upstream build

/-!
# Moderate growth from regular singularity

For multivalued solutions of a linear ODE in a punctured disk, we need
moderate growth *along some choice among the solution branches at each
point*. In fact we don't require such a choice to be continuous etc.
This file proves the estimate by Gronwall along each radial line, starting
on a fixed circle inside the disk. Rather than assuming a specific ODE,
we assume its consequence, a suitable bound for the derivative.

Branches are given by path classes in a punctured plane. We allow a
reparametrization of the domain, e.g., to work at infinity.
-/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {E : Type*} [NormedAddCommGroup E]

/-- At most polynomial growth in `‖z - a‖⁻¹` as `z` approaches `a`. -/
def Moderate (f : ℂ → E) (a : ℂ) : Prop :=
  ∃ n : ℕ, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n)

variable {a : ℂ}

namespace Moderate

variable {f g : ℂ → E}

theorem congr (hf : Moderate f a) (e : f =ᶠ[𝓝[≠] a] g) : Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl

theorem of_isBigO {F : Type*} [NormedAddCommGroup F] {k : ℂ → F}
    (hf : Moderate f a) (h : k =O[𝓝[≠] a] f) : Moderate k a :=
  hf.imp fun _ => h.trans

theorem of_continuousAt (h : ContinuousAt f a) : Moderate f a :=
  ⟨0, by simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ⟩

protected theorem const (y : E) : Moderate (fun _ => y) a := of_continuousAt continuousAt_const

theorem eventually (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n) := by
  obtain ⟨m, hm⟩ := hf
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.trans (.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one)] with z hz hz'
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hl := (mem_ball_iff_norm.mp hz').le
  rw [one_mul, norm_pow, norm_pow, norm_inv]
  exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hl) hn

theorem add (hf : Moderate f a) (hg : Moderate g a) :
    Moderate (fun z => f z + g z) a := by
  obtain ⟨n, hn, hn'⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨n, hn.add hn'⟩

theorem mul {F : Type*} [NormedRing F] {u v : ℂ → F}
    (hu : Moderate u a) (hv : Moderate v a) : Moderate (fun z => u z * v z) a := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  exact ⟨m + n, by simpa only [pow_add] using hm.mul hn⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E}
    (h : ∀ i ∈ s, Moderate (u i) a) : Moderate (fun z => ∑ i ∈ s, u i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Moderate

variable {S : Finset ℂ} {x : U S}

variable {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}

open Metric

variable [NormedSpace ℂ E]

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
