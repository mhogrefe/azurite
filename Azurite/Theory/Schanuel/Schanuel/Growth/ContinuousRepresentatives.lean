/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/ContinuousRepresentatives.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.Disc

set_option linter.all false -- as in the upstream build

/-!
# Continuous representatives from local estimates
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

open scoped unitInterval Topology

variable {K : Type*} [PseudoMetricSpace K] [CompactSpace K]

/-- Continuous selection by gluing. Compare `CAT.LoopApprox` for a density
lemma; we similarly use patching here, phrased as a convex constraint
varying over the compact space. -/
theorem mix_select
    {W : Type*} [TopologicalSpace W] (mix : W → W → I → W)
    (mix_zero : ∀ a b, mix a b 0 = a) (mix_one : ∀ a b, mix a b 1 = b)
    (mix_cont : Continuous (fun p : W × W × I => mix p.1 p.2.1 p.2.2))
    (S : K → W → Prop)
    (convex : ∀ z a b, S z a → S z b → ∀ t, S z (mix a b t))
    (h : ∀ z, ∃ g : K → W, Continuous g ∧ ∀ᶠ y in 𝓝 z, S y (g y)) :
    ∃ g : K → W, Continuous g ∧ ∀ z, S z (g z) := by
  classical
  choose g hg he using h
  choose r hr hs using (fun z => Metric.eventually_nhds_iff.mp (he z))

  have aux (s : Finset K) :
      ∃ f : K → W, Continuous f ∧ ∀ w ∈ s, ∀ y ∈ ball w (r w / 2), S y (f y) := by
    induction s using Finset.induction_on with
    | empty => exact (isEmpty_or_nonempty K).elim (fun _ => ⟨isEmptyElim,
        continuous_of_discreteTopology, by simp⟩) fun _ => ⟨_, hg (Classical.arbitrary K), by simp⟩
    | @insert z s _ ih =>
      obtain ⟨f, hf, hs'⟩ := ih
      let t (y : K) := Set.projIcc 0 1 zero_le_one ((r z - dist y z) / (r z / 2))
      refine ⟨fun y => mix (f y) (g z y) (t y),
        mix_cont.comp (hf.prodMk ((hg z).prodMk (by fun_prop))), fun w hw y hy => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · have : t y = 1 := Set.projIcc_of_right_le zero_le_one
          ((le_div_iff₀ (half_pos (hr w))).mpr (by linarith [mem_ball.1 hy]))
        simpa [this, mix_one] using hs w ((mem_ball.1 hy).trans (half_lt_self (hr w)))
      by_cases hn : dist y z < r z
      · exact convex y _ _ (hs' w hw y hy) (hs z hn) _
      have : t y = 0 := Set.projIcc_of_le_left zero_le_one
        ((div_le_iff₀ (half_pos (hr z))).mpr (by linarith))
      simpa [this, mix_zero] using hs' w hw y hy
  obtain ⟨s, hc⟩ := isCompact_univ.elim_finite_subcover (fun z => ball z (r z / 2))
    (fun _ => isOpen_ball) fun z _ => Set.mem_iUnion.mpr ⟨z, mem_ball_self (half_pos (hr z))⟩
  exact (aux s).imp fun f ⟨hf, hs'⟩ => ⟨hf, fun z =>
    (Set.mem_iUnion₂.mp (hc (Set.mem_univ z))).elim fun w ⟨hw, hz⟩ => hs' w hw z hz⟩

variable {ι : Type*}

variable [StateSpace.Facts]

private def fee {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :=
  StateSpace.D x y + StateSpace.D y x

private theorem fee_choice {A : StateSpace} {X : Type} [AddCommGroup X] (x y z : A X) (t : I) :
    fee (chord x y t) z ≤ fee x z ∨ fee (chord x y t) z ≤ fee y z := by
  have h : fee (chord x y t) z ≤ (1 - t : ℝ) * fee x z + t * fee y z := by
    have h₁ := StateSpace.defect_chord id x y z z t
    have h₂ := StateSpace.defect_chord id z z x y t
    rw [chord_same] at h₁ h₂
    unfold fee StateSpace.D
    linarith
  rcases le_total (fee x z) (fee y z) with hle|hle
  · right
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (unitInterval.le_one t))]
  · left
    linarith [mul_le_mul_of_nonneg_left hle (unitInterval.nonneg t)]

variable {B : ScaledFamily ι} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

private theorem represents_fee {a : LimitState B X} {x y z : StateFamily B X}
    (hx : x.Represents a) (hz : z.Represents a)
    (hy : y.Bounded)
    (he : ∀ i, fee (y i) (z i) ≤ fee (x i) (z i)) :
    y.Represents a := by
  have h : y.D z + z.D y ≤ x.D z + z.D x := by
    unfold StateFamily.D StateFamily.defect
    rw [← Scale.eval_add, ← Scale.eval_add]
    exact B.eval_mono (.of_forall he)
  rw [(hx.equivalent hz).le, (hx.equivalent hz).ge] at h
  refine hz.of_equivalent hy ⟨?_, ?_⟩ <;> linarith [y.D_nonneg z, z.D_nonneg y]

/-- Flexible patching criterion on a compact pseudometric space.

The candidate witnesses need only be valid locally on each radius patch.
They need to be continuous as a function of `z`, not of the patch index `w`. -/
theorem HasContinuousRep.of_patch {x : (ι → K) → LimitState B X}
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (p : ∀ i, K → K → B.arena i (X i))
    (hp : ∀ i w, Continuous (p i w))
    (hc : ∀ i w z, StateSpace.Caps 0 1 (p i w z))
    (hs : ∀ w z : ι → K, (∀ i, dist (z i) (w i) < δ i) →
      StateFamily.Represents (fun i => p i (w i) (z i)) (x z)) :
    HasContinuousRep x := by
  let S (i) (z : K) (y : B.arena i (X i)) :=
    StateSpace.Caps 0 1 y ∧
    ∃ w, dist z w < δ i ∧ fee y (p i z z) ≤ fee (p i w z) (p i z z)
  have h (i) : ∃ g : K → B.arena i (X i), Continuous g ∧ ∀ z, S i z (g z) := by
    apply mix_select chord chord_zero chord_one (by fun_prop)
    · rintro z a b ⟨ha, wa, dwa, ea⟩ ⟨hb, wb, dwb, eb⟩ t
      refine ⟨ha.chord hb t, ?_⟩
      rcases fee_choice a b (p i z z) t with h|h
      · exact ⟨wa, dwa, h.trans ea⟩
      · exact ⟨wb, dwb, h.trans eb⟩
    · exact fun w => ⟨_, hp i w, Metric.eventually_nhds_iff.mpr
        ⟨δ i, hδ i, fun {z} hz => ⟨hc i w z, w, hz, le_rfl⟩⟩⟩
  choose g hg s using h
  refine ⟨g, hg, fun i z => (s i z).1, fun z => ?_⟩
  choose w hw e using (fun i => (s i (z i)).2)
  exact represents_fee (hs w z hw) (hs z z (fun i => by simpa using hδ i))
    ⟨_, _, .of_forall fun i => (s i (z i)).1⟩ e
