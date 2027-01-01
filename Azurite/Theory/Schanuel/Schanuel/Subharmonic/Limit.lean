/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Subharmonic/Limit.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.Subharmonic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option linter.all false -- as in the upstream build

@[expose] public section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel
open Filter Topology Metric Set

/-- A decreasing limit of continuous subharmonic functions. -/
def SubharmonicLimit (f : ℂ → ℝ) (s : Set ℂ) : Prop :=
  ∃ p : ℕ → ℂ → ℝ, (∀ n, Subharmonic (p n) s) ∧
    (∀ z ∈ s, Antitone fun n => p n z) ∧
    ∀ z ∈ s, Tendsto (fun n => p n z) atTop (𝓝 (f z))

variable {f g : ℂ → ℝ} {s t : Set ℂ}

theorem SubharmonicLimit.of_subharmonic (hf : Subharmonic f s) : SubharmonicLimit f s :=
  ⟨fun _ => f, fun _ => hf, fun _ _ => antitone_const, fun _ _ => tendsto_const_nhds⟩

namespace SubharmonicLimit

theorem mono (hf : SubharmonicLimit f s) (ht : t ⊆ s) : SubharmonicLimit f t := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  exact ⟨p, fun n => (hp n).mono ht, fun z hz => ha z (ht hz), fun z hz => hl z (ht hz)⟩

theorem congr (hf : SubharmonicLimit f s) (he : EqOn g f s) : SubharmonicLimit g s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  exact ⟨p, hp, ha, fun z hz => by rw [he hz]; exact hl z hz⟩

theorem const (a : ℝ) : SubharmonicLimit (fun _ => a) s :=
  of_subharmonic (Subharmonic.const _)

theorem add (hf : SubharmonicLimit f s) (hg : SubharmonicLimit g s) : SubharmonicLimit (fun z => f z + g z) s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  obtain ⟨q, k, b, l⟩ := hg
  exact ⟨fun n z => p n z + q n z,
    fun n => (hp n).add (k n),
    fun z hz _ _ h => add_le_add (ha z hz h) (b z hz h),
    fun z hz => (hl z hz).add (l z hz)⟩

theorem nonneg_mul (hf : SubharmonicLimit f s) {a : ℝ} (ha : 0 ≤ a) : SubharmonicLimit (fun z => a * f z) s := by
  obtain ⟨p, hp, h, hl⟩ := hf
  exact ⟨fun n z => a * p n z, fun n => (hp n).nonneg_mul ha,
    fun z hz _ _ hn => mul_le_mul_of_nonneg_left (h z hz hn) ha,
    fun z hz => (hl z hz).const_mul _⟩

theorem div_nonneg (hf : SubharmonicLimit f s) {a : ℝ} (ha : 0 ≤ a) : SubharmonicLimit (fun z => f z / a) s :=
  (hf.nonneg_mul (inv_nonneg.mpr ha)).congr fun _ _ => div_eq_inv_mul ..

theorem add_const (hf : SubharmonicLimit f s) (a : ℝ) : SubharmonicLimit (fun z => f z + a) s := hf.add (const _)

theorem upperSemicontinuousOn (hf : SubharmonicLimit f s) : UpperSemicontinuousOn f s := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  intro z hz b hb
  obtain ⟨n, hn⟩ := ((hl z hz).eventually (gt_mem_nhds hb)).exists
  filter_upwards [((hp n).continuousOn z hz).tendsto.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with y h hy
  exact ((ha y hy).le_of_tendsto (hl y hy) n).trans_lt h

/-- Insert a continuous subharmonic function under a strict continuous majorant
imposed on a compact subset of the domain. -/
theorem sandwich (hf : SubharmonicLimit f s) (ht : IsCompact t) (hts : t ⊆ s) (hg : ContinuousOn g t)
    (h : ∀ z ∈ t, f z < g z) :
    ∃ u, Subharmonic u s ∧ (∀ z ∈ s, f z ≤ u z) ∧ ∀ z ∈ t, u z < g z := by
  obtain ⟨p, hp, ha, hl⟩ := hf
  have := isCompact_iff_compactSpace.mp ht
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (X := t)
    (fun n => {z | p n z < g z})
    (fun n => isOpen_lt ((hp n).continuousOn.mono hts).domRestrict hg.domRestrict)
    (fun z _ => mem_iUnion.mpr (((hl z (hts z.property)).eventually
      (gt_mem_nhds (h z z.property))).exists))
    (fun n m => ⟨max n m,
      fun z hz => (ha z (hts z.property) (le_max_left ..)).trans_lt hz,
      fun z hz => (ha z (hts z.property) (le_max_right ..)).trans_lt hz⟩)
  exact ⟨_, hp n, fun z hz => (ha z hz).le_of_tendsto (hl z hz) _,
    fun z hz => hn (mem_univ (⟨z,hz⟩ : t))⟩

theorem le_const (hf : SubharmonicLimit f s) (hs : IsCompact s) {a : ℝ}
    (h : ∀ z ∈ frontier s, f z ≤ a) : ∀ z ∈ s, f z ≤ a := by
  intro z hz
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨u, hu, hlu, hlu'⟩ := hf.sandwich
    (hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset)
    hs.isClosed.frontier_subset
    (continuousOn_const (c := b)) (fun x hx => (h x hx).trans_lt hb)
  exact (hlu z hz).trans (hu.le_const hs (fun x hx => (hlu' x hx).le) z hz)

open InnerProductSpace

variable {c : ℂ} {r : ℝ}

theorem le_const_closedBall (hf : SubharmonicLimit f (closedBall c r)) (hr : 0 < r) {a : ℝ}
    (h : ∀ z ∈ sphere c r, f z ≤ a) : ∀ z ∈ closedBall c r, f z ≤ a := by
  apply hf.le_const (isCompact_closedBall ..)
  rwa [frontier_closedBall _ hr.ne']

end SubharmonicLimit
end OAI.NumberTheory.Transcendence.Schanuel
