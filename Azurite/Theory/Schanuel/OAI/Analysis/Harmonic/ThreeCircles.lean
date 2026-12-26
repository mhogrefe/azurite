/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Analysis/Harmonic/ThreeCircles.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.Poisson

set_option linter.all false -- as in the upstream build

/-!
# Three-circles, Liouville, removability

Adapting `Shared.Laplacian` (C² case).
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

namespace Subharmonic

variable {f g : ℂ → ℝ} {c : ℂ} {r R : ℝ}

/-- Three-circles in comparison form. -/
theorem three_circles (hf : Subharmonic f (closedBall c R \ ball c r))
    (hr : 0 < r) (a b d : ℝ)
    (hi : ∀ z ∈ sphere c r, f z ≤ a + b * (log r - d))
    (ho : ∀ z ∈ sphere c R, f z ≤ a + b * (log R - d)) :
    ∀ z ∈ closedBall c R \ ball c r, f z ≤ a + b * (log (dist z c) - d) := by
  let s := closedBall c R \ ball c r
  have hg : HarmonicOnNhd (fun z ↦ a + b * (log (dist z c) - d)) s := by
    intro z hz
    have hn : z - c ≠ 0 :=
      sub_ne_zero.mpr (dist_pos.mp (hr.trans_le (not_lt.mp hz.2)))
    have hl : HarmonicAt (fun z ↦ log (dist z c)) z := by
      simp_rw [dist_eq_norm]
      exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hn
    exact (harmonicAt_const a).add ((hl.sub (harmonicAt_const d)).const_smul (c := b))
  refine hf.le_harmonic ((isCompact_closedBall ..).diff isOpen_ball)
    hg.continuousOn (fun z hz ↦ hg z (interior_subset hz)) (fun z hz ↦ ?_)
  have h := frontier_inter_subset (closedBall c R) (ball c r)ᶜ hz
  rw [frontier_compl] at h
  rcases h with h | h
  · have he := frontier_closedBall_subset_sphere h.1
    rw [mem_sphere.mp he]; exact ho z he
  · have he := frontier_ball_subset_sphere h.2
    rw [mem_sphere.mp he]; exact hi z he

/-- Punctured-disk maximum principle for bounded-above subharmonic functions. -/
theorem punctured (hf : Subharmonic f (closedBall c R \ {c})) {a B : ℝ}
    (hb : ∀ z ∈ closedBall c R \ {c}, f z ≤ B) (ho : ∀ z ∈ sphere c R, f z ≤ a) :
    ∀ z ∈ closedBall c R \ {c}, f z ≤ a := by
  rintro z ⟨hz, hn⟩
  have lim : Tendsto (fun b ↦ a + b * (log (dist z c) - log R)) (𝓝[<] 0) (𝓝 a) := by
    simpa using (show Continuous (fun b => a + b * (log (dist z c) - log R)) by fun_prop)
      |>.continuousWithinAt (x := 0) (s := Set.Iio 0)
      |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb'
  obtain ⟨r,hr,hr0,hrz⟩ := ((tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (show b < 0 from hb')
    |>.eventually (eventually_ge_atTop (B - a + b * log R))).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT (dist_pos.mpr hn)))).exists
  have hs : closedBall c R \ ball c r ⊆ closedBall c R \ {c} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hr0))
  refine (hf.mono hs).three_circles hr0 _ _ _ ?_ (by simpa using ho) z ⟨hz, not_lt.mpr hrz⟩
  intro w hw
  have e := mem_sphere.mp hw
  exact (hb w (hs ⟨e.le.trans (hrz.trans hz), not_lt.mpr e.ge⟩)).trans (by linarith only [hr])

theorem le_avg_of_punctured (hf : Subharmonic f (closedBall c r \ {c}))
    (hc : ContinuousOn f (closedBall c r)) (hr : 0 < r) :
    f c ≤ circleAverage f c r := by
  let g := poisson f c r
  have hs := hc.mono sphere_subset_closedBall
  rw [← poisson.center hs hr]
  suffices h : f c + -g c ≤ 0 by simpa [← sub_eq_add_neg] using h
  have hg : Subharmonic (-g) (closedBall c r) := by
    refine harmonic (poisson.continuousOn hs).neg ?_
    rw [interior_closedBall _ hr.ne']
    exact (poisson.harmonic hs).neg
  have hco := hc.add hg.continuousOn
  obtain ⟨B, hB⟩ := ((isCompact_closedBall c r).image_of_continuousOn hco).bddAbove
  have he : ∀ z ∈ closedBall c r \ {c}, f z + -g z ≤ 0 := by
    refine (hf.add (hg.mono sdiff_subset)).punctured
      (fun z hz ↦ hB (mem_image_of_mem _ hz.1)) (fun z hz ↦ ?_)
    simp [g, poisson.of_sphere hz]
  apply le_of_tendsto
    (hco.continuousAt (closedBall_mem_nhds c hr) |>.continuousWithinAt (s := {c}ᶜ) |>.tendsto)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds c hr),
    self_mem_nhdsWithin] with z hz hn using he z ⟨hz, hn⟩

/-- Removability: at each point it suffices to have Subharmonic in a punctured neighborhood
(if continuity on the nose is known). -/
theorem of_punctured {s : Set ℂ} (hc : ContinuousOn f s)
    (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, Subharmonic f (t \ {z})) : Subharmonic f s := by
  refine ⟨hc, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := h z hz
  filter_upwards [small hz, small (mem_interior_iff_mem_nhds.mpr ht)] with r ⟨hr, hs⟩ ⟨_, ht⟩
  exact (ht'.mono (sdiff_subset_sdiff_left ht)).le_avg_of_punctured (hc.mono hs) hr

end Subharmonic

end OAI.Analysis.Harmonic
