/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Signs/Maximum.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.Subharmonic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Azurite.Theory.Schanuel.Schanuel.Growth.Disc
import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.Composition

set_option linter.all false -- as in the upstream build

section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

noncomputable section
open Metric Filter Topology InnerProductSpace Real

@[expose] public def knot (n i : ℕ) : ℂ :=
  1 / 2 + ((i : ℂ) / n) * Complex.I

@[simp] public theorem re_knot (n i : ℕ) : (knot n i).re = 1 / 2 := by simp [knot]
@[simp] public theorem im_knot (n i : ℕ) : (knot n i).im = (i : ℝ) / n := by simp [knot]

variable {n i : ℕ}

public theorem norm_knot (hi : i < n) : ‖knot n i‖ ≤ 2 := by
  unfold knot
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast,
    Complex.norm_ofNat]
  have : (i : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi.le) (by positivity)
  linarith

private def g (n x : ℝ) : ℝ := x * (log (x / n) - 1)

private theorem x_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y ≤ x * log x + y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  linarith

private theorem g_min {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : -n ≤ g n x := by
  unfold g
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, zero_mul]; linarith
  · rw [log_div hx.ne' hn.ne']
    linarith [x_log hx hn]

private theorem g_step {n x : ℝ} (hn : 0 < n) (hx : 1 ≤ x) :
    g n x - g n (x - 1) ≤ log (x / n) := by
  unfold g
  rcases hx.eq_or_lt with rfl | hx
  · simp only [one_mul, sub_self, zero_mul]; linarith
  · rw [log_div (by linarith) hn.ne', log_div (by linarith) hn.ne']
    linarith [x_log (show 0 < x - 1 by linarith) (show 0 < x by linarith)]

open Finset

private theorem fence_log (hn : 0 < n) {z : ℂ}
    (hz : ∀ i < n, exp (-(n : ℝ)) ≤ ‖z - knot n i‖) :
    -5 * n ≤ ∑ i ∈ range n, log ‖z - knot n i‖ := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range n) (fun i => ‖z - knot n i‖)
    ⟨0, mem_range.mpr hn⟩
  have hj' := mem_range.mp hj
  let p (i : ℕ) := if i ≤ j then -g (2 * n) ((j : ℝ) - i) else g (2 * n) ((i : ℝ) - j - 1) - n
  have hn' : 0 < 2 * (n : ℝ) := by positivity
  refine le_trans ?_ (sum_le_sum (f := fun i => p (i+1) - p i) ?_)
  · rw [sum_range_sub p n]
    dsimp only [p]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj'
    linarith [g_min hn' (show 0 ≤ (n : ℝ) - j - 1 by linarith),
      g_min hn' (show 0 ≤ (j : ℝ) - ((0:ℕ) : ℝ) by simp)]
  intro i hi
  have b := Complex.abs_im_le_norm (knot n j - knot n i)
  rw [Complex.sub_im, im_knot, im_knot, ← sub_div] at b
  have b' := b.trans (norm_sub_le_norm_sub_add_norm_sub (knot n j) z (knot n i))
  rw [norm_sub_rev (knot n j) z] at b'
  dsimp only [p]
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.cast_add, Nat.cast_one, neg_sub_neg,
      ← sub_sub]
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    refine (g_step hn' (by linarith)).trans (log_le_log (div_pos (by linarith) hn') ?_)
    rw [mul_comm 2, ← div_div]
    linarith [(abs_le.mp b').2, hmin i hi]
  · subst i
    simpa [g] using log_le_log (exp_pos _) (hz j hj')
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_add, Nat.cast_one,
      sub_sub_sub_cancel_right, show (i : ℝ) + 1 - j - 1 = i - j by ring]
    have hi' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    refine (g_step hn' (by linarith)).trans (log_le_log (div_pos (by linarith) hn') ?_)
    rw [mul_comm 2, ← div_div, ← neg_sub (j : ℝ), neg_div]
    linarith [(abs_le.mp b').1, hmin i hi]

/-- Maximum estimate with controlling values on outer circle and the fence. -/
public theorem estimate (hn : 0 < n) {R L C B : ℝ}
    (hL : 0 ≤ L) (hR : 2 + exp L ≤ R)
    (hC : 0 ≤ C)
    {f : ℂ → ℝ} (hf : Subharmonic f (closedBall 0 R))
    (outer : ∀ z, ‖z‖ = R → f z ≤ B+C)
    (fence : ∀ z, ‖z‖ ≤ R → ∀ i < n, ‖z - knot n i‖ ≤ exp (-(n : ℝ)) → f z ≤ B) :
    L * (f 0 - B) ≤ 6 * C := by
  let score (z : ℂ) := ∑ i ∈ range n, -log ‖z - knot n i‖
  let clear := {z : ℂ | ∀ i < n, exp (-(n : ℝ)) ≤ ‖z - knot n i‖}
  let s := closedBall (0 : ℂ) R ∩ clear
  have hs : IsCompact s := by
    refine (isCompact_closedBall ..).inter_right ?_
    dsimp only [clear]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have test : Subharmonic (fun z => (n * L) * f z + C * score z) s := by
    refine ((hf.mono Set.inter_subset_left).nonneg_mul (by positivity)).add
      ((Subharmonic.sum ?_).nonneg_mul hC)
    intro i hi
    refine Subharmonic.harmonicOnNhd ?_
    intro z hz
    exact ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (norm_pos_iff.mp ((exp_pos _).trans_le (hz.2 i (mem_range.mp hi))))).neg
  have edge (z) (hz : z ∈ frontier s) :
      (n * L) * f z + C * score z ≤ n * L * B + (5*n) * C := by
    have hz' : z ∈ s := hs.isClosed.frontier_subset hz
    have hnz : ‖z‖ ≤ R := by simpa using hz'.1
    rcases hnz.eq_or_lt with h | h
    · have sc : score z ≤ n * -L := by
        simpa using (show score z ≤ ∑ _i ∈ range n, -L from sum_le_sum fun i hi => by
          have hlow : exp L ≤ ‖z - knot n i‖ := by
            linarith [norm_sub_norm_le z (knot n i), norm_knot (mem_range.mp hi)]
          simpa using neg_le_neg (log_le_log (exp_pos _) hlow))
      linear_combination (n*L) * outer z h + C * sc + 5*n * hC
    · have low : f z ≤ B := by
        by_contra! hh
        have all : ∀ i ∈ range n, ∀ᶠ w in 𝓝 z, exp (-(n : ℝ)) ≤ ‖w - knot n i‖ := by
          intro i hi
          have hhi : exp (-(n : ℝ)) < ‖z - knot n i‖ :=
            lt_of_not_ge fun hno => hh.not_ge (fence z hnz i (mem_range.mp hi) hno)
          exact (show ContinuousAt (fun w => ‖w - knot n i‖) z by fun_prop).eventually
            (le_mem_nhds hhi)
        apply hz.2
        apply mem_interior_iff_mem_nhds.mpr
        refine inter_mem (closedBall_mem_nhds_of_mem (by simpa)) ?_
        filter_upwards [(eventually_all_finset _).mpr all] with z hz
        exact fun i hi => hz i (mem_range.mpr hi)
      have sc : score z ≤ 5*n := by
        rw [show score z = _ from sum_neg_distrib ..]
        linarith [fence_log hn hz'.2]
      linear_combination (n*L)*low + C*sc
  by_cases h : (0 : ℂ) ∈ clear
  · have hs0 := test.le_const hs edge 0 ⟨by
      simpa using (show 0 ≤ R by linarith [exp_pos L]), h⟩
    have sc : -(n : ℝ) ≤ score 0 := by
      simpa using (show ∑ _i ∈ range n, (-1:ℝ) ≤ score 0 from sum_le_sum fun i hi => by
        have hp := log_le_sub_one_of_pos ((exp_pos _).trans_le (h i (mem_range.mp hi)))
        rw [zero_sub, norm_neg] at hp ⊢
        linarith [norm_knot (mem_range.mp hi)])
    refine le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by positivity)
    linear_combination hs0 + C*sc
  · simp only [clear, Set.mem_ofPred, not_forall, not_le] at h
    obtain ⟨i, hi, hh⟩ := h
    exact (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr
      (fence 0 (by simp; linarith [exp_pos L]) i hi hh.le))).trans (by positivity)

end
end OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

end

/-!
# The fence maximum principle, macroscopically
-/

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

open Metric Set Filter Real Growth

private theorem choose_max {n : ℕ} (hn : 0 < n) {L R : ℝ} (hL : 0 ≤ L)
    (hR : 2 + exp L ≤ R)
    {p : ℂ → ℝ} (hp : Subharmonic p (closedBall 0 1)) :
    ∃ (w z : ClosedUnitDisc) (j : ℕ), j < n ∧ ‖(R:ℂ) * z - knot n j‖ ≤ exp (-(n : ℝ)) ∧
      L * (p 0 - p z) ≤ 6 * (p w - p z) := by
  have hR' : 0 < R := by linarith [exp_pos L]
  let f (z : ℂ) := p (z / R)
  have hm : MapsTo (fun z : ℂ => z / R) (closedBall 0 R) (closedBall 0 1) := by
    intro z hz
    simpa [norm_div, abs_of_pos hR', div_le_one hR'] using hz
  have hf : Subharmonic f (closedBall 0 R) :=
    hp.comp_analytic (fun _ _ => analyticAt_id.div_const) hm
  let t := closedBall (0 : ℂ) R
  let s := t ∩ ⋃ i : Fin n, closedBall (knot n i) (exp (-(n : ℝ)))
  have ht : IsCompact t := isCompact_closedBall ..
  have hs : IsCompact s := ht.inter_right (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have ne : s.Nonempty := by
    refine ⟨knot n 0, ?_, mem_iUnion.mpr ⟨⟨0, hn⟩, mem_closedBall_self (exp_pos _).le⟩⟩
    simpa [t] using (norm_knot hn).trans (show 2 ≤ R by linarith [exp_pos L])
  obtain ⟨w, hw, mw⟩ := ht.exists_isMaxOn (ne.mono inter_subset_left) hf.continuousOn
  obtain ⟨z, hz, mz⟩ := hs.exists_isMaxOn ne (hf.continuousOn.mono inter_subset_left)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz.2
  refine ⟨⟨_,hm hw⟩, ⟨_,hm hz.1⟩, j, j.isLt, ?_, ?_⟩
  · have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    simpa [mul_div_cancel₀ _ hr, dist_eq_norm] using hj
  rw [show p 0 = f 0 by simp [f]]
  refine estimate hn hL hR (sub_nonneg.mpr (mw hz.1)) hf ?_ ?_
  · intro w' hw'
    rw [add_sub_cancel]
    exact mw (by simpa [t] using hw'.le)
  · intro z' hz' j' hj' hh'
    apply mz
    exact ⟨by simpa [t], mem_iUnion.mpr ⟨⟨j', hj'⟩, by simpa [dist_eq_norm]⟩⟩

variable {ι : Type*}

/--
Maximum principle passes to macroscopic values. If one has a fence bound
`Y` and a global disc bound `C`, this controls the value `X` at the center
in terms of the two bounds and the radius. One may choose different discs
for each radius.
-/
public theorem estimate_subharmonicProfile {u : Ultrafilter ι} {X Y C : RealGerm u}
    {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 2 + exp L ≤ R)
    {f : (ι → ClosedUnitDisc) → RealGerm u}
    (hf : SubharmonicProfile f)
    (center : f (fun _ => ⟨0,by simp⟩) = X)
    (global : ∀ w, 0 ≤ f w ∧ f w ≤ C)
    (fence : ∀ (z : ι → ClosedUnitDisc) (j : ι → ℕ), (∀ i, j i < n i) →
        (∀ i, ‖(R:ℂ) * z i - knot (n i) (j i)‖ ≤ exp (-(n i : ℝ))) → f z ≤ Y) :
    algebraMap ℝ _ L * (X - Y) ≤ 6 * C := by
  obtain ⟨p,hp,he⟩ := hf
  choose w z j hj hj' hj'' using fun i => choose_max (hn i) hL hR (hp i)
  have : algebraMap ℝ _ L * (X - f z) ≤ 6 * (f w - f z) := by
    rw [← center, ← he, ← he, ← he, ← trim_sub, ← trim_sub, ← trim_const_mul,
      ← map_ofNat (algebraMap ℝ (RealGerm u)) 6, ← trim_const_mul]
    exact trim_mono (.of_forall hj'')
  refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (global z).1).trans (global w).2) (by norm_num)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (fence z j hj hj') _) (by positivity)

/-- Discharge the macroscopic maximum estimate when bounds uniform as
radius increases. -/
public theorem estimate_end {u : Ultrafilter ι} {X Y C : RealGerm u}
    (hC : ∃ c : ℝ, C ≤ algebraMap ℝ _ c)
    (h : ∀ L : ℝ, 0 ≤ L → algebraMap ℝ _ L * (X - Y) ≤ 6 * C) :
    ∀ ε > (0 : ℝ), X ≤ Y + algebraMap ℝ _ ε := by
  obtain ⟨c, hc⟩ := hC
  intro ε hε
  let L := (6 * |c| + 1) / ε
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLE : 6*c ≤ L*ε := by
    dsimp only [L]
    rw [div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self c]
  rw [← sub_le_iff_le_add']
  refine le_of_mul_le_mul_left ((h L hL.le).trans ?_) (by positivity)
  rw [← map_mul]
  refine le_trans ?_ ((algebraMap_strictMono _).monotone hLE)
  rw [map_mul, map_ofNat]
  gcongr

end OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence
