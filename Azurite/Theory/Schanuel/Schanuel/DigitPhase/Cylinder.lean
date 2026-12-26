/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/DigitPhase/Cylinder.lean`),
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.all false -- as in the upstream build

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open Complex Filter Metric Set InnerProductSpace
open scoped Topology

local notation "Re" => Complex.re

private abbrev tube (R : ℝ) : Set ℂ := {z | R ≤ ‖exp z - 1‖}

private theorem wrap_exp (z : ℂ) : exp (log (exp z)) = exp z :=
  Complex.exp_log (Complex.exp_ne_zero z)

private theorem re_lift (z : ℂ) : Re (log (exp z)) = Re z := by
  rw [log_re, norm_exp, Real.log_exp]

private theorem lift_le (z : ℂ) : ‖log (exp z)‖ ≤ |Re z| + Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [re_lift, log_im]
  gcongr
  exact abs_arg_le_pi _

private theorem nonpos_on_tube {f : ℂ → ℝ} {R C : ℝ} (hR : 0 < R)
    (h : Subharmonic f (tube R)) (per : ∀ z, f (log (exp z)) = f z)
    (edge : ∀ z, R = ‖exp z - 1‖ → f z ≤ 0)
    (far : ∀ z ∈ tube R, C ≤ |Re z| → f z ≤ 0) :
    ∀ z ∈ tube R, f z ≤ 0 := by
  by_contra! ⟨w, hw, hfw⟩
  have hT : IsClosed (tube R) := isClosed_le (by fun_prop) (by fun_prop)
  let K := tube R ∩ (Icc (-C) C ×ℂ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).inter_left hT
  have mem (y) (hy : y ∈ tube R) (hr : |Re y| < C) : log (exp y) ∈ K :=
    ⟨by simpa [tube, wrap_exp] using hy, Complex.mem_reProdIm.mpr
      ⟨abs_le.mp (re_lift y ▸ hr.le), log_im (exp y) ▸ ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩⟩⟩
  have hr : |Re w| < C := not_le.mp fun h' => (far w hw h').not_gt hfw
  obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn ⟨_, mem w hw hr⟩ (h.continuousOn.mono inter_subset_left)
  have pos : 0 < f z := hfw.trans_le ((per w).symm.trans_le (hm (mem w hw hr)))
  have top (y) (hy : y ∈ tube R) : f y ≤ f z := by
    rcases le_or_gt C |Re y| with h' | h'
    · linarith [far y hy h']
    · exact (per y).symm.trans_le (hm (mem y hy h'))
  have hS : IsClopen (tube R ∩ f ⁻¹' {f z}) := ⟨h.continuousOn.preimage_isClosed_of_isClosed hT
    isClosed_singleton, isOpen_iff_mem_nhds.mpr fun x ⟨hx, e⟩ => ?_⟩
  · refine hR.not_ge (by simpa [tube] using ((isClopen_iff.mp hS).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨z, hz.1, rfl⟩)).ge (mem_univ 0) |>.1)
  have hn : tube R ∈ 𝓝 x := Filter.mem_of_superset ((isOpen_lt continuous_const
    (by fun_prop : Continuous fun y => ‖exp y - 1‖)).mem_nhds
    (hx.lt_of_ne fun h' => (edge x h').not_gt (e ▸ pos))) fun _ h => h.le
  exact inter_mem hn ((h.of_localMax (mem_interior_iff_mem_nhds.mpr hn)
    (Filter.mem_of_superset hn fun y hy => (top y hy).trans e.ge)).mono fun _ hy => hy.trans e)

private def wall (R : ℝ) (z : ℂ) : ℝ :=
  2 * (Real.log ‖exp z - 1‖ - Real.log R + 1) - Re z

private theorem wall_harmonic {R : ℝ} (hR : 0 < R) :
    HarmonicOnNhd (wall R) (tube R) := by
  intro z hz
  have hp : HarmonicAt (fun t => Real.log ‖exp t - 1‖) z :=
    AnalyticAt.harmonicAt_log_norm (by fun_prop) (norm_pos_iff.mp (hR.trans_le hz))
  exact (((hp.sub (harmonicAt_const (Real.log R))).add
    (harmonicAt_const 1)).const_smul (c := 2)).sub analyticAt_id.harmonicAt_re

private theorem wall_ge {R : ℝ} (hR : 0 < R) (hs : R ≤ 1)
    (z : ℂ) (hz : z ∈ tube R) : |Re z| ≤ wall R z := by
  change R ≤ ‖exp z - 1‖ at hz
  have hc : ‖exp z‖ * R ≤ ‖exp z - 1‖ * 2 := by
    calc
      _ ≤ (‖exp z - 1‖ + 1) * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        simpa using norm_add_le (exp z - 1) 1
      _ ≤ _ := by nlinarith [norm_nonneg (exp z - 1)]
  rw [norm_exp] at hc
  have hc' := Real.log_le_log (mul_pos (Real.exp_pos _) hR) hc
  rw [Real.log_mul (by positivity) hR.ne', Real.log_exp,
    Real.log_mul (hR.trans_le hz).ne' (by norm_num)] at hc'
  unfold wall
  rw [abs_le]
  constructor <;> linarith [Real.log_le_log hR hz,
    Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]

/-- On the cylindrical imaginary-axis circle we are controlled by the value
on a small disk, plus (growth slope) times (log inverse radius), regardless of
additive growth constant. -/
theorem corona {f : ℂ → ℝ}
    (h : Subharmonic f univ) (per : ∀ z w, exp z = exp w → f z = f w)
    {b : ℝ} (hb : 0 < b) (growth : ∃ C, ∀ z, f z ≤ C + b * ‖z‖)
    {R D : ℝ} (hR : 0 < R) (hs : R ≤ 1 / 2) (small : ∀ z, ‖z‖ ≤ 2 * R → f z ≤ D) :
    ∀ z, Re z = 0 → f z ≤ D + 4 * b * (2 - Real.log R) := by
  obtain ⟨C, hC⟩ := growth
  have near (z : ℂ) (hz : ‖exp z - 1‖ ≤ R) : f z ≤ D := by
    have := Complex.norm_log_one_add_half_le_self (z := exp z - 1) (by linarith)
    rw [add_sub_cancel, ← per _ _ (wrap_exp z)] at *
    exact small _ (by linarith)
  have ge (z : ℂ) (hz : z ∈ tube R) := wall_ge hR (by linarith) z hz
  have key := nonpos_on_tube (f := fun z => f z - D - 2 * b * wall R z)
    (C := (C + b * Real.pi - D) / b) hR
    (((h.mono (subset_univ _)).add (Subharmonic.harmonicOnNhd
      (((wall_harmonic hR).const_smul (c := -2 * b)).sub (harmonicOnNhd_const D)))).congr
      fun z _ => by simp [sub_eq_add_neg, mul_comm, add_assoc, add_comm])
    (fun z => by simp [wall, wrap_exp, re_lift, per _ _ (wrap_exp z)])
    (fun z hz => by nlinarith [near z hz.ge, ge z hz.le, abs_nonneg (Re z)])
    (fun z hz hC' => by nlinarith [lift_le z, ge z hz, (div_le_iff₀ hb).mp hC',
      (per _ _ (wrap_exp z) ▸ hC (log (exp z)))])
  intro z hz
  by_cases hzt : z ∈ tube R
  · have h1 := key z hzt
    have h2 : ‖exp z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_exp, hz])
    have h3 := Real.log_le_sub_one_of_pos (hR.trans_le hzt)
    simp only [wall, hz] at h1
    nlinarith
  · nlinarith [near z (not_le.mp hzt).le, Real.log_nonpos hR.le (by linarith)]

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
