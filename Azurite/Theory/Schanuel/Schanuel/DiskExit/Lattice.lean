/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/DiskExit/Lattice.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Lattice
public import Azurite.Theory.Schanuel.Schanuel.CAT.Interpolation
import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.Poisson

set_option linter.all false -- as in the upstream build

section

/-!
# Holomorphic exit disks

A holomorphic disk with nearly maximal boundary second moment has small
root mean square distance to the complement along its boundary. This applies
to bounded planar domains and to domains with a suitable moment bound.
-/

@[expose] public section
noncomputable section

open Metric Set Real

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskExit

/-- Approximation from above on circle by real part. -/
def Approx : Prop :=
  ∀ h : ℂ → ℝ, ContinuousOn h (sphere 0 1) → ∀ ε : ℝ, 0 < ε →
  ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧
    ∀ z ∈ sphere 0 1, h z ≤ (g z).re ∧ (g z).re ≤ h z + ε

private theorem bulge (ha : Approx) {r : ℂ → ℝ} (cr : ContinuousOn r (sphere 0 1))
    (hr : ∀ z ∈ sphere 0 1, 0 < r z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ sphere 0 1, r z ≤ ‖g z‖ ∧ ‖g z‖ ≤ 2 * r z := by
  obtain ⟨p, hp, hp'⟩ := ha (fun z => log (r z))
    (cr.log fun z hz => (hr z hz).ne') (log 2) (log_pos (by norm_num))
  refine ⟨fun z => z * Complex.exp (p z), ?_, by simp, ?_⟩
  · exact fun z hz => analyticAt_id.mul (hp z hz).cexp
  · intro z hz
    rw [norm_mul, Complex.norm_exp, mem_sphere_zero_iff_norm.1 hz, one_mul]
    have h₁ := exp_le_exp.2 (hp' z hz).1
    have h₂ := exp_le_exp.2 (hp' z hz).2
    rw [exp_add, exp_log (hr z hz), exp_log (by norm_num : (0:ℝ) < 2)] at h₂
    rw [exp_log (hr z hz)] at h₁
    exact ⟨h₁, h₂.trans_eq (mul_comm ..)⟩

/-- Boundary bulges do not leave the domain, by maximum modulus. -/
private theorem perturb {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hfU : MapsTo f (closedBall 0 1) U)
    (h : ∀ z ∈ sphere 0 1, ‖g z‖ ≤ 2 * (infDist (f z) Uᶜ / 4)) :
    MapsTo (fun z => f z + g z) (closedBall 0 1) U := by
  intro z hz
  by_contra hz'
  let a := f z + g z
  have ha : a ∈ Uᶜ := hz'
  have hp y (hy : y ∈ closedBall 0 1) : 0 < ‖f y - a‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem (hfU hy) ha))
  have : ‖g z / (f z - a)‖ ≤ 1 / 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (f := fun y => g y / (f y - a)) isBounded_closedBall ?_ ?_ (subset_closure hz)
    · apply DifferentiableOn.diffContOnCl
      rw [isClosed_closedBall.closure_eq]
      exact (hg.div (hf.sub analyticOnNhd_const)
        fun y hy => norm_pos_iff.mp (hp y hy)).differentiableOn
    · intro y hy
      replace hy := frontier_closedBall_subset_sphere hy
      have hy' : infDist (f y) Uᶜ ≤ dist (f y) a := infDist_le_dist_of_mem ha
      rw [dist_eq_norm] at hy'
      rw [norm_div, div_le_iff₀ (hp y (sphere_subset_closedBall hy))]
      linarith [h y hy]
  rw [norm_div, div_le_iff₀ (hp z hz)] at this
  have : ‖f z - a‖ = ‖g z‖ := by simp [a]
  linarith [hp z hz]

private theorem para (x : ℂ) (f g : ℂ → ℂ) (r : ℂ → ℝ)
    (hf : ContinuousOn f (sphere 0 1)) (hg : ContinuousOn g (sphere 0 1))
    (hr : ContinuousOn r (sphere 0 1))
    (h : ∀ z ∈ sphere 0 1, 0 ≤ r z ∧ r z / 4 ≤ ‖g z‖) :
    2 * circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 +
        (1 / 8) * circleAverage (fun z => r z ^ 2) 0 1 ≤
    circleAverage (fun z => ‖f z + g z - x‖ ^ 2) 0 1 +
      circleAverage (fun z => ‖f z + -g z - x‖ ^ 2) 0 1 := by
  have scale (a : ℝ) (p : ℂ → ℝ) :
      a * circleAverage p 0 1 = circleAverage (fun z => a * p z) 0 1 := by
    simpa only [smul_eq_mul] using
      (show a • circleAverage p 0 1 = circleAverage (fun z => a • p z) 0 1
       from circleAverage_fun_smul.symm)
  rw [scale, scale, ← circleAverage_fun_add, ← circleAverage_fun_add]
  · apply circleAverage_mono
    · apply ContinuousOn.circleIntegrable zero_le_one; fun_prop
    · apply ContinuousOn.circleIntegrable zero_le_one; fun_prop
    · rw [abs_one]
      intro z hz
      rw [add_sub_right_comm, add_sub_right_comm (f z) (-g z), ← sub_eq_add_neg,
        parallelogram_law_with_norm ℂ]
      nlinarith [pow_le_pow_left₀ (div_nonneg (h z hz).1 (by norm_num)) (h z hz).2 2]
  all_goals apply ContinuousOn.circleIntegrable zero_le_one; fun_prop

/-- General disk exit lemma. A bound on the boundary second moments
implies the existence of disks with arbitrarily small mean squared
distance from the domain complement on their boundary. -/
theorem Approx.escape (ha : Approx) {U : Set ℂ} (ho : IsOpen U)
    (hu : Uᶜ.Nonempty) (x : ℂ) (hx : x ∈ U) (C : ℝ)
    (hC : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) → f 0 = x →
      MapsTo f (closedBall 0 1) U →
      circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      MapsTo f (closedBall 0 1) U ∧
      circleAverage (fun z => infDist (f z) Uᶜ ^ 2) 0 1 < ε := by
  let S := (fun f => circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1) ''
    {f : ℂ → ℂ | AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      MapsTo f (closedBall 0 1) U}
  have Sne : S.Nonempty :=
    .image _ ⟨fun _ => x, analyticOnNhd_const, rfl, fun _ _ => hx⟩
  have Sb : BddAbove S := ⟨C, by
    rintro _ ⟨f, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact hC f h₁ h₂ h₃⟩
  obtain ⟨_, ⟨f, ⟨hf, hf0, hfU⟩, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup Sne (sub_lt_self _ (show 0 < ε / 16 by positivity))
  refine ⟨f, hf, hf0, hfU, ?_⟩
  have c := hf.continuousOn.mono sphere_subset_closedBall
  have d : ContinuousOn (fun z => infDist (f z) Uᶜ) (sphere 0 1) :=
    (continuous_infDist_pt _).comp_continuousOn c
  obtain ⟨g, hg, hg0, hb⟩ := bulge ha (d.div_const 4) fun z hz =>
    div_pos ((ho.isClosed_compl.notMem_iff_infDist_pos hu).mp
      (not_not_intro (hfU (sphere_subset_closedBall hz)))) (by norm_num)
  have bound (p : ℂ → ℂ) (hp : AnalyticOnNhd ℂ p (closedBall 0 1))
      (hp0 : p 0 = 0) (hp' : ∀ z, ‖p z‖ = ‖g z‖) :
      circleAverage (fun z => ‖f z + p z - x‖ ^ 2) 0 1 ≤ sSup S := by
    refine le_csSup Sb ⟨_, ⟨hf.add hp, ?_, perturb hf hp hfU ?_⟩, rfl⟩
    · simp [hf0, hp0]
    · exact fun z hz => (hp' z).trans_le (hb z hz).2
  have hpara := para x f g _ c
    (hg.continuousOn.mono sphere_subset_closedBall) d
    fun z hz => ⟨infDist_nonneg, (hb z hz).1⟩
  linarith [bound g hg hg0 (fun _ => rfl),
    bound (fun z => -g z) hg.neg (by simp [hg0]) (fun z => norm_neg _)]

/-- Bounded-domain case. -/
theorem Approx.escape_of_bounded (ha : Approx) {U : Set ℂ} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (x : ℂ) (hx : x ∈ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      MapsTo f (closedBall 0 1) U ∧
      circleAverage (fun z => infDist (f z) Uᶜ ^ 2) 0 1 < ε := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall x
  refine ha.escape ho ?_ x hx (r^2) ?_ ε hε
  · refine ⟨x + ((r + 1 : ℝ) : ℂ), fun h => ?_⟩
    have := mem_closedBall.mp (hr h)
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self (r + 1)]
  · intro f hf _ hU
    have c := (hf.continuousOn.mono sphere_subset_closedBall).sub
      (continuousOn_const (c := x))
    refine circleAverage_mono_on_of_le_circle
      ((c.norm.pow (2 : ℕ)).circleIntegrable zero_le_one) ?_
    rw [abs_one]
    intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [← dist_eq_norm]; exact hr (hU (sphere_subset_closedBall hz))) _

open InnerProductSpace
open scoped ComplexConjugate

/-- Quadratic correction identity. -/
private theorem correction (a : ℝ) (w x : ℂ) :
    a * 2 * w.im ^ 2 +
      ((a : ℂ) * (w ^ 2 - 2 * w * conj x) + ((a * ‖x‖ ^ 2 : ℝ) : ℂ)).re =
      a * ‖w - x‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, pow_two w, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The boundary displacement second-moment bound from a potential. -/
theorem secondMoment {f F : ℂ → ℂ} {x : ℂ} {Y M : ℝ} (hY : 0 < Y)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hfx : f 0 = x)
    (hF : Differentiable ℂ F)
    (hb : ∀ z ∈ closedBall 0 1,
      F (f z) ≠ 0 ∧ |log ‖F (f z)‖ - π * (f z).im ^ 2 / Y| ≤ M) :
    circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 ≤ (4 / π) * Y * M := by
  let a := π / (2 * Y)
  let p (w : ℂ) :=
    (a : ℂ) * (w ^ 2 - 2 * w * conj x) + ((a * ‖x‖ ^ 2 : ℝ) : ℂ)
  have hp (w : ℂ) : AnalyticAt ℂ p w := by dsimp [p]; fun_prop
  let H z := log ‖F (f z)‖ + (p (f z)).re
  have hH : HarmonicOnNhd H (closedBall 0 1) := by
    intro z hz
    exact (((hF.analyticAt (f z)).comp (hf z hz)).harmonicAt_log_norm
      (hb z hz).1).add (((hp _).comp (hf z hz)).harmonicAt_re)
  have gap z (hz : z ∈ closedBall 0 1) :
      |H z - a * ‖f z - x‖ ^ 2| ≤ M := by
    dsimp [H]
    rw [← correction, add_sub_add_right_eq_sub]
    convert (hb z hz).2 using 4
    dsimp [a]
    ring
  have cH := (hH.continuousOn.mono sphere_subset_closedBall)
  have : 0 < a := by dsimp [a]; positivity
  apply le_of_mul_le_mul_left _ this
  calc
    _ = circleAverage (fun z => a • (‖f z - x‖ ^ 2)) 0 1 := by
      rw [circleAverage_fun_smul]
      rfl
    _ ≤ circleAverage (fun z => H z + M) 0 1 := by
      have cf := hf.continuousOn.mono sphere_subset_closedBall
      apply circleAverage_mono
      · apply ContinuousOn.circleIntegrable zero_le_one; fun_prop
      · apply ContinuousOn.circleIntegrable zero_le_one; fun_prop
      · rw [abs_one]
        intro z hz
        rw [smul_eq_mul]
        linarith [(abs_le.mp (gap z (sphere_subset_closedBall hz))).1]
    _ = H 0 + M := by
      rw [circleAverage_fun_add (cH.circleIntegrable zero_le_one)
        (continuousOn_const.circleIntegrable zero_le_one),
        InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_one]), circleAverage_const]
    _ ≤ M + M := by
      apply add_le_add_left
      simpa [hfx] using (abs_le.mp (gap 0 (by simp))).2
    _ = _ := by
      dsimp [a]
      field_simp
      ring

variable {ι : Type*}

/-- Continuous penalty, ≥ 1 if not within distance `2r` of any knot. -/
def charge (knot : ι → ℂ) (r : ℝ) (x : ℂ) : ℝ :=
  (r^2)⁻¹ * (infDist x {y | r < infDist y (range knot)}ᶜ) ^ 2

theorem continuous_charge (knot : ι → ℂ) (r : ℝ) : Continuous (charge knot r) :=
  continuous_const.mul ((continuous_infDist_pt _).pow 2)

theorem charge_nonneg (knot : ι → ℂ) (r : ℝ) (x : ℂ) : 0 ≤ charge knot r x := by
  unfold charge
  positivity

private theorem has_hole [Nonempty ι] (knot : ι → ℂ) {r : ℝ} (hr : 0 < r) :
    Set.Nonempty {y | r < infDist y (range knot)}ᶜ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨knot i, fun h => hr.asymm (by
    simpa [infDist_zero_of_mem (mem_range_self i)]
      using (show r < infDist (knot i) (range knot) from h))⟩

theorem charge_lt [Nonempty ι] {knot : ι → ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ}
    (h : charge knot r x < 1) : ∃ i, dist x (knot i) < 2 * r := by
  rw [charge, inv_mul_lt_iff₀ (by positivity), mul_one] at h
  replace h := lt_of_pow_lt_pow_left₀ 2 hr.le h
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff (has_hole knot hr)).mp h
  have hy' : infDist y (range knot) ≤ r := le_of_not_gt hy
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (infDist_lt_iff (range_nonempty knot)).mp
    (hy'.trans_lt (show r < 2 * r - dist x y by linarith))
  exact ⟨i, (dist_triangle x y _).trans_lt (by linarith)⟩

/-- DiskExit disks at hole radius `r`, with second-moment budget `B`. -/
def Disks (knot : ι → ℂ) (r B : ℝ) : Prop :=
  ∀ (x : ℂ) (ε : ℝ), 0 < ε →
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
      (∀ z ∈ closedBall 0 1, ∀ i,
        min r (dist x (knot i)) ≤ dist (f z) (knot i)) ∧
      circleAverage (fun z => ‖f z - x‖ ^ 2) 0 1 ≤ B ∧
      circleAverage (fun z => charge knot r (f z)) 0 1 < ε

theorem Disks.mono {knot : ι → ℂ} {r B B' : ℝ} (h : Disks knot r B) (hb : B ≤ B') :
    Disks knot r B' := by
  intro x ε he
  obtain ⟨f, ha, h0, hmin, hB, hε⟩ := h x ε he
  exact ⟨f, ha, h0, hmin, hB.trans hb, hε⟩

theorem Approx.disks (ha : Approx) [Nonempty ι] {knot : ι → ℂ} {r Y M : ℝ}
    (hr : 0 < r) (hY : 0 < Y) (hM : 0 ≤ M) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hb : ∀ w : ℂ, (∀ i, r ≤ dist w (knot i)) →
      F w ≠ 0 ∧ |log ‖F w‖ - π * w.im ^ 2 / Y| ≤ M) :
    Disks knot r ((4 / π) * Y * M) := by
  intro x ε hε
  let U := {w | r < infDist w (range knot)}
  by_cases hx : x ∈ U
  · have ho : IsOpen U := isOpen_lt continuous_const (continuous_infDist_pt _)
    have hu w (hw : w ∈ U) i : r ≤ dist w (knot i) :=
      le_trans (le_of_lt hw) (infDist_le_dist_of_mem (mem_range_self i))
    have bound f (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hf0 : f 0 = x)
        (hfU : MapsTo f (closedBall 0 1) U) :=
      secondMoment hY hf hf0 hF fun z hz => hb (f z) (hu _ (hfU hz))
    obtain ⟨f, hf, hf0, hfU, hfε⟩ :=
      ha.escape ho (has_hole knot hr) x hx _ bound (r^2 * ε) (by positivity)
    refine ⟨f, hf, hf0, fun z hz i => (min_le_left ..).trans (hu _ (hfU hz) i),
      bound _ hf hf0 hfU, ?_⟩
    change circleAverage (fun z => (r^2)⁻¹ • (infDist (f z) Uᶜ)^2) 0 1 < ε
    rw [circleAverage_fun_smul, smul_eq_mul, inv_mul_lt_iff₀ (by positivity)]
    exact hfε
  · have hx' : charge knot r x = 0 := by
      rw [charge, infDist_zero_of_mem hx]; ring
    refine ⟨fun _ => x, analyticOnNhd_const, rfl, fun _ _ _ => min_le_right _ _, ?_, ?_⟩
    · rw [circleAverage_const, sub_self, norm_zero, sq, mul_zero]; positivity
    · rwa [circleAverage_const, hx']

end OAI.NumberTheory.Transcendence.Schanuel.DiskExit
end
end

end

/-!
# Exit disks for elliptic lattices

A finite collection of disks shares a continuous bound on the error at
the boundary. Interpolation gives a continuous loop from the chosen
lattice points and a fallback value.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskExit

open EllipticTwist CAT Metric Real MeasureTheory Filter
open scoped UpperHalfPlane Topology unitInterval

def Elliptic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ r : ℝ, 0 < r →
    Disks (lat τ) r (C * τ.im * (τ.im + |log r|))

theorem approx : Approx := by
  intro h ch ε he
  obtain ⟨f, hf, he⟩ := poisson.exists_analytic zero_lt_one ch he
  exact ⟨f, hf, fun z hz => ⟨(he z hz).1.le, (he z hz).2.le⟩⟩

theorem Elliptic.of_estimates : Potential → Elliptic := by
  rintro ⟨C, hC, h⟩
  refine ⟨(4/π)*(C+1), by positivity, ?_⟩
  intro τ hτ r hr
  have hi := τ.im_pos
  obtain ⟨f, hf, he⟩ := h τ hτ
  refine (approx.disks hr hi (by positivity) hf fun w hw => he w r hr hw).mono ?_
  calc
    _ ≤ _ * _ * ((C+1) * (τ.im + |log r|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [abs_nonneg (log r)]
    _ = _ := by ring

theorem lat_sep {τ : ℍ} (hτ : 1/2 ≤ τ.im) {m n : IntRow} (hne : m ≠ n) :
    1/2 ≤ dist (lat τ m) (lat τ n) := by
  simpa only [sub_eq_add_neg, lat_add, lat_neg, dist_eq_norm]
    using norm_lat hτ (sub_ne_zero.mpr hne)

/-- Finite simultaneous family of exit disks. -/
structure SimultaneousExit (X : Type*) (τ : ℍ) (r : ℝ) (x : X → ℂ) (B ε : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero : d 0 = x
  lower (z : ℂ) (hz : z ∈ closedBall 0 1) (i : X) (m : IntRow) :
    min r (dist (x i) (lat τ m)) ≤ dist (d z i) (lat τ m)
  moment (i : X) : ∫ z : Circle, ‖d z i - x i‖ ^ 2 ∂circleMeasure ≤ B
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  continuous_q : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  n : Circle → X → IntRow
  near (z : Circle) : q z < 1 → ∀ i, dist (d z i) (lat τ (n z i)) < 2 * r
  stable (z : Circle) : q z < 1 → ∀ᶠ w in 𝓝 z, n w = n z

variable {X : Type*} {τ : ℍ} {r : ℝ} {x : X → ℂ} {B ε : ℝ}

private theorem contB {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Continuous (fun z : Circle => f z) :=
  h.continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem Disks.cast [Finite X] (h : Disks (lat τ) r B)
    (hτ : 1/2 ≤ τ.im) (hr : 0 < r) (hr' : r ≤ 1/8) (x : X → ℂ) (he : 0 < ε) :
    Nonempty (SimultaneousExit X τ r x B ε) := by
  classical
  let := Fintype.ofFinite X
  let δ := ε / (Fintype.card X + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose f hol zero lower moment small using fun i => h (x i) _ hδ
  simp only [avg_eq_integral_one] at moment small
  let g (i : X) (z : Circle) := charge (lat τ) r (f i z)
  let q (z : Circle) := ∑ i, g i z
  have gp i z : 0 ≤ g i z := charge_nonneg ..
  have gc i : Continuous (g i) := (continuous_charge ..).comp (contB (hol i))
  have qc : Continuous q := continuous_finsetSum _ fun _ _ => gc _
  have pick (z : Circle) (i : X) :
      ∃ m, q z < 1 → dist (f i z) (lat τ m) < 2 * r := by
    by_cases hz : q z < 1
    · have : g i z ≤ q z :=
        Finset.single_le_sum (f := fun j => g j z) (fun j _ => gp j z)
          (Finset.mem_univ _)
      obtain ⟨m, hm⟩ := charge_lt hr (this.trans_lt hz)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose n hn using pick
  refine ⟨⟨fun z i => f i z, hol, funext zero, fun z hz i => lower i z hz, moment,
    q, (fun z => Finset.sum_nonneg fun i _ => gp i z), qc, ?_, n,
    fun z hz i => hn z i hz, ?_⟩⟩
  · unfold q
    rw [integral_finsetSum _ fun i _ => loop_integrable (gc i)]
    calc
      _ ≤ ∑ _i : X, δ := Finset.sum_le_sum fun i _ => (small i).le
      _ ≤ ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [δ]
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro z hz
    have : ∀ᶠ w : Circle in 𝓝 z, ∀ i, dist (f i w) (lat τ (n z i)) < 2 * r :=
      eventually_all.mpr fun i =>
        ((contB (hol i)).dist continuous_const).continuousAt.eventually
          (gt_mem_nhds (hn z i hz))
    filter_upwards [this, qc.continuousAt.eventually (gt_mem_nhds hz)] with w h hq
    funext i
    by_contra ne
    have := (lat_sep hτ ne).trans (dist_triangle _ (f i w) _)
    rw [dist_comm _ (f i w)] at this
    linarith [hn w i hq, h i]

namespace SimultaneousExit

variable (P : SimultaneousExit X τ r x B ε)

theorem continuous_d (i : X) : Continuous (fun z : Circle => P.d z i) :=
  contB (P.hol i)

/-- Blend from successful knot state to fallback as failure charge rises. -/
def t (z : Circle) : I := Set.projIcc 0 1 zero_le_one (4 * P.q z - 1)

theorem continuous_t : Continuous P.t :=
  continuous_projIcc.comp ((continuous_const.mul P.continuous_q).sub continuous_const)

theorem t_zero (z : Circle) (h : P.q z ≤ 1/4) : P.t z = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

theorem t_one (z : Circle) (h : 1/2 ≤ P.q z) : P.t z = 1 :=
  Set.projIcc_of_right_le _ (by linarith)

variable {Y Z : Type*} [MetricSpace Y] [Space Y] [MetricSpace Z] [Space Z]

/-- Continuous loop of knot states, with fallback, blended by a chord. -/
def loop (hit : (X → IntRow) → Y) (miss : Y) : C(Circle, Y) where
  toFun z := chord (hit (P.n z)) miss (P.t z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : P.q z < 1
    · have c : Continuous (fun w => chord (hit (P.n z)) miss (P.t w)) :=
        continuous_chord continuous_const continuous_const P.continuous_t
      apply c.continuousAt.congr
      filter_upwards [P.stable z hz] with w hw
      rw [hw]
    · apply (continuousAt_const (y := miss)).congr
      filter_upwards [P.continuous_q.continuousAt.eventually
        (lt_mem_nhds (show 1/2 < P.q z by linarith))] with w hw
      rw [P.t_one w hw.le, chord_one]

variable {hit : (X → IntRow) → Y} {miss : Y} {z : Circle}

theorem loop_apply :
    P.loop hit miss z = chord (hit (P.n z)) miss (P.t z) := rfl

theorem of_loop₂ {hit' : (X → IntRow) → Z} {miss' : Z} {R : Y → Z → Prop}
    (hc : ∀ {a b : Y} {c d : Z}, R a c → R b d → ∀ u : I,
      R (chord a b u) (chord c d u))
    (hh : P.q z < 1 → R (hit (P.n z)) (hit' (P.n z)))
    (hm : 1/4 < P.q z → R miss miss') :
    R (P.loop hit miss z) (P.loop hit' miss' z) := by
  rw [loop_apply, loop_apply]
  rcases le_or_gt (P.q z) (1/4) with h | h
  · rw [P.t_zero z h, chord_zero, chord_zero]
    exact hh (by linarith)
  by_cases h' : P.q z < 1
  · exact hc (hh h') (hm h) _
  rw [P.t_one z (by linarith), chord_one, chord_one]
  exact hm h

theorem of_loop {R : Y → Prop} (hc : Geoconvex {y | R y})
    (hh : P.q z < 1 → R (hit (P.n z))) (hm : 1/4 < P.q z → R miss) :
    R (P.loop hit miss z) :=
  P.of_loop₂ (hit' := hit) (miss' := miss) (R := fun y _ => R y)
    (fun ha hb => hc ha hb) hh hm

theorem loop_mem {s : Set Y} (hc : Geoconvex s)
    (hh : P.q z < 1 → hit (P.n z) ∈ s) (hm : 1/4 < P.q z → miss ∈ s) :
    P.loop hit miss z ∈ s :=
  P.of_loop (R := fun y => y ∈ s) hc hh hm

end SimultaneousExit

end OAI.NumberTheory.Transcendence.Schanuel.DiskExit
