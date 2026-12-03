/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section5Rectangle
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Zeros in a rectangle

`docs/schneider_beta_plan.md`, plan Y (P2, P4).

* `bRect p q`: the boundary of the rectangle.
* **`rectBoundary_deriv_eq_zero`**: the integral of a derivative around a rectangle vanishes
  (hence integration by parts on the closed contour); only holomorphy near the boundary is
  needed.
* **`rectBoundary_mul_logDeriv`**: for `m`, `w` holomorphic near a closed rectangle, `m` without
  zeros on its boundary, `∮ w·m'/m = 2πi·Σ n_z·w(z)` over the zeros `z` of `m` inside, `n_z`
  their orders.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology

/-- The closed rectangle with corners `p`, `q`. -/
def cRect (p q : ℂ) : Set ℂ := {z : ℂ | z.re ∈ Icc p.re q.re ∧ z.im ∈ Icc p.im q.im}

/-- The open rectangle with corners `p`, `q`. -/
def oRect (p q : ℂ) : Set ℂ := {z : ℂ | p.re < z.re ∧ z.re < q.re ∧ p.im < z.im ∧ z.im < q.im}

theorem oRect_subset_cRect (p q : ℂ) : oRect p q ⊆ cRect p q :=
  fun _ h => ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩

theorem isCompact_cRect (p q : ℂ) : IsCompact (cRect p q) :=
  (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Icc p.re q.re ×ℂ Icc p.im q.im))

/-- The boundary of the rectangle with corners `p`, `q`. -/
def bRect (p q : ℂ) : Set ℂ := cRect p q \ oRect p q

theorem isOpen_oRect (p q : ℂ) : IsOpen (oRect p q) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

theorem isCompact_bRect (p q : ℂ) : IsCompact (bRect p q) :=
  (isCompact_cRect p q).diff (isOpen_oRect p q)

theorem hor_mem_bRect {p q : ℂ} (hy : p.im ≤ q.im) {y : ℝ} (h : y = p.im ∨ y = q.im)
    {x : ℝ} (hx : x ∈ Icc p.re q.re) : (x : ℂ) + y * I ∈ bRect p q := by
  refine ⟨⟨by simpa using hx, ?_⟩, fun ho => ?_⟩
  · rcases h with rfl | rfl
    · simpa using hy
    · simpa using hy
  · have h1 : p.im < ((x : ℂ) + y * I).im := ho.2.2.1
    have h2 : ((x : ℂ) + y * I).im < q.im := ho.2.2.2
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1 h2
    rcases h with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2

theorem ver_mem_bRect {p q : ℂ} (hx : p.re ≤ q.re) {x : ℝ} (h : x = p.re ∨ x = q.re)
    {y : ℝ} (hy : y ∈ Icc p.im q.im) : (x : ℂ) + y * I ∈ bRect p q := by
  refine ⟨⟨?_, by simpa using hy⟩, fun ho => ?_⟩
  · rcases h with rfl | rfl
    · simpa using hx
    · simpa using hx
  · have h1 : p.re < ((x : ℂ) + y * I).re := ho.1
    have h2 : ((x : ℂ) + y * I).re < q.re := ho.2.1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at h1 h2
    rcases h with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2

/-- **The integral of a derivative around a rectangle vanishes.** -/
theorem rectBoundary_deriv_eq_zero {H : ℂ → ℂ} {p q : ℂ} (hx : p.re ≤ q.re) (hy : p.im ≤ q.im)
    {V : Set ℂ} (hV : IsOpen V) (hrect : bRect p q ⊆ V) (hH : DifferentiableOn ℂ H V) :
    rectBoundary (deriv H) p q = 0 := by
  have hd : ∀ z ∈ bRect p q, HasDerivAt H (deriv H z) z := fun z hz =>
    (hH.differentiableAt (hV.mem_nhds (hrect hz))).hasDerivAt
  have hc : ContinuousOn (deriv H) V := (hH.deriv hV).continuousOn
  have hmemH : ∀ (y : ℝ), (y = p.im ∨ y = q.im) → ∀ x ∈ uIcc p.re q.re,
      (x : ℂ) + y * I ∈ bRect p q := by
    intro y hy' x hx'
    rw [uIcc_of_le hx] at hx'
    exact hor_mem_bRect hy hy' hx'
  have hmemV : ∀ (x : ℝ), (x = p.re ∨ x = q.re) → ∀ y ∈ uIcc p.im q.im,
      (x : ℂ) + y * I ∈ bRect p q := by
    intro x hx' y hy'
    rw [uIcc_of_le hy] at hy'
    exact ver_mem_bRect hx hx' hy'
  -- horizontal sides
  have hhor : ∀ y : ℝ, (y = p.im ∨ y = q.im) → ∫ x : ℝ in p.re..q.re, deriv H (x + y * I)
      = H (q.re + y * I) - H (p.re + y * I) := by
    intro y hy'
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => H (x + y * I)) (fun x hx' => ?_) ?_
    · have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have := HasDerivAt.scomp x (hd _ (hmemH y hy' x hx')) h1
      simpa [Function.comp_def] using this
    · have hcomp : ContinuousOn (fun x : ℝ => deriv H (x + y * I)) (uIcc p.re q.re) :=
        hc.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).continuousOn
          fun x hx' => hrect (hmemH y hy' x hx')
      exact hcomp.intervalIntegrable
  -- vertical sides
  have hver : ∀ x : ℝ, (x = p.re ∨ x = q.re) → I • ∫ y : ℝ in p.im..q.im, deriv H (x + y * I)
      = H (x + q.im * I) - H (x + p.im * I) := by
    intro x hx'
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => H (x + y * I)) (fun y hy' => ?_) ?_
    · have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
      have := HasDerivAt.scomp y (hd _ (hmemV x hx' y hy')) h1
      simpa [Function.comp_def] using this
    · have hcomp : ContinuousOn (fun y : ℝ => deriv H (x + y * I)) (uIcc p.im q.im) :=
        hc.comp (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + y * I).continuousOn
          fun y hy' => hrect (hmemV x hx' y hy')
      have hsm : ContinuousOn (fun y : ℝ => I • deriv H (x + y * I)) (uIcc p.im q.im) := by
        simp only [smul_eq_mul]
        exact continuousOn_const.mul hcomp
      exact hsm.intervalIntegrable
  unfold rectBoundary
  rw [hhor p.im (Or.inl rfl), hhor q.im (Or.inr rfl), hver q.re (Or.inr rfl),
    hver p.re (Or.inl rfl)]
  ring

/-- Radii isolating the points of a finite subset of an open set. -/
theorem exists_radii_of_isOpen {V : Set ℂ} (hV : IsOpen V) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ V) :
    ∃ R : ℂ → ℝ, ∀ s ∈ S, 0 < R s ∧ ball s (R s) ⊆ V ∧ ∀ t ∈ S, t ≠ s → R s ≤ dist t s := by
  have h : ∀ s ∈ S, ∃ r > 0, ball s r ⊆ V \ (↑S \ {s}) := by
    intro s hs
    have ho : IsOpen (V \ ((↑S : Set ℂ) \ {s})) := hV.sdiff (S.finite_toSet.sdiff).isClosed
    exact Metric.isOpen_iff.mp ho s ⟨hS s hs, fun h => h.2 rfl⟩
  choose! R hR0 hRb using h
  refine ⟨R, fun s hs => ⟨hR0 s hs, fun z hz => (hRb s hs hz).1, fun t ht hne => ?_⟩⟩
  by_contra hlt
  push Not at hlt
  exact (hRb s hs (mem_ball.mpr hlt)).2 ⟨ht, hne⟩

/-- **The weighted number of zeros in a rectangle.** -/
theorem rectBoundary_mul_logDeriv {m w : ℂ → ℂ} {p q : ℂ} (hx : p.re < q.re) (hy : p.im < q.im)
    {V : Set ℂ} (hV : IsOpen V) (hrect : cRect p q ⊆ V) (hm : DifferentiableOn ℂ m V)
    (hw : DifferentiableOn ℂ w V) {Z : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ oRect p q ∧ m z = 0)
    (hbd : ∀ z ∈ cRect p q, m z = 0 → z ∈ oRect p q)
    (htop : ∀ z ∈ Z, analyticOrderAt m z ≠ ⊤) :
    rectBoundary (fun z => w z * (deriv m z / m z)) p q
      = 2 * π * I * ∑ z ∈ Z, ((analyticOrderAt m z).toNat : ℂ) * w z := by
  have han : AnalyticOnNhd ℂ m V := hm.analyticOnNhd hV
  -- a neighbourhood of the rectangle without further zeros
  have hloc : ∀ x ∈ cRect p q, ∃ r > 0, ball x r ⊆ V ∧ ∀ z ∈ ball x r, m z = 0 → z = x := by
    intro x hx'
    have hxV := hrect hx'
    by_cases h0 : m x = 0
    · have hxZ : x ∈ Z := (hZ x).mpr ⟨hbd x hx' h0, h0⟩
      have hev : ∀ᶠ z in 𝓝[≠] x, m z ≠ 0 := by
        rcases (han x hxV).eventually_eq_zero_or_eventually_ne_zero with h | h
        · exact absurd (analyticOrderAt_eq_top.mpr h) (htop x hxZ)
        · exact h
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r₁, hr₁, h1⟩ := hev
      obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.mp hV x hxV
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_right _ _)).trans h2,
        fun z hz hz0 => ?_⟩
      by_contra hne
      exact h1 (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)) hne hz0
    · have hcont : ContinuousAt m x := (hm.differentiableAt (hV.mem_nhds hxV)).continuousAt
      have hev : ∀ᶠ z in 𝓝 x, m z ≠ 0 := hcont.eventually_ne h0
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r₁, hr₁, h1⟩ := hev
      obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.mp hV x hxV
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_right _ _)).trans h2,
        fun z hz hz0 => ?_⟩
      exact absurd hz0 (h1 (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)))
  choose! r hr0 hrV hrz using hloc
  obtain ⟨W, hWdef⟩ : ∃ W : Set ℂ, W = ⋃ x ∈ cRect p q, ball x (r x) := ⟨_, rfl⟩
  have hWo : IsOpen W := by
    rw [hWdef]
    exact isOpen_biUnion fun x _ => isOpen_ball
  have hWV : W ⊆ V := by
    rw [hWdef]
    exact iUnion₂_subset fun x hx' => hrV x hx'
  have hrW : cRect p q ⊆ W := fun x hx' => by
    rw [hWdef]
    exact mem_biUnion hx' (mem_ball_self (hr0 x hx'))
  have hWzero : ∀ z ∈ W, m z = 0 → z ∈ Z := by
    intro z hz hz0
    rw [hWdef] at hz
    obtain ⟨x, hx', hzx⟩ := mem_iUnion₂.mp hz
    have := hrz x hx' z hzx hz0
    subst this
    exact (hZ z).mpr ⟨hbd z hx' hz0, hz0⟩
  have hZW : ∀ s ∈ Z, s ∈ W := fun s hs => hrW (oRect_subset_cRect p q ((hZ s).mp hs).1)
  obtain ⟨R, hR⟩ := exists_radii_of_isOpen hWo Z hZW
  have hfd : DifferentiableOn ℂ (fun z => w z * (deriv m z / m z)) (W \ ↑Z) := by
    intro z hz
    have hzV := hWV hz.1
    have hz0 : m z ≠ 0 := fun h => hz.2 (hWzero z hz.1 h)
    exact ((hw.differentiableAt (hV.mem_nhds hzV)).mul
      (((hm.deriv hV).differentiableAt (hV.mem_nhds hzV)).div
        (hm.differentiableAt (hV.mem_nhds hzV)) hz0)).differentiableWithinAt
  have key := rectBoundary_eq_sum_residues hx hy hWo hrW
    (fun s hs => ((hZ s).mp hs).1) hfd R hR
  rw [key]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨hR0, hRb, hRd⟩ := hR s hs
  have hsV : s ∈ V := hWV (hZW s hs)
  obtain ⟨h, hh, hh0, hfac⟩ := exists_factor_of_analyticOrderAt (han s hsV) (htop s hs)
  have hann : annulus s 0 (R s) ⊆ W := fun z hz =>
    hRb (by rw [mem_ball, dist_eq_norm]; exact hz.2)
  refine residue_mul_logDeriv_of_differentiableOn hR0 (hm.mono (hann.trans hWV))
    (fun z hz h0 => ?_) (hw.mono (hRb.trans hWV)) hh hh0 hfac
  have hzZ : z ∈ Z := hWzero z (hann hz) h0
  have hne : z ≠ s := by
    rintro rfl
    have := hz.1
    simp at this
  have := hRd z hzZ hne
  rw [dist_eq_norm] at this
  linarith [hz.2]

end Azurite.Fermat
