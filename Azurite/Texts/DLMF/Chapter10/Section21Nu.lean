/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Cross
public import Azurite.Texts.DLMF.Chapter10.Section21Mono
public import Azurite.Texts.DLMF.Chapter10.Section18Joint

@[expose] public section

/-!
# DLMF 10.21.17–10.21.18: derivatives of the zeros with respect to `ν`

Let `c(ν) > 0` be a zero of `𝒞_ν(x) = J_ν(x)cos πt + Y_ν(x)sin πt` (10.21.4), continuous in `ν`. Since
`(J_μ, Y_μ)(c(μ))` is orthogonal to `(cos πt, sin πt)`,
`(J_μY_ν − Y_μJ_ν)(c(μ)) = −(Y_μ cos πt − J_μ sin πt)(c(μ)) · 𝒞_ν(c(μ))`. Dividing by `μ − ν` and letting
`μ → ν` (`tendsto_besselCross_div`, Wronskian) gives **10.21.17**, for every real `ν`; the same argument with
`J′_μY′_ν − Y′_μJ′_ν` gives **10.21.18**.

"Any positive zero is definable as a continuous and increasing function of `ν`" is
`dlmf_10_21_iv_exists`, `dlmf_10_21_iv_exists_deriv` (from `exists_continuous_zero`). For `ν ≥ 0` the
global branches `ρ_ν(t)`, `σ_ν(t)` are continuous and strictly increasing in `ν`; so are `j_{ν,m}`, `y_{ν,m}`,
`j′_{ν,m}`, `y′_{ν,m}` (`dlmf_10_21_iv_increasing`).
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Generic lemmas -/

/-- If `f(c(μ))` times a nonvanishing factor is `−S(μ)` and `S(μ)/(μ − ν) → s`, then `c` is
differentiable at `ν`. -/
theorem hasDerivAt_zero_of_cross {c f S l : ℝ → ℝ} {ν f' l₀ s : ℝ} (hc : ContinuousAt c ν)
    (hf : HasDerivAt f f' (c ν)) (h0 : f (c ν) = 0) (hS : ∀ᶠ μ in 𝓝[≠] ν, S μ = -(l μ * f (c μ)))
    (hl : Tendsto l (𝓝[≠] ν) (𝓝 l₀)) (hs : Tendsto (fun μ => S μ / (μ - ν)) (𝓝[≠] ν) (𝓝 s))
    (hne : l₀ * f' ≠ 0) : HasDerivAt c (-s / (l₀ * f')) ν := by
  have hq : Tendsto (fun μ => dslope f (c ν) (c μ)) (𝓝[≠] ν) (𝓝 f') := by
    have h1 : ContinuousAt (dslope f (c ν)) (c ν) := continuousAt_dslope_same.2 hf.differentiableAt
    have h2 := h1.tendsto.comp (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {ν}ᶜ)))
    rwa [dslope_same, hf.deriv] at h2
  have hlq := hl.mul hq
  refine hasDerivAt_iff_tendsto_slope.2 ((hs.neg.div hlq hne).congr' ?_)
  filter_upwards [hS, hlq.eventually_ne hne, self_mem_nhdsWithin] with μ h1 h2 h3
  have h4 : μ - ν ≠ 0 := sub_ne_zero.2 h3
  have h5 := sub_smul_dslope f (c ν) (c μ)
  rw [h0, sub_zero, smul_eq_mul] at h5
  change -(S μ / (μ - ν)) / (l μ * dslope f (c ν) (c μ)) = _
  obtain ⟨h6, h7⟩ := mul_ne_zero_iff.1 h2
  rw [h1, ← h5, slope_def_field]
  field_simp

/-- Implicit function theorem for a continuous `F(ν, x)` with `∂F/∂x ≠ 0`, monotone version: the zero
`x₀` of `F(ν₀, ·)` continues to a continuous zero `c(ν)`, inside any prescribed neighbourhood. -/
theorem exists_continuous_zero {F F' : ℝ × ℝ → ℝ} {ν₀ x₀ : ℝ} (h0 : F (ν₀, x₀) = 0)
    (hd : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν₀, x₀), HasDerivAt (fun x => F (p.1, x)) (F' p) p.2 ∧ ContinuousAt F p)
    (hF' : ContinuousAt F' (ν₀, x₀)) (hne : F' (ν₀, x₀) ≠ 0) {P : ℝ × ℝ → Prop}
    (hP : ∀ᶠ p in 𝓝 (ν₀, x₀), P p) : ∃ ε > 0, ∃ c : ℝ → ℝ, c ν₀ = x₀ ∧
      ContinuousOn c (Ioo (ν₀ - ε) (ν₀ + ε)) ∧
      ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), F (ν, c ν) = 0 ∧ P (ν, c ν) := by
  wlog hpos : 0 < F' (ν₀, x₀) generalizing F F'
  · obtain ⟨ε, hε, c, h1, h2, h3⟩ := this (F := fun p => -F p) (F' := fun p => -F' p) (by simp [h0])
      (hd.mono fun p hp => ⟨hp.1.neg, hp.2.neg⟩) hF'.neg (neg_ne_zero.2 hne)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hne))
    exact ⟨ε, hε, c, h1, h2, fun ν hν => ⟨neg_eq_zero.1 (h3 ν hν).1, (h3 ν hν).2⟩⟩
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff.1
    (hd.and ((hF'.eventually (eventually_gt_nhds hpos)).and hP))
  set s := r / 2 with hs
  have hs0 : 0 < s := by positivity
  have hB : ∀ ν x, |ν - ν₀| ≤ s → |x - x₀| ≤ s →
      (HasDerivAt (fun x => F (ν, x)) (F' (ν, x)) x ∧ ContinuousAt F (ν, x)) ∧ 0 < F' (ν, x) ∧ P (ν, x) :=
    fun ν x h1 h2 => by
      have hd : dist ((ν, x) : ℝ × ℝ) (ν₀, x₀) < r := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (h1.trans_lt (by linarith)) (h2.trans_lt (by linarith))
      exact hbox hd
  have hmono : ∀ ν, |ν - ν₀| ≤ s → StrictMonoOn (fun x => F (ν, x)) (Icc (x₀ - s) (x₀ + s)) := fun ν hν => by
    have hx : ∀ x ∈ Icc (x₀ - s) (x₀ + s), |x - x₀| ≤ s := fun x hx => abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x h => (hB ν x hν (hx x h)).1.1.continuousAt.continuousWithinAt) fun x h => ?_
    rw [interior_Icc] at h
    have h' := hB ν x hν (hx x (Ioo_subset_Icc_self h))
    rw [h'.1.1.deriv]; exact h'.2.1
  have hcν : ∀ ν x, |ν - ν₀| ≤ s → |x - x₀| ≤ s → ContinuousAt (fun ν => F (ν, x)) ν := fun ν x h1 h2 =>
    ContinuousAt.comp (g := F) (f := fun ν => (ν, x)) (hB ν x h1 h2).1.2 (by fun_prop)
  have hz : |ν₀ - ν₀| ≤ s := by simp [hs0.le]
  have e1 : |x₀ - s - x₀| ≤ s := by rw [show x₀ - s - x₀ = -s by ring, abs_neg, abs_of_pos hs0]
  have e2 : |x₀ + s - x₀| ≤ s := by rw [show x₀ + s - x₀ = s by ring, abs_of_pos hs0]
  have m0 : x₀ ∈ Icc (x₀ - s) (x₀ + s) := ⟨by linarith, by linarith⟩
  have ml : x₀ - s ∈ Icc (x₀ - s) (x₀ + s) := ⟨le_rfl, by linarith⟩
  have mr : x₀ + s ∈ Icc (x₀ - s) (x₀ + s) := ⟨by linarith, le_rfl⟩
  have hL : F (ν₀, x₀ - s) < 0 := h0 ▸ hmono ν₀ hz ml m0 (by linarith)
  have hR : 0 < F (ν₀, x₀ + s) := h0 ▸ hmono ν₀ hz m0 mr (by linarith)
  obtain ⟨ε', hε', hnear⟩ := Metric.eventually_nhds_iff.1
    (((hcν ν₀ _ hz e1).eventually (eventually_lt_nhds hL)).and
      ((hcν ν₀ _ hz e2).eventually (eventually_gt_nhds hR)))
  set ε := min ε' s with hε
  have hε0 : 0 < ε := lt_min hε' hs0
  have hI : ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), |ν - ν₀| < ε := fun ν hν =>
    abs_lt.2 ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hIs : ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), |ν - ν₀| ≤ s := fun ν hν =>
    (hI ν hν).le.trans (min_le_right _ _)
  have hex : ∀ ν, ∃ x, ν ∈ Ioo (ν₀ - ε) (ν₀ + ε) → x ∈ Ioo (x₀ - s) (x₀ + s) ∧ F (ν, x) = 0 := fun ν => by
    by_cases hν : ν ∈ Ioo (ν₀ - ε) (ν₀ + ε)
    · obtain ⟨h1, h2⟩ := hnear (y := ν) (by
        rw [Real.dist_eq]; exact (hI ν hν).trans_le (min_le_left _ _))
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (f := fun x => F (ν, x)) (by linarith : x₀ - s ≤ x₀ + s)
        (fun x hx => (hB ν x (hIs ν hν)
          (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1.1.continuousAt.continuousWithinAt)
        (mem_Ioo.2 ⟨h1, h2⟩)
      exact ⟨x, fun _ => ⟨hx, hx0⟩⟩
    · exact ⟨0, fun h => absurd h hν⟩
  choose c hc using hex
  have hν₀ : ν₀ ∈ Ioo (ν₀ - ε) (ν₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε0, c, ?_, fun ν₁ hν₁ => ContinuousAt.continuousWithinAt ?_, fun ν hν => ⟨(hc ν hν).2, ?_⟩⟩
  · exact (hmono ν₀ hz).injOn (Ioo_subset_Icc_self (hc ν₀ hν₀).1) m0 ((hc ν₀ hν₀).2.trans h0.symm)
  · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc ν₁ hν₁
    rw [Metric.continuousAt_iff']
    intro δ hδ
    obtain ⟨η, hη0, hηδ, hη1, hη2⟩ : ∃ η > 0, η < δ ∧ η < c ν₁ - (x₀ - s) ∧ η < x₀ + s - c ν₁ := by
      obtain ⟨η, h1, h2⟩ := exists_between (lt_min hδ (lt_min (sub_pos.2 hc1) (sub_pos.2 hc2)))
      obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
      exact ⟨η, h1, h3, (lt_min_iff.1 h4).1, (lt_min_iff.1 h4).2⟩
    have mc : c ν₁ ∈ Icc (x₀ - s) (x₀ + s) := ⟨hc1.le, hc2.le⟩
    have m1 : c ν₁ - η ∈ Icc (x₀ - s) (x₀ + s) := ⟨by linarith, by linarith⟩
    have m2 : c ν₁ + η ∈ Icc (x₀ - s) (x₀ + s) := ⟨by linarith, by linarith⟩
    have hab : ∀ x ∈ Icc (x₀ - s) (x₀ + s), |x - x₀| ≤ s := fun x hx =>
      abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have s1 : F (ν₁, c ν₁ - η) < 0 := hc3 ▸ hmono ν₁ (hIs _ hν₁) m1 mc (by linarith)
    have s2 : 0 < F (ν₁, c ν₁ + η) := hc3 ▸ hmono ν₁ (hIs _ hν₁) mc m2 (by linarith)
    filter_upwards [(hcν ν₁ _ (hIs _ hν₁) (hab _ m1)).eventually (eventually_lt_nhds s1),
      (hcν ν₁ _ (hIs _ hν₁) (hab _ m2)).eventually (eventually_gt_nhds s2),
      Ioo_mem_nhds hν₁.1 hν₁.2] with ν t1 t2 hν
    obtain ⟨hcν1, hcν2⟩ := hc ν hν
    have hm := hmono ν (hIs _ hν)
    have g1 : c ν₁ - η < c ν := (hm.lt_iff_lt m1 (Ioo_subset_Icc_self hcν1)).1 (by simpa only [hcν2] using t1)
    have g2 : c ν < c ν₁ + η := (hm.lt_iff_lt (Ioo_subset_Icc_self hcν1) m2).1 (by simpa only [hcν2] using t2)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨⟨hc1, hc2⟩, -⟩ := hc ν hν
    exact (hB ν _ (hIs ν hν) (abs_le.2 ⟨by linarith, by linarith⟩)).2.2

/-- A level curve `Θ(ν, ρ(ν)) = k` of a jointly continuous function, strictly increasing in `x > a(ν)`,
is continuous. -/
theorem continuousOn_level {Θ : ℝ × ℝ → ℝ} {ρ a : ℝ → ℝ} {k : ℝ} {D : Set ℝ} (hD : D ⊆ Ici 0)
    (ha : Continuous a) (ha0 : ∀ ν ∈ D, 0 ≤ a ν) (hΘ : ContinuousOn Θ (Ici 0 ×ˢ Ioi 0))
    (hm : ∀ ν ∈ D, StrictMonoOn (fun x => Θ (ν, x)) (Ioi (a ν)))
    (hρ : ∀ ν ∈ D, a ν < ρ ν ∧ Θ (ν, ρ ν) = k) : ContinuousOn ρ D := by
  intro ν₀ hν₀
  obtain ⟨h1, h2⟩ := hρ ν₀ hν₀
  rw [Metric.continuousWithinAt_iff']
  intro δ hδ
  obtain ⟨η, hη0, hη⟩ := exists_between (lt_min hδ (sub_pos.2 h1))
  obtain ⟨hηδ, hη1⟩ := lt_min_iff.1 hη
  have hal : a ν₀ < ρ ν₀ - η := by linarith
  have hpos : 0 < ρ ν₀ - η := (ha0 ν₀ hν₀).trans_lt hal
  have hcν : ∀ x, 0 < x → ContinuousWithinAt (fun ν => Θ (ν, x)) D ν₀ := fun x hx =>
    ContinuousWithinAt.comp (g := Θ) (f := fun ν => (ν, x)) (hΘ (ν₀, x) ⟨hD hν₀, hx⟩)
      (by fun_prop) fun ν hν => ⟨hD hν, hx⟩
  have s1 : Θ (ν₀, ρ ν₀ - η) < k := h2 ▸ hm ν₀ hν₀ (mem_Ioi.2 hal) (mem_Ioi.2 h1) (by linarith)
  have s2 : k < Θ (ν₀, ρ ν₀ + η) := h2 ▸ hm ν₀ hν₀ (mem_Ioi.2 h1) (mem_Ioi.2 (by linarith)) (by linarith)
  filter_upwards [(hcν _ hpos).eventually (eventually_lt_nhds s1),
    (hcν (ρ ν₀ + η) (by linarith)).eventually (eventually_gt_nhds s2),
    (ha.continuousWithinAt (s := D) (x := ν₀)).eventually (eventually_lt_nhds hal), self_mem_nhdsWithin]
    with ν t1 t2 t3 hν
  obtain ⟨r1, r2⟩ := hρ ν hν
  have g1 := ((hm ν hν).lt_iff_lt (mem_Ioi.2 t3) (mem_Ioi.2 r1)).1 (by simpa only [r2] using t1)
  have t4 : a ν < ρ ν₀ + η := by linarith
  have g2 := ((hm ν hν).lt_iff_lt (mem_Ioi.2 r1) (mem_Ioi.2 t4)).1 (by simpa only [r2] using t2)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Joint continuity of `J_ν(x)`, `Y_ν(x)` and their derivatives -/

theorem continuousAt_besselJYr₂ {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun p : ℝ × ℝ => besselJr p.1 p.2) p ∧
      ContinuousAt (fun p : ℝ × ℝ => besselYr p.1 p.2) p := by
  have hm : ((p.1 : ℂ), (p.2 : ℂ)) ∈ {q : ℂ × ℂ | 0 < q.2.re} := by simpa using hp
  have ho : IsOpen {q : ℂ × ℂ | 0 < q.2.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hc : ContinuousAt (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) p := by fun_prop
  exact ⟨Complex.continuous_re.continuousAt.comp (ContinuousAt.comp
      (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (g := fun q : ℂ × ℂ => besselJ q.1 q.2)
      (continuousOn_besselJ₂.continuousAt (ho.mem_nhds hm)) hc),
    Complex.continuous_re.continuousAt.comp (ContinuousAt.comp
      (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (g := fun q : ℂ × ℂ => besselY q.1 q.2)
      (continuousOn_besselY₂.continuousAt (ho.mem_nhds hm)) hc)⟩

theorem continuousAt_besselJYrD₂ {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun p : ℝ × ℝ => besselJrD p.1 p.2) p ∧
      ContinuousAt (fun p : ℝ × ℝ => besselYrD p.1 p.2) p := by
  have hs : ContinuousAt (fun p : ℝ × ℝ => (p.1 + 1, p.2)) p := by fun_prop
  have hq : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) p :=
    continuousAt_fst.div continuousAt_snd hp.ne'
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.2 := continuousAt_snd.eventually (eventually_gt_nhds hp)
  constructor
  · refine ((hq.mul (continuousAt_besselJYr₂ hp).1).sub (ContinuousAt.comp
      (g := fun p : ℝ × ℝ => besselJr p.1 p.2) (continuousAt_besselJYr₂ (p := (p.1 + 1, p.2)) hp).1 hs)).congr ?_
    filter_upwards [hev] with q hq' using (deriv_besselJ_re q.1 hq').symm
  · refine ((hq.mul (continuousAt_besselJYr₂ hp).2).sub (ContinuousAt.comp
      (g := fun p : ℝ × ℝ => besselYr p.1 p.2) (continuousAt_besselJYr₂ (p := (p.1 + 1, p.2)) hp).2 hs)).congr ?_
    filter_upwards [hev] with q hq' using (deriv_besselY_re q.1 hq').symm

/-! ### Real cylinder functions -/

theorem cylR_eq (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    cylR ν t x = besselJr ν x * Real.cos (π * t) + besselYr ν x * Real.sin (π * t) := by
  rw [cylR, cylinderCt_re_ofReal ν t hx, Complex.ofReal_re]

/-- `𝒞′_ν(x)` on the positive axis. -/
noncomputable def cylRD (ν t x : ℝ) : ℝ :=
  besselJrD ν x * Real.cos (π * t) + besselYrD ν x * Real.sin (π * t)

theorem hasDerivAt_cylR' (ν t : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (cylR ν t) (cylRD ν t x) x := by
  refine (((hasDerivAt_besselJr (ν := ν) hx).mul_const (Real.cos (π * t))).add
    ((hasDerivAt_besselYr (ν := ν) hx).mul_const (Real.sin (π * t)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with u hu using cylR_eq ν t hu

theorem hasDerivAt_cylRD (ν t : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (cylRD ν t)
    (-(besselJrD ν x / x + (1 - ν ^ 2 / x ^ 2) * besselJr ν x) * Real.cos (π * t) +
      -(besselYrD ν x / x + (1 - ν ^ 2 / x ^ 2) * besselYr ν x) * Real.sin (π * t)) x :=
  ((hasDerivAt_besselJrD (ν := ν) hx).mul_const _).add ((hasDerivAt_besselYrD (ν := ν) hx).mul_const _)

theorem deriv_cylinderCt_eq_zero_iff (ν t : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (cylinderCt ν t) x = 0 ↔ cylRD ν t x = 0 := by
  rw [(hasDerivAt_cylinderCt_ofReal ν t hx).deriv]
  have e : deriv (besselJ ν) x * Real.cos (π * t) + deriv (besselY ν) x * Real.sin (π * t) =
      ((cylRD ν t x : ℝ) : ℂ) := by
    have hj : deriv (besselJ ν) x = (besselJrD ν x : ℂ) :=
      Complex.ext (by simp [besselJrD]) (by simp [deriv_besselJ_ofReal_im ν hx])
    have hy : deriv (besselY ν) x = (besselYrD ν x : ℂ) :=
      Complex.ext (by simp [besselYrD]) (by simp [deriv_besselY_ofReal_im ν hx])
    rw [hj, hy, cylRD, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [e, Complex.ofReal_eq_zero]

/-! ### 10.21.17 -/

theorem crossInt_17 (ν x : ℝ) : crossInt 0 1 0 (2 * ν) x =
    ∫ t in Ioi (0 : ℝ), besselKr 0 (2 * x * Real.sinh t) * Real.exp (-(2 * ν * t)) := by
  rw [crossInt]; refine integral_congr_ae (Eventually.of_forall fun t => ?_); simp

theorem crossInt_18 (ν x : ℝ) : crossInt (x ^ 2) (-ν ^ 2) 0 (2 * ν) x =
    ∫ t in Ioi (0 : ℝ), (x ^ 2 * Real.cosh (2 * t) - ν ^ 2) * besselKr 0 (2 * x * Real.sinh t) *
      Real.exp (-(2 * ν * t)) := by
  rw [crossInt]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [neg_mul, ← sub_eq_add_neg]

/-- **DLMF 10.21.17**: `dc/dν = 2c∫₀^∞ K₀(2c sinh t)e^{−2νt} dt` for a positive zero `c = c(ν)` of
`𝒞_ν`, continuous in `ν`; every real `ν`. -/
theorem dlmf_10_21_17 {ν t : ℝ} {c : ℝ → ℝ} (hc : ContinuousAt c ν) (hpos : 0 < c ν)
    (h0 : ∀ᶠ μ in 𝓝 ν, cylinderCt μ t (c μ) = 0) :
    HasDerivAt c (2 * c ν * ∫ t in Ioi (0 : ℝ), besselKr 0 (2 * c ν * Real.sinh t) *
      Real.exp (-(2 * ν * t))) ν := by
  set C := Real.cos (π * t)
  set S := Real.sin (π * t)
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hct : Tendsto c (𝓝[≠] ν) (𝓝 (c ν)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun μ : ℝ => μ) (𝓝[≠] ν) (𝓝 ν) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := hid.prodMk_nhds hct
  have hz : ∀ {μ x : ℝ}, 0 < x → cylinderCt μ t x = 0 → besselJr μ x * C + besselYr μ x * S = 0 :=
    fun hx h => by rw [← cylR_eq _ t hx]; exact (cylR_eq_zero_iff _ t hx).2 h
  have hν0 := hz hpos h0.self_of_nhds
  have hW := besselJr_wronskian (ν := ν) hpos
  have hl : (besselYr ν (c ν) * C - besselJr ν (c ν) * S) * cylRD ν t (c ν) = -(2 / (π * c ν)) := by
    rw [← hW, cylRD]
    linear_combination (besselYrD ν (c ν) * C - besselJrD ν (c ν) * S) * hν0 -
      (besselJr ν (c ν) * besselYrD ν (c ν) - besselYr ν (c ν) * besselJrD ν (c ν)) * hSC
  have hπ := Real.pi_pos
  have h := hasDerivAt_zero_of_cross (S := fun μ => besselCross μ ν (c μ))
    (l := fun μ => besselYr μ (c μ) * C - besselJr μ (c μ) * S)
    (l₀ := besselYr ν (c ν) * C - besselJr ν (c ν) * S) hc (hasDerivAt_cylR' ν t hpos)
    ((cylR_eq_zero_iff _ t hpos).2 h0.self_of_nhds) ?_ ?_ (tendsto_besselCross_div hpos hct) (by
      rw [hl]; exact neg_ne_zero.2 (by positivity))
  · refine h.congr_deriv ?_
    rw [hl, crossInt_17]; field_simp; ring
  · filter_upwards [hct.eventually (eventually_gt_nhds hpos), nhdsWithin_le_nhds h0] with μ h1 h2
    have h3 := hz h1 h2
    rw [cylR_eq ν t h1, besselCross]
    linear_combination (besselYr ν (c μ) * C - besselJr ν (c μ) * S) * h3 -
      (besselJr μ (c μ) * besselYr ν (c μ) - besselYr μ (c μ) * besselJr ν (c μ)) * hSC
  · exact (((continuousAt_besselJYr₂ (p := (ν, c ν)) hpos).2.tendsto.comp hp).mul_const _).sub
      (((continuousAt_besselJYr₂ (p := (ν, c ν)) hpos).1.tendsto.comp hp).mul_const _)

/-- **DLMF 10.21.18**: `dc′/dν = (2c′/(c′² − ν²))∫₀^∞ (c′² cosh 2t − ν²)K₀(2c′ sinh t)e^{−2νt} dt` for a
zero `c′ > |ν|` of `𝒞′_ν`, continuous in `ν` (only `c′² ≠ ν²`, `c′ > 0` is needed here). -/
theorem dlmf_10_21_18 {ν t : ℝ} {c : ℝ → ℝ} (hc : ContinuousAt c ν) (hpos : 0 < c ν)
    (hcν : c ν ^ 2 - ν ^ 2 ≠ 0) (h0 : ∀ᶠ μ in 𝓝 ν, deriv (cylinderCt μ t) (c μ) = 0) :
    HasDerivAt c (2 * c ν / (c ν ^ 2 - ν ^ 2) * ∫ t in Ioi (0 : ℝ),
      (c ν ^ 2 * Real.cosh (2 * t) - ν ^ 2) * besselKr 0 (2 * c ν * Real.sinh t) *
        Real.exp (-(2 * ν * t))) ν := by
  set C := Real.cos (π * t) with hC
  set S := Real.sin (π * t) with hS
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hct : Tendsto c (𝓝[≠] ν) (𝓝 (c ν)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun μ : ℝ => μ) (𝓝[≠] ν) (𝓝 ν) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := hid.prodMk_nhds hct
  have hz : ∀ {μ x : ℝ}, 0 < x → deriv (cylinderCt μ t) x = 0 → besselJrD μ x * C + besselYrD μ x * S = 0 :=
    fun hx h => (deriv_cylinderCt_eq_zero_iff _ t hx).1 h
  have hν0 := hz hpos h0.self_of_nhds
  have hW := besselJr_wronskian (ν := ν) hpos
  have hx0 := hpos.ne'
  have hπ := Real.pi_pos
  have hl : (besselYrD ν (c ν) * C - besselJrD ν (c ν) * S) *
      (-(besselJrD ν (c ν) / c ν + (1 - ν ^ 2 / c ν ^ 2) * besselJr ν (c ν)) * C +
      -(besselYrD ν (c ν) / c ν + (1 - ν ^ 2 / c ν ^ 2) * besselYr ν (c ν)) * S) =
        -((c ν ^ 2 - ν ^ 2) / c ν ^ 2 * (2 / (π * c ν))) := by
    rw [← hW, show (c ν ^ 2 - ν ^ 2) / c ν ^ 2 = 1 - ν ^ 2 / c ν ^ 2 by field_simp]
    generalize 1 - ν ^ 2 / c ν ^ 2 = q
    have e1 : ∀ u : ℝ, u / c ν = u * (c ν)⁻¹ := fun u => div_eq_mul_inv _ _
    rw [e1, e1]
    generalize (c ν)⁻¹ = w
    generalize besselJrD ν (c ν) = J' at *
    generalize besselYrD ν (c ν) = Y' at *
    generalize besselJr ν (c ν) = J at *
    generalize besselYr ν (c ν) = Y at *
    linear_combination (-(Y' * C - J' * S) * w - q * (Y * C - J * S)) * hν0 -
      q * (J * Y' - Y * J') * hSC
  have h := hasDerivAt_zero_of_cross (S := fun μ => besselCrossD μ ν (c μ))
    (l := fun μ => besselYrD μ (c μ) * C - besselJrD μ (c μ) * S)
    (l₀ := besselYrD ν (c ν) * C - besselJrD ν (c ν) * S) hc (hasDerivAt_cylRD ν t hpos)
    ((deriv_cylinderCt_eq_zero_iff _ t hpos).1 h0.self_of_nhds) ?_ ?_ (tendsto_besselCrossD_div hpos hct) (by
      rw [hl]; exact neg_ne_zero.2 (mul_ne_zero (div_ne_zero hcν (by positivity)) (by positivity)))
  · refine h.congr_deriv ?_
    have e : ∀ T x E : ℝ, x ≠ 0 → E ≠ 0 →
        -(4 / π * T / x ^ 2) / -(E / x ^ 2 * (2 / (π * x))) = 2 * x / E * T := fun T x E h1 h2 => by
      field_simp; ring
    rw [← hC, ← hS, hl, crossInt_18]
    exact e _ _ _ hx0 hcν
  · filter_upwards [hct.eventually (eventually_gt_nhds hpos), nhdsWithin_le_nhds h0] with μ h1 h2
    have h3 := hz h1 h2
    rw [cylRD, besselCrossD, ← hC, ← hS]
    linear_combination (besselYrD ν (c μ) * C - besselJrD ν (c μ) * S) * h3 -
      (besselJrD μ (c μ) * besselYrD ν (c μ) - besselYrD μ (c μ) * besselJrD ν (c μ)) * hSC
  · exact (((continuousAt_besselJYrD₂ (p := (ν, c ν)) hpos).2.tendsto.comp hp).mul_const _).sub
      (((continuousAt_besselJYrD₂ (p := (ν, c ν)) hpos).1.tendsto.comp hp).mul_const _)

/-! ### Positivity -/

theorem dcdnu_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < 2 * x * ∫ t in Ioi (0 : ℝ), besselKr 0 (2 * x * Real.sinh t) * Real.exp (-(2 * ν * t)) := by
  rw [← crossInt_17]
  have := crossInt_pos (a := 0) (b := 1) (fun t _ => by simp) (δ := 0) (by simp) (2 * ν) hx
  positivity

theorem dcddnu_pos {ν x : ℝ} (hx : |ν| < x) :
    0 < 2 * x / (x ^ 2 - ν ^ 2) * ∫ t in Ioi (0 : ℝ), (x ^ 2 * Real.cosh (2 * t) - ν ^ 2) *
      besselKr 0 (2 * x * Real.sinh t) * Real.exp (-(2 * ν * t)) := by
  have hx0 : 0 < x := (abs_nonneg ν).trans_lt hx
  have h2 : 0 < x ^ 2 - ν ^ 2 := sub_pos.2 (sq_lt_sq.2 (by rwa [abs_of_pos hx0]))
  rw [← crossInt_18]
  have := crossInt_pos (a := x ^ 2) (b := -ν ^ 2) (fun t _ => by
    nlinarith [Real.one_le_cosh (2 * t), sq_nonneg x]) (δ := 0) (by simp) (2 * ν) hx0
  positivity

/-! ### Continuous branches, every real `ν` -/

/-- **§10.21(iv)**: any positive zero `x₀` of `𝒞_{ν₀}` (real `ν₀`) is the value of a continuous, increasing
zero `c(ν)` of `𝒞_ν` near `ν₀`, whose derivative is given by 10.21.17. -/
theorem dlmf_10_21_iv_exists {ν₀ t x₀ : ℝ} (hx₀ : 0 < x₀) (h0 : cylinderCt ν₀ t x₀ = 0) :
    ∃ ε > 0, ∃ c : ℝ → ℝ, c ν₀ = x₀ ∧ ContinuousOn c (Ioo (ν₀ - ε) (ν₀ + ε)) ∧
      StrictMonoOn c (Ioo (ν₀ - ε) (ν₀ + ε)) ∧
      ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), 0 < c ν ∧ cylinderCt ν t (c ν) = 0 ∧
        HasDerivAt c (2 * c ν * ∫ t in Ioi (0 : ℝ), besselKr 0 (2 * c ν * Real.sinh t) *
          Real.exp (-(2 * ν * t))) ν := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν₀, x₀), 0 < p.2 :=
    continuousAt_snd.eventually (eventually_gt_nhds hx₀)
  have hdne : cylRD ν₀ t x₀ ≠ 0 := fun h => by
    refine cylinderC_deriv_ne_zero (A := (Real.cos (π * t) : ℂ)) (B := (Real.sin (π * t) : ℂ)) ?_ ν₀
      (ofReal_mem_slitPlane_pos hx₀) h0 ((deriv_cylinderCt_eq_zero_iff ν₀ t hx₀).2 h)
    by_contra hne
    push Not at hne
    have := Real.sin_sq_add_cos_sq (π * t)
    rw [Complex.ofReal_eq_zero.1 hne.1, Complex.ofReal_eq_zero.1 hne.2] at this
    norm_num at this
  obtain ⟨ε, hε, c, h1, h2, h3⟩ := exists_continuous_zero (F := fun p => cylR p.1 t p.2)
    (F' := fun p => cylRD p.1 t p.2) ((cylR_eq_zero_iff ν₀ t hx₀).2 h0) (by
      filter_upwards [hev, hev.eventually_nhds] with p hp hp'
      have hc : ContinuousAt (fun p : ℝ × ℝ => besselJr p.1 p.2 * Real.cos (π * t) +
          besselYr p.1 p.2 * Real.sin (π * t)) p :=
        ((continuousAt_besselJYr₂ hp).1.mul_const _).add ((continuousAt_besselJYr₂ hp).2.mul_const _)
      refine ⟨hasDerivAt_cylR' p.1 t hp, hc.congr ?_⟩
      filter_upwards [hp'] with q hq using (cylR_eq q.1 t hq).symm)
    (((continuousAt_besselJYrD₂ (p := (ν₀, x₀)) hx₀).1.mul_const _).add
      ((continuousAt_besselJYrD₂ (p := (ν₀, x₀)) hx₀).2.mul_const _)) hdne hev
  have h4 : ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), 0 < c ν ∧ cylinderCt ν t (c ν) = 0 := fun ν hν =>
    ⟨(h3 ν hν).2, (cylR_eq_zero_iff ν t (h3 ν hν).2).1 (h3 ν hν).1⟩
  have h5 : ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), HasDerivAt c (2 * c ν * ∫ t in Ioi (0 : ℝ),
      besselKr 0 (2 * c ν * Real.sinh t) * Real.exp (-(2 * ν * t))) ν := fun ν hν =>
    dlmf_10_21_17 (t := t) (h2.continuousAt (Ioo_mem_nhds hν.1 hν.2)) (h4 ν hν).1 (by
      filter_upwards [Ioo_mem_nhds hν.1 hν.2] with μ hμ using (h4 μ hμ).2)
  refine ⟨ε, hε, c, h1, h2, strictMonoOn_of_deriv_pos (convex_Ioo _ _) h2 fun ν hν => ?_,
    fun ν hν => ⟨(h4 ν hν).1, (h4 ν hν).2, h5 ν hν⟩⟩
  rw [interior_Ioo] at hν
  rw [(h5 ν hν).deriv]; exact dcdnu_pos ν (h4 ν hν).1

/-- **§10.21(iv)**, derivative: any zero `x₀ > |ν₀|` of `𝒞′_{ν₀}` is the value of a continuous, increasing zero
`c′(ν) > |ν|` of `𝒞′_ν` near `ν₀`, whose derivative is given by 10.21.18. -/
theorem dlmf_10_21_iv_exists_deriv {ν₀ t x₀ : ℝ} (hx₀ : |ν₀| < x₀)
    (h0 : deriv (cylinderCt ν₀ t) x₀ = 0) :
    ∃ ε > 0, ∃ c : ℝ → ℝ, c ν₀ = x₀ ∧ ContinuousOn c (Ioo (ν₀ - ε) (ν₀ + ε)) ∧
      StrictMonoOn c (Ioo (ν₀ - ε) (ν₀ + ε)) ∧
      ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), |ν| < c ν ∧ deriv (cylinderCt ν t) (c ν) = 0 ∧
        HasDerivAt c (2 * c ν / (c ν ^ 2 - ν ^ 2) * ∫ t in Ioi (0 : ℝ),
          (c ν ^ 2 * Real.cosh (2 * t) - ν ^ 2) * besselKr 0 (2 * c ν * Real.sinh t) *
            Real.exp (-(2 * ν * t))) ν := by
  have hx0 : 0 < x₀ := (abs_nonneg _).trans_lt hx₀
  have hsq : ∀ {ν x : ℝ}, |ν| < x → 0 < x ^ 2 - ν ^ 2 := fun {ν x} h =>
    sub_pos.2 (sq_lt_sq.2 (h.trans_le (le_abs_self x)))
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν₀, x₀), |p.1| < p.2 :=
    (isOpen_lt continuous_fst.abs continuous_snd).mem_nhds hx₀
  have hz0 := (deriv_cylinderCt_eq_zero_iff ν₀ t hx0).1 h0
  have hW := besselJr_wronskian (ν := ν₀) hx0
  have hdne : -(besselJrD ν₀ x₀ / x₀ + (1 - ν₀ ^ 2 / x₀ ^ 2) * besselJr ν₀ x₀) * Real.cos (π * t) +
      -(besselYrD ν₀ x₀ / x₀ + (1 - ν₀ ^ 2 / x₀ ^ 2) * besselYr ν₀ x₀) * Real.sin (π * t) ≠ 0 := fun h => by
    have hne : (Real.cos (π * t) : ℂ) ≠ 0 ∨ (Real.sin (π * t) : ℂ) ≠ 0 := by
      by_contra hne
      push Not at hne
      have := Real.sin_sq_add_cos_sq (π * t)
      rw [Complex.ofReal_eq_zero.1 hne.1, Complex.ofReal_eq_zero.1 hne.2] at this
      norm_num at this
    refine cylinderC_deriv_ne_zero hne ν₀ (ofReal_mem_slitPlane_pos hx0) ?_ h0
    refine (cylR_eq_zero_iff ν₀ t hx0).1 ?_
    rw [cylR_eq ν₀ t hx0]
    have hq : 1 - ν₀ ^ 2 / x₀ ^ 2 ≠ 0 := by
      have := hsq hx₀
      rw [show 1 - ν₀ ^ 2 / x₀ ^ 2 = (x₀ ^ 2 - ν₀ ^ 2) / x₀ ^ 2 by field_simp]
      positivity
    refine (mul_eq_zero.1 ?_).resolve_left hq
    rw [cylRD] at hz0
    linear_combination -h - hz0 / x₀
  obtain ⟨ε, hε, c, h1, h2, h3⟩ := exists_continuous_zero (F := fun p => cylRD p.1 t p.2)
    (F' := fun p => -(besselJrD p.1 p.2 / p.2 + (1 - p.1 ^ 2 / p.2 ^ 2) * besselJr p.1 p.2) *
      Real.cos (π * t) + -(besselYrD p.1 p.2 / p.2 + (1 - p.1 ^ 2 / p.2 ^ 2) * besselYr p.1 p.2) *
      Real.sin (π * t)) hz0 (by
      filter_upwards [hev] with p hp
      have hp0 : 0 < p.2 := (abs_nonneg _).trans_lt hp
      exact ⟨hasDerivAt_cylRD p.1 t hp0, ((continuousAt_besselJYrD₂ hp0).1.mul_const _).add
        ((continuousAt_besselJYrD₂ hp0).2.mul_const _)⟩)
    (by
      obtain ⟨a1, a2⟩ := continuousAt_besselJYr₂ (p := (ν₀, x₀)) hx0
      obtain ⟨b1, b2⟩ := continuousAt_besselJYrD₂ (p := (ν₀, x₀)) hx0
      have hq : ContinuousAt (fun p : ℝ × ℝ => 1 - p.1 ^ 2 / p.2 ^ 2) (ν₀, x₀) :=
        continuousAt_const.sub ((continuousAt_fst.pow 2).div (continuousAt_snd.pow 2) (by positivity))
      exact ((((b1.div continuousAt_snd hx0.ne').add (hq.mul a1)).neg).mul_const _).add
        ((((b2.div continuousAt_snd hx0.ne').add (hq.mul a2)).neg).mul_const _)) hdne hev
  have h4 : ∀ ν ∈ Ioo (ν₀ - ε) (ν₀ + ε), |ν| < c ν ∧ 0 < c ν ∧ deriv (cylinderCt ν t) (c ν) = 0 := fun ν hν => by
    have h := (h3 ν hν).2
    have hp : 0 < c ν := (abs_nonneg _).trans_lt h
    exact ⟨h, hp, (deriv_cylinderCt_eq_zero_iff ν t hp).2 (h3 ν hν).1⟩
  have h5 := fun ν (hν : ν ∈ Ioo (ν₀ - ε) (ν₀ + ε)) =>
    dlmf_10_21_18 (t := t) (h2.continuousAt (Ioo_mem_nhds hν.1 hν.2)) (h4 ν hν).2.1 (hsq (h4 ν hν).1).ne' (by
      filter_upwards [Ioo_mem_nhds hν.1 hν.2] with μ hμ using (h4 μ hμ).2.2)
  refine ⟨ε, hε, c, h1, h2, strictMonoOn_of_deriv_pos (convex_Ioo _ _) h2 fun ν hν => ?_,
    fun ν hν => ⟨(h4 ν hν).1, (h4 ν hν).2.2, h5 ν hν⟩⟩
  rw [interior_Ioo] at hν
  rw [(h5 ν hν).deriv]; exact dcddnu_pos (h4 ν hν).1

/-! ### The global branches `ρ_ν(t)`, `σ_ν(t)`, `ν ≥ 0` -/

theorem continuousOn_besselRho_nu {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun ν => besselRho ν t) (Ici 0) :=
  continuousOn_level (a := fun _ => 0) subset_rfl continuous_const (fun _ _ => le_rfl)
    continuousOn_besselTheta₂ (fun _ hν => strictMonoOn_besselTheta hν) fun _ hν => besselRho_spec hν ht

theorem hasDerivAt_besselRho_nu {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun ν => besselRho ν t) (2 * besselRho ν t * ∫ s in Ioi (0 : ℝ),
      besselKr 0 (2 * besselRho ν t * Real.sinh s) * Real.exp (-(2 * ν * s))) ν := by
  refine dlmf_10_21_17 (c := fun ν => besselRho ν t) (t := t)
    ((continuousOn_besselRho_nu ht).continuousAt (Ici_mem_nhds hν)) (besselRho_pos hν.le ht) ?_
  filter_upwards [eventually_gt_nhds hν] with μ hμ
  exact (cylinderCt_eq_zero_iff hμ.le t (besselRho_pos hμ.le ht)).2 ⟨0, by simpa using ht, by simp⟩

/-- `ρ_ν(t)` is strictly increasing in `ν ≥ 0`. -/
theorem strictMonoOn_besselRho_nu {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (fun ν => besselRho ν t) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_besselRho_nu ht) fun ν hν => ?_
  rw [interior_Ici] at hν
  rw [(hasDerivAt_besselRho_nu hν ht).deriv]
  exact dcdnu_pos ν (besselRho_pos (le_of_lt hν) ht)

theorem continuousOn_besselSigma_nu {t : ℝ} {D : Set ℝ} (hD : ∀ ν ∈ D, SigmaAdm ν t) :
    ContinuousOn (fun ν => besselSigma ν t) D :=
  continuousOn_level (a := fun ν => ν) (fun ν hν => sigmaAdm_nonneg (hD ν hν)) continuous_id
    (fun ν hν => sigmaAdm_nonneg (hD ν hν)) continuousOn_besselPhiD₂
    (fun ν hν => strictMonoOn_besselPhiD (sigmaAdm_nonneg (hD ν hν))) fun ν hν => besselSigma_spec (hD ν hν)

theorem hasDerivAt_besselSigma_nu {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    HasDerivAt (fun ν => besselSigma ν t) (2 * besselSigma ν t / (besselSigma ν t ^ 2 - ν ^ 2) *
      ∫ s in Ioi (0 : ℝ), (besselSigma ν t ^ 2 * Real.cosh (2 * s) - ν ^ 2) *
        besselKr 0 (2 * besselSigma ν t * Real.sinh s) * Real.exp (-(2 * ν * s))) ν := by
  have hadm : ∀ μ ∈ Ioi (0 : ℝ), SigmaAdm μ t := fun μ hμ => Or.inl ⟨hμ, ht⟩
  have h1 := (besselSigma_spec (hadm ν hν)).1
  refine dlmf_10_21_18 (c := fun ν => besselSigma ν t) (t := t)
    ((continuousOn_besselSigma_nu hadm).continuousAt (Ioi_mem_nhds hν)) (hν.trans h1) ?_ ?_
  · have : 0 < besselSigma ν t ^ 2 - ν ^ 2 := by nlinarith
    exact this.ne'
  · filter_upwards [eventually_gt_nhds hν] with μ hμ using deriv_cylinderCt_besselSigma (hadm μ hμ)

/-- `σ_ν(t)`, `t ≥ 0`, is strictly increasing in `ν > 0`; for `t > 0` in `ν ≥ 0`. -/
theorem strictMonoOn_besselSigma_nu {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (fun ν => besselSigma ν t) (Ioi 0) ∧
      (0 < t → StrictMonoOn (fun ν => besselSigma ν t) (Ici 0)) := by
  have hpos : ∀ ν : ℝ, 0 < ν → 0 < deriv (fun ν => besselSigma ν t) ν := fun ν hν => by
    rw [(hasDerivAt_besselSigma_nu hν ht).deriv]
    refine dcddnu_pos ?_
    rw [abs_of_pos hν]; exact (besselSigma_spec (Or.inl ⟨hν, ht⟩)).1
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_besselSigma_nu fun ν hν => Or.inl ⟨hν, ht⟩) fun ν hν => hpos ν ?_, fun ht0 =>
    strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_besselSigma_nu fun ν hν => sigmaAdm_of_pos hν ht0) fun ν hν => hpos ν ?_⟩
  · rwa [interior_Ioi] at hν
  · rwa [interior_Ici] at hν

/-- **§10.21(iv)**: `j_{ν,m}`, `y_{ν,m}`, `j′_{ν,m}`, `y′_{ν,m}` are increasing functions of `ν ≥ 0`. -/
theorem dlmf_10_21_iv_increasing {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun ν => besselJZero ν m) (Ici 0) ∧ StrictMonoOn (fun ν => besselYZero ν m) (Ici 0) ∧
      StrictMonoOn (fun ν => besselJdZero ν m) (Ici 0) ∧
      StrictMonoOn (fun ν => besselYdZero ν m) (Ici 0) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨strictMonoOn_besselRho_nu (by linarith), strictMonoOn_besselRho_nu (by linarith), ?_,
    (strictMonoOn_besselSigma_nu (t := m - 1 / 2) (by linarith)).2 (by linarith)⟩
  rcases hm.lt_or_eq with h | rfl
  · have : (1 : ℝ) < m := by exact_mod_cast h
    exact (strictMonoOn_besselSigma_nu (t := m - 1) (by linarith)).2 (by linarith)
  · intro ν hν μ hμ hνμ
    have hμ0 : 0 < μ := lt_of_le_of_lt hν hνμ
    rcases (show (0 : ℝ) ≤ ν from hν).lt_or_eq with h0 | rfl
    · exact (strictMonoOn_besselSigma_nu (t := ((1 : ℕ) : ℝ) - 1) (by simp)).1 h0 hμ0 hνμ
    · simp only [dlmf_10_21_1.1]
      exact hμ0.trans (dlmf_10_21_i_Jd hμ0).2.2.2

end Azurite.DLMF
