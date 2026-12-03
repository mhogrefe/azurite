/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.LogDeriv
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Good parameters

`docs/schneider_beta_plan.md`, F5.  A parameter `e` is *good* (`FermatTheta.Good`) if
`θ(U g φ − e) ≠ 0` on the two boundary lines of every sheet and at its two ends.

* `exists_margin_of_compact`: a continuous function without zeros on a compact set is bounded
  away from zero on a neighbourhood of it.
* `exists_bound_U`: the integrals of the first kind are bounded on the closed strip.
* **`Good.margin`**: for good `e` there are `ε₀, Y₀, c, r > 0` such that
  `c ≤ ‖θ(U g φ − e')‖` for all `e'` within `r` of `e`, all sheets, and all `φ` of the closed
  strip with `Re φ ≤ ε₀`, `Re φ ≥ π/2 − ε₀` or `|Im φ| ≥ Y₀`.
* `Good.eventually`: the good parameters form an open set.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem exists_margin_of_compact {E : Type*} [PseudoMetricSpace E] {K : Set E}
    (hK : IsCompact K) {f : E → ℂ} (hf : Continuous f) (h0 : ∀ k ∈ K, f k ≠ 0) :
    ∃ ρ > 0, ∃ c > 0, ∀ w : E, (∃ k ∈ K, dist w k < ρ) → c ≤ ‖f w‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, one_pos, fun w ⟨k, hk, _⟩ => absurd hk (notMem_empty k)⟩
  obtain ⟨k₀, hk₀, hmin⟩ := hK.exists_isMinOn hne hf.norm.continuousOn
  have hc : 0 < ‖f k₀‖ := norm_pos_iff.mpr (h0 k₀ hk₀)
  have hO : IsOpen {w : E | ‖f k₀‖ / 2 < ‖f w‖} := isOpen_lt continuous_const hf.norm
  have hKO : K ⊆ {w : E | ‖f k₀‖ / 2 < ‖f w‖} := fun k hk =>
    lt_of_lt_of_le (half_lt_self hc) (hmin hk)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨δ, hδ, ‖f k₀‖ / 2, half_pos hc, fun w ⟨k, hk, hwk⟩ => ?_⟩
  exact (hsub (mem_thickening_iff.mpr ⟨k, hk, hwk⟩)).le

/-- The part `|Im φ| ≤ Y` of the closed strip. -/
noncomputable def rectS (Y : ℝ) : Set ℂ := Icc (0 : ℝ) (π / 2) ×ℂ Icc (-Y) Y

theorem isCompact_rectS (Y : ℝ) : IsCompact (rectS Y) := isCompact_Icc.reProdIm isCompact_Icc

theorem mem_rectS {Y : ℝ} {φ : ℂ} : φ ∈ rectS Y ↔ φ ∈ cS ∧ |φ.im| ≤ Y :=
  ⟨fun h => ⟨h.1, abs_le.mpr h.2⟩, fun h => ⟨h.1, abs_le.mp h.2⟩⟩

theorem rectS_subset_cS (Y : ℝ) : rectS Y ⊆ cS := fun _ h => (mem_rectS.mp h).1

/-- **The integrals of the first kind are bounded on the closed strip.** -/
theorem exists_bound_U (g : Grp N) : ∃ M : ℝ, ∀ φ ∈ cS, ‖U g φ‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_rectS 1).exists_bound_of_continuousOn
    ((continuousOn_U g).mono (rectS_subset_cS 1))
  have hK := Kend_pos (N := N)
  refine ⟨max M₁ (max (‖Lp g‖ + Kend N) (‖Lm g‖ + Kend N)), fun φ hφ => ?_⟩
  have hre : φ.re ∈ Icc (0 : ℝ) (π / 2) := hφ
  rcases le_or_gt |φ.im| 1 with h | h
  · exact (hM₁ φ (mem_rectS.mpr ⟨hφ, h⟩)).trans (le_max_left _ _)
  · rcases le_or_gt 0 φ.im with h0 | h0
    · rw [abs_of_nonneg h0] at h
      have h1 := norm_U_sub_Lp_le g hre h.le
      rw [vl_re_im] at h1
      have h2 : Real.exp (-(2 / (N : ℝ)) * φ.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 < 2 / (N : ℝ) := by
          have := natCast_pos' (N := N)
          positivity
        nlinarith
      have h3 : ‖U g φ‖ ≤ ‖Lp g‖ + Kend N := by
        calc ‖U g φ‖ = ‖Lp g + (U g φ - Lp g)‖ := by rw [add_sub_cancel]
          _ ≤ ‖Lp g‖ + ‖U g φ - Lp g‖ := norm_add_le _ _
          _ ≤ ‖Lp g‖ + Kend N := by nlinarith
      exact h3.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [abs_of_neg h0] at h
      have h1 := norm_U_sub_Lm_le g hre (show φ.im ≤ -1 by linarith)
      rw [vl_re_im] at h1
      have h2 : Real.exp (-(2 / (N : ℝ)) * |φ.im|) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 < 2 / (N : ℝ) := by
          have := natCast_pos' (N := N)
          positivity
        nlinarith [abs_nonneg φ.im]
      have h3 : ‖U g φ‖ ≤ ‖Lm g‖ + Kend N := by
        calc ‖U g φ‖ = ‖Lm g + (U g φ - Lm g)‖ := by rw [add_sub_cancel]
          _ ≤ ‖Lm g‖ + ‖U g φ - Lm g‖ := norm_add_le _ _
          _ ≤ ‖Lm g‖ + Kend N := by nlinarith
      exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem exists_exp_lt {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Y : ℝ, 1 ≤ Y ∧ Kend N * Real.exp (-(2 / (N : ℝ)) * Y) < ρ := by
  have hK := Kend_pos (N := N)
  have hN : 0 < 2 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  have h1 : Tendsto (fun Y : ℝ => Kend N * Real.exp (-(2 / (N : ℝ)) * Y)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hN))).const_mul (Kend N)
    simpa using this
  obtain ⟨Y, hY⟩ := ((h1.eventually (gt_mem_nhds hρ)).and (eventually_ge_atTop 1)).exists
  exact ⟨Y, hY.2, hY.1⟩

namespace FermatTheta

variable (T : FermatTheta N)

/-- A parameter is good if `θ(U − e)` does not vanish on the boundary of any sheet. -/
def Good (e : Idx N → ℂ) : Prop :=
  ∀ g : Grp N, (∀ y : ℝ, T.θ (U g (vl 0 y) - e) ≠ 0) ∧
    (∀ y : ℝ, T.θ (U g (vl (π / 2) y) - e) ≠ 0) ∧ T.θ (Lp g - e) ≠ 0 ∧ T.θ (Lm g - e) ≠ 0

variable {T}

/-- The margin on one sheet. -/
theorem Good.margin_sheet {e : Idx N → ℂ} (he : T.Good e) (g : Grp N) :
    ∃ ε₀ Y₀ c r : ℝ, 0 < ε₀ ∧ 1 ≤ Y₀ ∧ 0 < c ∧ 0 < r ∧
      ∀ e' : Idx N → ℂ, dist e' e < r → ∀ φ ∈ cS,
        (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → c ≤ ‖T.θ (U g φ - e')‖ := by
  have hπ := Real.pi_pos
  obtain ⟨hl, hr, hp, hm⟩ := he g
  -- the ends
  have hKend : IsCompact ({Lp g - e, Lm g - e} : Set (Idx N → ℂ)) :=
    ((finite_singleton _).insert _).isCompact
  obtain ⟨ρ₁, hρ₁, c₁, hc₁, hend⟩ := exists_margin_of_compact hKend T.continuous (by
    rintro k (rfl | rfl)
    · exact hp
    · exact hm)
  obtain ⟨Y₀, hY₀1, hY₀⟩ := exists_exp_lt (N := N) (half_pos hρ₁)
  -- the lines
  have hcU := (continuousOn_U g).mono (rectS_subset_cS Y₀)
  have hvc : ∀ t : ℝ, Continuous fun y : ℝ => vl t y := fun t => by
    unfold vl
    fun_prop
  have hmemL : ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y ∈ Icc (-Y₀) Y₀, vl t y ∈ rectS Y₀ := by
    intro t ht y hy
    exact mem_rectS.mpr ⟨vl_mem_cS ht y, by rw [vl_im]; exact abs_le.mpr hy⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  have hKline : IsCompact ((fun y : ℝ => U g (vl 0 y) - e) '' Icc (-Y₀) Y₀
      ∪ (fun y : ℝ => U g (vl (π / 2) y) - e) '' Icc (-Y₀) Y₀) := by
    refine (isCompact_Icc.image_of_continuousOn ?_).union
      (isCompact_Icc.image_of_continuousOn ?_)
    · exact (hcU.comp (hvc 0).continuousOn fun y hy => hmemL 0 h0mem y hy).sub continuousOn_const
    · exact (hcU.comp (hvc _).continuousOn fun y hy => hmemL _ hmem y hy).sub continuousOn_const
  obtain ⟨ρ₂, hρ₂, c₂, hc₂, hline⟩ := exists_margin_of_compact hKline T.continuous (by
    rintro k (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩)
    · exact hl y
    · exact hr y)
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_rectS Y₀).uniformContinuousOn_of_continuous hcU) (ρ₂ / 2) (half_pos hρ₂)
  refine ⟨δ / 2, Y₀, min c₁ c₂, min (ρ₁ / 2) (ρ₂ / 2), half_pos hδ, hY₀1, lt_min hc₁ hc₂,
    lt_min (half_pos hρ₁) (half_pos hρ₂), fun e' he' φ hφ hzone => ?_⟩
  have hre : φ.re ∈ Icc (0 : ℝ) (π / 2) := hφ
  have he1 : dist e' e < ρ₁ / 2 := he'.trans_le (min_le_left _ _)
  have he2 : dist e' e < ρ₂ / 2 := he'.trans_le (min_le_right _ _)
  have hdist : ∀ z k : Idx N → ℂ, dist (z - e') (k - e) ≤ dist z k + dist e' e := by
    intro z k
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    calc ‖z - e' - (k - e)‖ = ‖(z - k) - (e' - e)‖ := by congr 1; abel
      _ ≤ ‖z - k‖ + ‖e' - e‖ := norm_sub_le _ _
  by_cases hY : Y₀ ≤ |φ.im|
  · -- near an end
    refine (min_le_left _ _).trans (hend _ ?_)
    rcases le_or_gt 0 φ.im with h0 | h0
    · rw [abs_of_nonneg h0] at hY
      refine ⟨Lp g - e, by simp, lt_of_le_of_lt (hdist _ _) ?_⟩
      have h1 := norm_U_sub_Lp_le g hre (hY₀1.trans hY)
      rw [vl_re_im] at h1
      have h2 : Real.exp (-(2 / (N : ℝ)) * φ.im) ≤ Real.exp (-(2 / (N : ℝ)) * Y₀) := by
        rw [Real.exp_le_exp]
        have : 0 < 2 / (N : ℝ) := by
          have := natCast_pos' (N := N)
          positivity
        nlinarith
      have h3 : dist (U g φ) (Lp g) < ρ₁ / 2 := by
        rw [dist_eq_norm]
        have := Kend_pos (N := N)
        nlinarith
      linarith
    · rw [abs_of_neg h0] at hY
      refine ⟨Lm g - e, by simp, lt_of_le_of_lt (hdist _ _) ?_⟩
      have h1 := norm_U_sub_Lm_le g hre (show φ.im ≤ -1 by linarith)
      rw [vl_re_im, abs_of_neg h0] at h1
      have h2 : Real.exp (-(2 / (N : ℝ)) * -φ.im) ≤ Real.exp (-(2 / (N : ℝ)) * Y₀) := by
        rw [Real.exp_le_exp]
        have : 0 < 2 / (N : ℝ) := by
          have := natCast_pos' (N := N)
          positivity
        nlinarith
      have h3 : dist (U g φ) (Lm g) < ρ₁ / 2 := by
        rw [dist_eq_norm]
        have := Kend_pos (N := N)
        nlinarith
      linarith
  · -- near a line
    push Not at hY
    have hφQ : φ ∈ rectS Y₀ := mem_rectS.mpr ⟨hφ, hY.le⟩
    have himI : φ.im ∈ Icc (-Y₀) Y₀ := abs_le.mp hY.le
    refine (min_le_right _ _).trans (hline _ ?_)
    rcases hzone with hz | hz | hz
    · refine ⟨U g (vl 0 φ.im) - e, Or.inl ⟨φ.im, himI, rfl⟩, lt_of_le_of_lt (hdist _ _) ?_⟩
      have hd : dist φ (vl 0 φ.im) < δ := by
        rw [Complex.dist_eq_re_im]
        simp only [vl_re, vl_im, sub_zero, sub_self]
        rw [show φ.re ^ 2 + (0 : ℝ) ^ 2 = φ.re ^ 2 by ring, Real.sqrt_sq hre.1]
        linarith
      have := hunif φ hφQ _ (hmemL 0 h0mem _ himI) hd
      linarith
    · refine ⟨U g (vl (π / 2) φ.im) - e, Or.inr ⟨φ.im, himI, rfl⟩,
        lt_of_le_of_lt (hdist _ _) ?_⟩
      have hd : dist φ (vl (π / 2) φ.im) < δ := by
        rw [Complex.dist_eq_re_im]
        simp only [vl_re, vl_im, sub_self]
        rw [show (φ.re - π / 2) ^ 2 + (0 : ℝ) ^ 2 = (π / 2 - φ.re) ^ 2 by ring,
          Real.sqrt_sq (by linarith [hre.2])]
        linarith
      have := hunif φ hφQ _ (hmemL _ hmem _ himI) hd
      linarith
    · exact absurd hz (not_le.mpr hY)

/-- **The margin of a good parameter**, uniform over the sheets and over nearby parameters. -/
theorem Good.margin {e : Idx N → ℂ} (he : T.Good e) :
    ∃ ε₀ Y₀ c r : ℝ, 0 < ε₀ ∧ 1 ≤ Y₀ ∧ 0 < c ∧ 0 < r ∧
      ∀ e' : Idx N → ℂ, dist e' e < r → ∀ g : Grp N, ∀ φ ∈ cS,
        (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → c ≤ ‖T.θ (U g φ - e')‖ := by
  choose ε Y c r hε hY hc hr hall using he.margin_sheet
  have hne : (Finset.univ : Finset (Grp N)).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne ε, Finset.univ.sup' hne Y, Finset.univ.inf' hne c,
    Finset.univ.inf' hne r, ?_, ?_, ?_, ?_, fun e' he' g φ hφ hzone => ?_⟩
  · exact (Finset.lt_inf'_iff hne).mpr fun g _ => hε g
  · exact (hY 0).trans (Finset.le_sup' Y (Finset.mem_univ 0))
  · exact (Finset.lt_inf'_iff hne).mpr fun g _ => hc g
  · exact (Finset.lt_inf'_iff hne).mpr fun g _ => hr g
  · refine (Finset.inf'_le c (Finset.mem_univ g)).trans
      (hall g e' (he'.trans_le (Finset.inf'_le r (Finset.mem_univ g))) φ hφ ?_)
    rcases hzone with hz | hz | hz
    · exact Or.inl (hz.trans (Finset.inf'_le ε (Finset.mem_univ g)))
    · exact Or.inr (Or.inl (by linarith [Finset.inf'_le ε (Finset.mem_univ g)]))
    · exact Or.inr (Or.inr ((Finset.le_sup' Y (Finset.mem_univ g)).trans hz))

end FermatTheta

end Azurite.Fermat
