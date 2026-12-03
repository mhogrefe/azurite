/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.StripLines
public import Azurite.Texts.DLMF.Chapter2.Section5Rectangle

@[expose] public section

/-!
# The residue theorem on the strip

`docs/schneider_beta_plan.md`, F5.  Let `G` be holomorphic on the open strip `0 < Re φ < π/2`
except at finitely many points `S`, continuous up to the two boundary lines except at the corners
`0`, `π/2`, with

* an integrable majorant `‖G(t + iy)‖ ≤ m(y)` (`y ≠ 0`) for `t` within `ε₀` of the boundary, and
* uniform decay `sup_t ‖G(t + iy)‖ → 0` as `|y| → ∞`.

Then **`strip_residue`**:
`∫_ℝ G(π/2 + iy) dy − ∫_ℝ G(iy) dy = 2π·Σ_{s ∈ S} res_s G`.

Proof: the residue theorem on the rectangles `[ε, π/2 − ε] × [−Y, Y]`
(`rectBoundary_eq_sum_residues`), `Y → ∞` (the horizontal sides tend to `0`), then `ε → 0` by
dominated convergence.
-/

namespace Azurite.Fermat

open Complex Set MeasureTheory Filter Metric Azurite.DLMF
open scoped Real Topology

/-- The open strip `0 < Re φ < π/2`. -/
def oS : Set ℂ := {φ | 0 < φ.re ∧ φ.re < π / 2}

theorem isOpen_oS : IsOpen oS :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem oS_subset_cS : oS ⊆ cS := fun _ h => ⟨h.1.le, h.2.le⟩

theorem exists_pos_lt (S : Finset ℂ) (f : ℂ → ℝ) (h : ∀ s ∈ S, 0 < f s) :
    ∃ ε > 0, ∀ s ∈ S, ε < f s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨ε, hε, hS⟩ := ih fun s hs => h s (Finset.mem_insert_of_mem hs)
    have ha := h a (Finset.mem_insert_self a S)
    refine ⟨min ε (f a / 2), lt_min hε (half_pos ha), fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact (min_le_right _ _).trans_lt (half_lt_self ha)
    · exact (min_le_left _ _).trans_lt (hS s hs)

theorem rectBoundary_vl (G : ℂ → ℂ) (ε Y : ℝ) :
    rectBoundary G (vl ε (-Y)) (vl (π / 2 - ε) Y)
      = (∫ x in ε..(π / 2 - ε), G (vl x (-Y))) - (∫ x in ε..(π / 2 - ε), G (vl x Y))
        + I • (∫ y in (-Y)..Y, G (vl (π / 2 - ε) y)) - I • ∫ y in (-Y)..Y, G (vl ε y) := by
  unfold rectBoundary
  simp only [vl_re, vl_im]
  rfl

/-- **The residue theorem on the strip.** -/
theorem strip_residue {G : ℂ → ℂ} {S : Finset ℂ} (hS : ∀ s ∈ S, s ∈ oS)
    (hGd : DifferentiableOn ℂ G (oS \ ↑S))
    (hGc : ContinuousOn G (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑S)))
    {m : ℝ → ℝ} (hm : Integrable m) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbound : ∀ t ∈ Icc (0 : ℝ) (π / 2), (t ≤ ε₀ ∨ π / 2 - ε₀ ≤ t) → ∀ y : ℝ, y ≠ 0 →
      ‖G (vl t y)‖ ≤ m y)
    (hdecay : ∀ δ > 0, ∃ Y : ℝ, ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, Y ≤ |y| → ‖G (vl t y)‖ ≤ δ)
    (R : ℂ → ℝ) (hR : ∀ s ∈ S, 0 < R s ∧ ball s (R s) ⊆ oS ∧ ∀ t ∈ S, t ≠ s → R s ≤ dist t s) :
    (∫ y : ℝ, G (vl (π / 2) y)) - (∫ y : ℝ, G (vl 0 y))
      = 2 * π * ∑ s ∈ S, residue G s (R s) := by
  have hπ := Real.pi_pos
  -- margins around the singularities
  obtain ⟨ε₁, hε₁, hS1⟩ := exists_pos_lt S (fun s => s.re) fun s hs => (hS s hs).1
  obtain ⟨ε₂, hε₂, hS2⟩ := exists_pos_lt S (fun s => π / 2 - s.re) fun s hs => by
    have := (hS s hs).2
    linarith
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : ℝ, ∀ s ∈ S, |s.im| < Y₁ :=
    ⟨∑ s ∈ S, |s.im| + 1, fun s hs => lt_of_le_of_lt
      (Finset.single_le_sum (f := fun s : ℂ => |s.im|) (fun i _ => abs_nonneg _) hs)
      (lt_add_one _)⟩
  obtain ⟨η, hη, hη1, hη2, hη0, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε₁ ∧ η ≤ ε₂ ∧ η ≤ ε₀ ∧ η ≤ π / 8 :=
    ⟨min (min ε₁ ε₂) (min ε₀ (π / 8)), lt_min (lt_min hε₁ hε₂) (lt_min hε₀ (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- points of the lines near the boundary are regular
  have hreg : ∀ t ∈ Icc (0 : ℝ) (π / 2), (t ≤ η ∨ π / 2 - η ≤ t) → ∀ y : ℝ, y ≠ 0 →
      vl t y ∈ cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑S) := by
    intro t ht hzone y hy
    refine ⟨vl_mem_cS ht y, ?_⟩
    rintro (h | h)
    · rcases h with h | h
      · have := congrArg Complex.im h
        simp only [vl_im, Complex.zero_im] at this
        exact hy this
      · have h' := congrArg Complex.im (mem_singleton_iff.mp h)
        simp only [vl_im] at h'
        have : ((π / 2 : ℂ)).im = 0 := by
          rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
        exact hy (h'.trans this)
    · have h1 := hS1 _ h
      have h2 := hS2 _ h
      simp only [vl_re] at h1 h2
      rcases hzone with hz | hz <;> linarith
  have hregI : ∀ t ∈ Ioo (0 : ℝ) (π / 2), (t ≤ η ∨ π / 2 - η ≤ t) → ∀ y : ℝ,
      vl t y ∈ cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑S) := by
    intro t ht hzone y
    refine ⟨vl_mem_cS ⟨ht.1.le, ht.2.le⟩ y, ?_⟩
    rintro (h | h)
    · rcases h with h | h
      · have := congrArg Complex.re h
        simp only [vl_re, Complex.zero_re] at this
        exact ht.1.ne' this
      · have h' := congrArg Complex.re (mem_singleton_iff.mp h)
        simp only [vl_re] at h'
        have : ((π / 2 : ℂ)).re = π / 2 := by
          rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
        exact ht.2.ne (h'.trans this)
    · have h1 := hS1 _ h
      have h2 := hS2 _ h
      simp only [vl_re] at h1 h2
      rcases hzone with hz | hz <;> linarith
  have hvc : ∀ t : ℝ, Continuous fun y : ℝ => vl t y := fun t => by
    unfold vl
    fun_prop
  have hline : ∀ t ∈ Ioo (0 : ℝ) (π / 2), (t ≤ η ∨ π / 2 - η ≤ t) →
      Continuous fun y : ℝ => G (vl t y) := fun t ht hzone =>
    hGc.comp_continuous (hvc t) (hregI t ht hzone)
  have hlineInt : ∀ t ∈ Ioo (0 : ℝ) (π / 2), (t ≤ η ∨ π / 2 - η ≤ t) →
      Integrable fun y : ℝ => G (vl t y) := fun t ht hzone =>
    hm.mono' (hline t ht hzone).aestronglyMeasurable (by
      have hne : ∀ᵐ y : ℝ, y ∉ ({0} : Set ℝ) := (countable_singleton (0 : ℝ)).ae_notMem volume
      filter_upwards [hne] with y hy
      exact hbound t ⟨ht.1.le, ht.2.le⟩
        (hzone.imp (fun h => h.trans hη0) (fun h => by linarith)) y (by simpa using hy))
  -- step 1: for small `ε`, let `Y → ∞`
  have hstep1 : ∀ ε : ℝ, 0 < ε → ε < η →
      I • (∫ y : ℝ, G (vl (π / 2 - ε) y)) - I • (∫ y : ℝ, G (vl ε y))
        = 2 * π * I * ∑ s ∈ S, residue G s (R s) := by
    intro ε hε hεη
    have hL : ε ∈ Ioo (0 : ℝ) (π / 2) := ⟨hε, by linarith⟩
    have hRt : π / 2 - ε ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith, by linarith⟩
    have hrect : ∀ Y : ℝ, Y₁ ≤ Y → 0 < Y →
        rectBoundary G (vl ε (-Y)) (vl (π / 2 - ε) Y)
          = 2 * π * I * ∑ s ∈ S, residue G s (R s) := by
      intro Y hY hY0
      refine rectBoundary_eq_sum_residues (by simp only [vl_re]; linarith)
        (by simp only [vl_im]; linarith) isOpen_oS ?_ ?_ hGd R hR
      · rintro z ⟨h1, -⟩
        simp only [vl_re] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · intro s hs
        have h1 := hS1 s hs
        have h2 := hS2 s hs
        have h3 := abs_lt.mp (hY₁ s hs)
        simp only [vl_re, vl_im]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    -- the horizontal sides tend to zero
    have hhor : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun Y : ℝ => ∫ x in ε..(π / 2 - ε), G (vl x (sgn * Y))) atTop (𝓝 0) := by
      intro sgn hsgn
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨Y₀, hY₀⟩ := hdecay (δ / π) (by positivity)
      refine ⟨max Y₀ 0, fun Y hY => ?_⟩
      rw [dist_zero_right]
      have hYabs : Y₀ ≤ |sgn * Y| := by
        rw [abs_mul, hsgn, one_mul]
        exact (le_max_left _ _).trans (hY.trans (le_abs_self Y))
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := ε) (b := π / 2 - ε) (C := δ / π) (f := fun x : ℝ => G (vl x (sgn * Y)))
        (fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx
          exact hY₀ x ⟨by linarith [hx.1], by linarith [hx.2]⟩ _ hYabs)
      refine h1.trans_lt ?_
      rw [abs_of_nonneg (by linarith)]
      calc δ / π * (π / 2 - ε - ε) ≤ δ / π * (π / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hbot := hhor (-1) (by simp)
    have htop := hhor 1 (by simp)
    simp only [neg_one_mul, one_mul] at hbot htop
    have hVR := intervalIntegral_tendsto_integral
      (hlineInt _ hRt (Or.inr (by linarith))) tendsto_neg_atTop_atBot tendsto_id
    have hVL := intervalIntegral_tendsto_integral
      (hlineInt _ hL (Or.inl hεη.le)) tendsto_neg_atTop_atBot tendsto_id
    have hsum := ((hbot.sub htop).add (hVR.const_smul I)).sub (hVL.const_smul I)
    simp only [sub_zero, zero_add, id_eq] at hsum
    refine tendsto_nhds_unique hsum ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop Y₁, eventually_gt_atTop (0 : ℝ)] with Y hY hY0
    rw [← hrect Y hY hY0, rectBoundary_vl]
  -- step 2: `ε → 0`
  have hne : ∀ᵐ y : ℝ, y ∉ ({0} : Set ℝ) := (countable_singleton (0 : ℝ)).ae_notMem volume
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < η := by
    filter_upwards [Ioo_mem_nhdsGT hη] with ε hε using hε
  have hLlim : Tendsto (fun ε : ℝ => ∫ y : ℝ, G (vl ε y)) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, G (vl 0 y))) := by
    refine tendsto_integral_filter_of_dominated_convergence m ?_ ?_ hm ?_
    · filter_upwards [hsmall] with ε hε
      exact (hline ε ⟨hε.1, by linarith⟩ (Or.inl hε.2.le)).aestronglyMeasurable
    · filter_upwards [hsmall] with ε hε
      filter_upwards [hne] with y hy
      exact hbound ε ⟨hε.1.le, by linarith⟩ (Or.inl (hε.2.le.trans hη0)) y (by simpa using hy)
    · filter_upwards [hne] with y hy
      have hy' : y ≠ 0 := by simpa using hy
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
      have hc := hGc (vl 0 y) (hreg 0 h0 (Or.inl hη.le) y hy')
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have : Continuous fun ε : ℝ => vl ε y := by
          unfold vl
          fun_prop
        exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [hsmall] with ε hε
        exact hregI ε ⟨hε.1, by linarith⟩ (Or.inl hε.2.le) y
  have hRlim : Tendsto (fun ε : ℝ => ∫ y : ℝ, G (vl (π / 2 - ε) y)) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, G (vl (π / 2) y))) := by
    refine tendsto_integral_filter_of_dominated_convergence m ?_ ?_ hm ?_
    · filter_upwards [hsmall] with ε hε
      exact (hline _ ⟨by linarith, by linarith [hε.1]⟩
        (Or.inr (by linarith [hε.2]))).aestronglyMeasurable
    · filter_upwards [hsmall] with ε hε
      filter_upwards [hne] with y hy
      exact hbound _ ⟨by linarith, by linarith [hε.1]⟩ (Or.inr (by linarith [hε.2])) y
        (by simpa using hy)
    · filter_upwards [hne] with y hy
      have hy' : y ≠ 0 := by simpa using hy
      have h0 : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
      have hc := hGc (vl (π / 2) y) (hreg _ h0 (Or.inr (by linarith)) y hy')
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have : Continuous fun ε : ℝ => vl (π / 2 - ε) y := by
          unfold vl
          fun_prop
        have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h1
      · filter_upwards [hsmall] with ε hε
        exact hregI _ ⟨by linarith, by linarith [hε.1]⟩ (Or.inr (by linarith [hε.2])) y
  have hfinal : I • (∫ y : ℝ, G (vl (π / 2) y)) - I • (∫ y : ℝ, G (vl 0 y))
      = 2 * π * I * ∑ s ∈ S, residue G s (R s) := by
    refine tendsto_nhds_unique ((hRlim.const_smul I).sub (hLlim.const_smul I)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall] with ε hε
    exact (hstep1 ε hε.1 hε.2).symm
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  simp only [smul_eq_mul] at hfinal
  have h2 : I * ((∫ y : ℝ, G (vl (π / 2) y)) - (∫ y : ℝ, G (vl 0 y)))
      = I * (2 * π * ∑ s ∈ S, residue G s (R s)) := by
    linear_combination hfinal
  exact mul_left_cancel₀ hI h2

end Azurite.Fermat
