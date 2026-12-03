/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Good
public import Azurite.Theory.Fermat.StripResidue

@[expose] public section

/-!
# The master formula

`docs/schneider_beta_plan.md`, F5.  A *form* on the Fermat curve is a family
`σ g : ℂ → ℂ^{Idx N}` on the sheets (`IsForm`), holomorphic on the open strips off finitely many
points, continuous up to the boundary lines, with an integrable majorant near the boundary,
uniform decay at the ends, and changing sign under the two gluings.  For a good parameter `e`,
`Aint T e σ g φ = ld(U g φ − e)(σ g φ)`.

* **`master`**: `Σ_g Σ_s res_s (Aint T e σ g) = i·Σ_g ell (cj g) (∫_0^∞ σ g (π/2 + iy) dy)`,
  the sum over all singularities in the open strips.

Proof: `strip_residue` on every sheet; the integrals over the left lines cancel in pairs
(`U_left`); on the right lines `ld` changes by `2πi·ell (cj g)` (`U_right`, `ld_sub`).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

namespace FermatTheta

variable (T : FermatTheta N)

theorem contDiff : ContDiff ℂ ω T.θ := contDiff_iff_contDiffAt.mpr T.hθ

theorem continuous_fderiv : Continuous (fderiv ℂ T.θ) := T.contDiff.continuous_fderiv (by simp)

theorem differentiable_fderiv : Differentiable ℂ (fderiv ℂ T.θ) :=
  (T.contDiff.fderiv_right (m := ω) le_rfl).differentiable (by simp)

/-- The derivative of the theta function is bounded along the sheets. -/
theorem exists_bound_fderiv (e : Idx N → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Grp N, ∀ φ ∈ cS, ‖fderiv ℂ T.θ (U g φ - e)‖ ≤ C := by
  have h : ∀ g : Grp N, ∃ C : ℝ, ∀ φ ∈ cS, ‖fderiv ℂ T.θ (U g φ - e)‖ ≤ C := by
    intro g
    obtain ⟨M, hM⟩ := exists_bound_U g
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Idx N → ℂ) (M + ‖e‖)).exists_bound_of_continuousOn
      T.continuous_fderiv.continuousOn
    refine ⟨C, fun φ hφ => hC _ ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by linarith [hM φ hφ])
  choose C hC using h
  have hne : (Finset.univ : Finset (Grp N)).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.sup' hne C, ?_, fun g φ hφ =>
    (hC g φ hφ).trans (Finset.le_sup' C (Finset.mem_univ g))⟩
  have h0 : (0 : ℂ) ∈ cS := zero_mem_cS
  exact (norm_nonneg _).trans ((hC 0 0 h0).trans (Finset.le_sup' C (Finset.mem_univ 0)))

/-- The integrand `ld(U g φ − e)(σ g φ)`. -/
noncomputable def Aint (e : Idx N → ℂ) (σ : Grp N → ℂ → Idx N → ℂ) (g : Grp N) (φ : ℂ) : ℂ :=
  T.ld (U g φ - e) (σ g φ)

end FermatTheta

/-- A form on the Fermat curve, given on the sheets. -/
structure IsForm (σ : Grp N → ℂ → Idx N → ℂ) (P : Grp N → Finset ℂ) (m : ℝ → ℝ) (ε₁ : ℝ) :
    Prop where
  diff : ∀ g, DifferentiableOn ℂ (σ g) (oS \ ↑(P g))
  cont : ∀ g, ContinuousOn (σ g) (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(P g)))
  hm : Integrable m
  hε : 0 < ε₁
  bound : ∀ g, ∀ t ∈ Icc (0 : ℝ) (π / 2), (t ≤ ε₁ ∨ π / 2 - ε₁ ≤ t) → ∀ y : ℝ, y ≠ 0 →
    ‖σ g (vl t y)‖ ≤ m y
  decay : ∀ δ > 0, ∃ Y : ℝ, ∀ g, ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, Y ≤ |y| →
    ‖σ g (vl t y)‖ ≤ δ
  left : ∀ g, ∀ y : ℝ, 0 < y → σ (g + (1, 0)) (vl 0 (-y)) = -σ g (vl 0 y)
  right : ∀ g, ∀ y : ℝ, 0 < y → σ (g - (0, 1)) (vl (π / 2) (-y)) = -σ g (vl (π / 2) y)

theorem integral_eq_Ioi_add {f : ℝ → ℂ} (hf : Integrable f) :
    ∫ y, f y = (∫ y in Ioi (0 : ℝ), f y) + ∫ y in Ioi (0 : ℝ), f (-y) := by
  rw [integral_comp_neg_Ioi, neg_zero, ← compl_Ioi]
  exact (integral_add_compl measurableSet_Ioi hf).symm

theorem mem_boundary_of_notMem_oS {φ : ℂ} (hφ : φ ∈ cS) (h : φ ∉ oS) :
    φ = vl 0 φ.im ∨ φ = vl (π / 2) φ.im := by
  have h2 : ¬(0 < φ.re ∧ φ.re < π / 2) := h
  by_cases h0 : 0 < φ.re
  · right
    have : φ.re = π / 2 := le_antisymm hφ.2 (not_lt.mp fun h3 => h2 ⟨h0, h3⟩)
    rw [← this, vl_re_im]
  · left
    have : φ.re = 0 := le_antisymm (not_lt.mp h0) hφ.1
    rw [← this, vl_re_im]

namespace FermatTheta

variable {T : FermatTheta N}

/-- **The master formula.** -/
theorem master {e : Idx N → ℂ} (he : T.Good e) {σ : Grp N → ℂ → Idx N → ℂ}
    {P : Grp N → Finset ℂ} {m : ℝ → ℝ} {ε₁ : ℝ} (hσ : IsForm σ P m ε₁)
    (S : Grp N → Finset ℂ) (hS : ∀ g, ∀ s ∈ S g, s ∈ oS) (hSP : ∀ g, P g ⊆ S g)
    (hSz : ∀ g, ∀ φ ∈ oS, T.θ (U g φ - e) = 0 → φ ∈ S g) (R : Grp N → ℂ → ℝ)
    (hR : ∀ g, ∀ s ∈ S g, 0 < R g s ∧ ball s (R g s) ⊆ oS ∧
      ∀ t ∈ S g, t ≠ s → R g s ≤ dist t s) :
    ∑ g, ∑ s ∈ S g, residue (T.Aint e σ g) s (R g s)
      = I * ∑ g, T.ell ((PD N).cj g) (∫ y in Ioi (0 : ℝ), σ g (vl (π / 2) y)) := by
  have hπ := Real.pi_pos
  obtain ⟨ε₀, Y₀, c, r, hε₀, hY₀, hc, hr, hmargin⟩ := he.margin
  have hmarg : ∀ g : Grp N, ∀ φ ∈ cS,
      (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → c ≤ ‖T.θ (U g φ - e)‖ :=
    hmargin e (by rw [dist_self]; exact hr)
  obtain ⟨C, hC0, hC⟩ := T.exists_bound_fderiv e
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  -- the theta function does not vanish off `S`
  have hne : ∀ g : Grp N, ∀ φ ∈ cS, φ ∉ S g → T.θ (U g φ - e) ≠ 0 := by
    intro g φ hφ hφS h0
    by_cases ho : φ ∈ oS
    · exact hφS (hSz g φ ho h0)
    · rcases mem_boundary_of_notMem_oS hφ ho with h | h
      · rw [h] at h0
        exact (he g).1 _ h0
      · rw [h] at h0
        exact (he g).2.1 _ h0
  -- the bound of the integrand in the margin
  have hAbound : ∀ g : Grp N, ∀ φ ∈ cS,
      (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) →
      ‖T.Aint e σ g φ‖ ≤ C / c * ‖σ g φ‖ := by
    intro g φ hφ hz
    have h1 := hmarg g φ hφ hz
    have h2 := hC g φ hφ
    have h3 : ‖T.ld (U g φ - e)‖ ≤ C / c := by
      rw [ld, norm_smul, norm_inv]
      calc ‖T.θ (U g φ - e)‖⁻¹ * ‖fderiv ℂ T.θ (U g φ - e)‖
          ≤ c⁻¹ * C := mul_le_mul (inv_anti₀ hc h1) h2 (norm_nonneg _) (inv_nonneg.mpr hc.le)
        _ = C / c := by rw [div_eq_inv_mul]
    exact ((T.ld (U g φ - e)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  -- regularity of the integrand
  have hSsub : ∀ g : Grp N, (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(P g)) ⊆
      (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g)) := fun g =>
    union_subset_union_right _ (by exact_mod_cast hSP g)
  have hAc : ∀ g : Grp N, ContinuousOn (T.Aint e σ g)
      (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g))) := by
    intro g
    have hU : ContinuousOn (fun φ => U g φ - e) (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g))) :=
      ((continuousOn_U g).mono sdiff_subset).sub continuousOn_const
    have hθ : ContinuousOn (fun φ => (T.θ (U g φ - e))⁻¹)
        (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g))) :=
      (T.continuous.comp_continuousOn hU).inv₀ fun φ hφ =>
        hne g φ hφ.1 fun h => hφ.2 (Or.inr h)
    have hd : ContinuousOn (fun φ => fderiv ℂ T.θ (U g φ - e))
        (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g))) :=
      T.continuous_fderiv.comp_continuousOn hU
    have hs : ContinuousOn (σ g) (cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g))) :=
      (hσ.cont g).mono (sdiff_subset_sdiff_right (hSsub g))
    have := (hθ.smul hd).clm_apply hs
    exact this
  have hAd : ∀ g : Grp N, DifferentiableOn ℂ (T.Aint e σ g) (oS \ ↑(S g)) := by
    intro g φ hφ
    have hφS : φ ∈ Sdom := by
      have hφ1 := hφ.1
      exact ⟨by linarith [hφ1.1], by linarith [hφ1.2], Or.inr hφ1⟩
    have hopen : IsOpen (oS \ (↑(S g) : Set ℂ)) := isOpen_oS.sdiff (S g).finite_toSet.isClosed
    have hU : DifferentiableAt ℂ (fun φ => U g φ - e) φ :=
      ((hasDerivAt_U g hφS).differentiableAt).sub_const e
    have hθ : DifferentiableAt ℂ (fun φ => (T.θ (U g φ - e))⁻¹) φ :=
      ((T.differentiable _).comp φ hU).inv (hne g φ (oS_subset_cS hφ.1) hφ.2)
    have hd : DifferentiableAt ℂ (fun φ => fderiv ℂ T.θ (U g φ - e)) φ :=
      (T.differentiable_fderiv _).comp φ hU
    have hs : DifferentiableAt ℂ (σ g) φ :=
      (hσ.diff g).differentiableAt
        ((isOpen_oS.sdiff (P g).finite_toSet.isClosed).mem_nhds
          ⟨hφ.1, fun h => hφ.2 (hSP g h)⟩)
    exact ((hθ.smul hd).clm_apply hs).differentiableWithinAt
  -- the residue theorem on every sheet
  have hSR : ∀ g : Grp N, (∫ y : ℝ, T.Aint e σ g (vl (π / 2) y))
      - (∫ y : ℝ, T.Aint e σ g (vl 0 y)) = 2 * π * ∑ s ∈ S g, residue (T.Aint e σ g) s (R g s) := by
    intro g
    refine strip_residue (hS g) (hAd g) (hAc g) (m := fun y => C / c * m y)
      (hσ.hm.const_mul _) (lt_min hε₀ hσ.hε) ?_ ?_ (R g) (hR g)
    · intro t ht hzone y hy
      refine (hAbound g _ (vl_mem_cS ht y) ?_).trans
        (mul_le_mul_of_nonneg_left (hσ.bound g t ht ?_ y hy) (by positivity))
      · simp only [vl_re]
        rcases hzone with h | h
        · exact Or.inl (h.trans (min_le_left _ _))
        · exact Or.inr (Or.inl (by linarith [min_le_left ε₀ ε₁]))
      · rcases hzone with h | h
        · exact Or.inl (h.trans (min_le_right _ _))
        · exact Or.inr (by linarith [min_le_right ε₀ ε₁])
    · intro δ hδ
      obtain ⟨Y, hY⟩ := hσ.decay (δ * c / (C + 1)) (by positivity)
      refine ⟨max Y₀ Y, fun t ht y hy => ?_⟩
      refine (hAbound g _ (vl_mem_cS ht y) (Or.inr (Or.inr ?_))).trans ?_
      · rw [vl_im]
        exact (le_max_left _ _).trans hy
      · have h1 := hY g t ht y ((le_max_right _ _).trans hy)
        calc C / c * ‖σ g (vl t y)‖ ≤ C / c * (δ * c / (C + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = δ * (C / (C + 1)) := by field_simp
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
          _ = δ := mul_one δ
  -- integrability on the two boundary lines
  have hne0 : ∀ᵐ y : ℝ, y ∈ ({0}ᶜ : Set ℝ) := (countable_singleton (0 : ℝ)).ae_notMem volume
  have hvc : ∀ t : ℝ, Continuous fun y : ℝ => vl t y := fun t => by
    unfold vl
    fun_prop
  have hreg : ∀ g : Grp N, ∀ t : ℝ, (t = 0 ∨ t = π / 2) → ∀ y : ℝ, y ≠ 0 →
      vl t y ∈ cS \ (({0, (π / 2 : ℂ)} : Set ℂ) ∪ ↑(S g)) := by
    intro g t ht y hy
    have htI : t ∈ Icc (0 : ℝ) (π / 2) := by
      rcases ht with rfl | rfl
      · exact h0mem
      · exact hmem
    refine ⟨vl_mem_cS htI y, ?_⟩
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
    · have h1 := hS g _ h
      have h2 : (vl t y).re = t := vl_re t y
      rcases ht with rfl | rfl
      · exact (lt_irrefl _ (h2 ▸ h1.1))
      · exact (lt_irrefl _ (h2 ▸ h1.2))
  have hAmeas : ∀ g : Grp N, ∀ t : ℝ, (t = 0 ∨ t = π / 2) →
      AEStronglyMeasurable (fun y : ℝ => T.Aint e σ g (vl t y)) volume := by
    intro g t ht
    have h1 : ContinuousOn (fun y : ℝ => T.Aint e σ g (vl t y)) ({0}ᶜ : Set ℝ) :=
      (hAc g).comp (hvc t).continuousOn fun y hy => hreg g t ht y hy
    have h2 := h1.aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl
    rwa [Measure.restrict_eq_self_of_ae_mem hne0] at h2
  have hAint : ∀ g : Grp N, ∀ t : ℝ, (t = 0 ∨ t = π / 2) →
      Integrable fun y : ℝ => T.Aint e σ g (vl t y) := by
    intro g t ht
    have htI : t ∈ Icc (0 : ℝ) (π / 2) := by
      rcases ht with rfl | rfl
      · exact h0mem
      · exact hmem
    refine (hσ.hm.const_mul (C / c)).mono' (hAmeas g t ht) ?_
    filter_upwards [hne0] with y hy
    refine (hAbound g _ (vl_mem_cS htI y) ?_).trans
      (mul_le_mul_of_nonneg_left (hσ.bound g t htI ?_ y hy) (by positivity))
    · simp only [vl_re]
      rcases ht with rfl | rfl
      · exact Or.inl hε₀.le
      · exact Or.inr (Or.inl (by linarith))
    · rcases ht with rfl | rfl
      · exact Or.inl hσ.hε.le
      · exact Or.inr (by linarith [hσ.hε])
  -- the left lines cancel
  have hleft : ∑ g : Grp N, ∫ y : ℝ, T.Aint e σ g (vl 0 y) = 0 := by
    have h1 : ∀ g : Grp N, ∫ y : ℝ, T.Aint e σ g (vl 0 y)
        = (∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl 0 y))
          + ∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl 0 (-y)) := fun g =>
      integral_eq_Ioi_add (hAint g 0 (Or.inl rfl))
    simp only [h1, Finset.sum_add_distrib]
    have h2 : ∑ g : Grp N, ∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl 0 (-y))
        = ∑ g : Grp N, ∫ y in Ioi (0 : ℝ), T.Aint e σ (g + (1, 0)) (vl 0 (-y)) := by
      obtain ⟨F, hF⟩ : ∃ F : Grp N → ℂ,
          F = fun g => ∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl 0 (-y)) := ⟨_, rfl⟩
      have h := Equiv.sum_comp (Equiv.addRight ((1, 0) : Grp N)) F
      simp only [Equiv.coe_addRight] at h
      rw [hF] at h
      exact h.symm
    have h3 : ∀ g : Grp N, ∫ y in Ioi (0 : ℝ), T.Aint e σ (g + (1, 0)) (vl 0 (-y))
        = -∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl 0 y) := by
      intro g
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy' : (0 : ℝ) < y := hy
      simp only [Aint]
      rw [← U_left g hy'.le, hσ.left g y hy', map_neg]
    rw [h2]
    simp only [h3, Finset.sum_neg_distrib]
    ring
  -- the right lines give the periods
  have hσint : ∀ g : Grp N, IntegrableOn (fun y : ℝ => σ g (vl (π / 2) y)) (Ioi 0) := by
    intro g
    have h1 : ContinuousOn (fun y : ℝ => σ g (vl (π / 2) y)) (Ioi 0) :=
      (hσ.cont g).comp (hvc _).continuousOn fun y hy =>
        ⟨(hreg g _ (Or.inr rfl) y (ne_of_gt hy)).1, fun h =>
          (hreg g _ (Or.inr rfl) y (ne_of_gt hy)).2 (hSsub g h)⟩
    refine (hσ.hm.integrableOn).mono' (h1.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    exact hσ.bound g _ hmem (Or.inr (by linarith [hσ.hε])) y (ne_of_gt hy)
  have hright : ∑ g : Grp N, ∫ y : ℝ, T.Aint e σ g (vl (π / 2) y)
      = 2 * π * I * ∑ g, T.ell ((PD N).cj g) (∫ y in Ioi (0 : ℝ), σ g (vl (π / 2) y)) := by
    have h1 : ∀ g : Grp N, ∫ y : ℝ, T.Aint e σ g (vl (π / 2) y)
        = (∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl (π / 2) y))
          + ∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl (π / 2) (-y)) := fun g =>
      integral_eq_Ioi_add (hAint g _ (Or.inr rfl))
    simp only [h1, Finset.sum_add_distrib]
    have h2 : ∑ g : Grp N, ∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl (π / 2) (-y))
        = ∑ g : Grp N, ∫ y in Ioi (0 : ℝ), T.Aint e σ (g - (0, 1)) (vl (π / 2) (-y)) := by
      obtain ⟨F, hF⟩ : ∃ F : Grp N → ℂ,
          F = fun g => ∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl (π / 2) (-y)) := ⟨_, rfl⟩
      have h := Equiv.sum_comp (Equiv.subRight ((0, 1) : Grp N)) F
      simp only [Equiv.subRight_apply] at h
      rw [hF] at h
      exact h.symm
    have h3 : ∀ g : Grp N, ∫ y in Ioi (0 : ℝ), T.Aint e σ (g - (0, 1)) (vl (π / 2) (-y))
        = -(∫ y in Ioi (0 : ℝ), T.Aint e σ g (vl (π / 2) y))
          + 2 * π * I * T.ell ((PD N).cj g) (∫ y in Ioi (0 : ℝ), σ g (vl (π / 2) y)) := by
      intro g
      have hi1 : IntegrableOn (fun y : ℝ => T.Aint e σ g (vl (π / 2) y)) (Ioi 0) :=
        (hAint g _ (Or.inr rfl)).integrableOn
      have hi2 : IntegrableOn
          (fun y : ℝ => 2 * π * I * T.ell ((PD N).cj g) (σ g (vl (π / 2) y))) (Ioi 0) :=
        ((T.ell ((PD N).cj g)).integrable_comp (hσint g)).const_mul _
      have hi1' : IntegrableOn (fun y : ℝ => -T.Aint e σ g (vl (π / 2) y)) (Ioi 0) := hi1.neg
      rw [← (T.ell ((PD N).cj g)).integral_comp_comm (hσint g), ← integral_const_mul,
        ← integral_neg, ← integral_add hi1' hi2]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy' : (0 : ℝ) < y := hy
      have hUr := U_right g hy'.le
      have hU2 : U (g - (0, 1)) (vl (π / 2) (-y)) - e
          = (U g (vl (π / 2) y) - e) - (PD N).cj g := by
        rw [← hUr]
        abel
      simp only [Aint]
      rw [hU2, T.ld_sub ((PD N).cj_mem g) ((he g).2.1 y), hσ.right g y hy', map_neg]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [h2]
    simp only [h3, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  -- conclusion
  have hsum : ∑ g : Grp N, ((∫ y : ℝ, T.Aint e σ g (vl (π / 2) y))
      - ∫ y : ℝ, T.Aint e σ g (vl 0 y))
      = 2 * π * ∑ g, ∑ s ∈ S g, residue (T.Aint e σ g) s (R g s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => hSR g
  rw [Finset.sum_sub_distrib, hleft, hright, sub_zero] at hsum
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this]
  apply mul_left_cancel₀ h2π
  rw [← hsum]
  ring

end FermatTheta

end Azurite.Fermat
