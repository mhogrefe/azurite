/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section10Residue
public import Azurite.Texts.DLMF.Chapter1.Section6GaussExamples

@[expose] public section

/-!
# The phase principle on rectangles

These are the counting tools for §7.13. The boundary of a rectangle (`Rect`, §1.6) is a
positively oriented Jordan curve whose interior is the open rectangle. Given a continuous phase
`θ` of an entire `F` along the boundary, `(θ(4) − θ(0))/(2π)` is the number of zeros of `F` in
the open rectangle, counted with multiplicity (`rect_phase_principle`, from DLMF 1.10.9).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

namespace Rect

variable (R : Rect)

theorem path_mem {k : ℕ} (hk : k < 4) {t : ℝ} (ht : t ∈ Ico (k : ℝ) (k + 1)) :
    R.path t = R.seg k t := R.path_eq_seg hk ⟨ht.1, ht.2.le⟩

/-- The boundary path is one-to-one on `[0, 4)`. -/
theorem injOn_path : InjOn R.path (Ico 0 4) := by
  have hu := R.hu
  have hv := R.hv
  have piece : ∀ t ∈ Ico (0 : ℝ) 4, ∃ k : ℕ, k < 4 ∧ t ∈ Ico (k : ℝ) (k + 1) := by
    intro t ht
    by_cases h1 : t < 1
    · exact ⟨0, by norm_num, by simp [ht.1, h1]⟩
    by_cases h2 : t < 2
    · exact ⟨1, by norm_num, by norm_num; constructor <;> linarith⟩
    by_cases h3 : t < 3
    · exact ⟨2, by norm_num, by norm_num; constructor <;> linarith⟩
    · exact ⟨3, by norm_num, by norm_num; constructor <;> linarith [ht.2]⟩
  intro s hs t ht hst
  obtain ⟨k, hk, hks⟩ := piece s hs
  obtain ⟨l, hl, hlt⟩ := piece t ht
  rw [R.path_mem hk hks, R.path_mem hl hlt] at hst
  obtain ⟨hs1, hs2⟩ := hks
  obtain ⟨ht1, ht2⟩ := hlt
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  interval_cases k <;> interval_cases l <;>
    simp only [seg0, seg1, seg2, seg3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add] at h1 h2 hs1 hs2 ht1 ht2 <;> norm_num at hs1 hs2 ht1 ht2
  all_goals first
    | (have := mul_right_cancel₀ (sub_ne_zero.2 hu.ne') (add_left_cancel h1); linarith)
    | (have := mul_right_cancel₀ (sub_ne_zero.2 hv.ne') (add_left_cancel h2); linarith)
    | (have := mul_right_cancel₀ (sub_ne_zero.2 hu.ne'.symm) (add_left_cancel h1); linarith)
    | (have := mul_right_cancel₀ (sub_ne_zero.2 hv.ne'.symm) (add_left_cancel h2); linarith)
    | nlinarith

theorem isSimpleClosed : IsSimpleClosedPlanePath R.path 0 4 :=
  ⟨R.injOn_path, by rw [R.path_zero, R.path_four]⟩

theorem isJordanCurve : JordanCurve.IsJordanCurve (toComplexPath R.path) 0 4 :=
  isJordanCurve_toComplexPath (by norm_num) R.isSimpleClosed R.piecewise

/-- The interior of the boundary curve is the open rectangle. -/
theorem jordanInterior_eq :
    JordanCurve.jordanInterior (toComplexPath R.path) 0 4 =
      {z : ℂ | z.re ∈ Ioo R.u₀ R.u₁ ∧ z.im ∈ Ioo R.v₀ R.v₁} := by
  rw [← preimage_planeInterior, planeInterior_eq]
  ext z
  simp [openSet, Complex.measurableEquivRealProd]

theorem toComplexPath_eq_seg {k : ℕ} (hk : k < 4) {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    toComplexPath R.path t = ⟨(R.seg k t).1, (R.seg k t).2⟩ := by
  simp [toComplexPath, R.path_eq_seg hk ht]

end Rect

/-- **The phase principle on a rectangle**: if `F` is entire, does not vanish on the boundary of
`R`, and `θ` is a continuous phase of `F` along the boundary path, then the zeros of `F` in the
open rectangle, counted with multiplicity, number `(θ(4) − θ(0))/(2π)`. -/
theorem rect_phase_principle (R : Rect) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 4, F (toComplexPath R.path t) ≠ 0) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc 0 4))
    (hph : ∀ t ∈ Icc (0 : ℝ) 4,
      F (toComplexPath R.path t) = ‖F (toComplexPath R.path t)‖ * cexp (θ t * I)) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ (z.re ∈ Ioo R.u₀ R.u₁ ∧ z.im ∈ Ioo R.v₀ R.v₁) ∧ F z = 0) ∧
      (∀ z ∈ Z, analyticOrderAt F z ≠ ⊤) ∧
      ((∑ z ∈ Z, (analyticOrderAt F z).toNat : ℕ) : ℝ) = (θ 4 - θ 0) / (2 * π) := by
  classical
  have hJ := R.isJordanCurve
  have hC : ∀ z ∈ toComplexPath R.path '' Icc 0 4, F z ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩; exact hF0 t ht
  obtain ⟨Z, hZ, hZtop⟩ := exists_zeros_finset R.piecewise hJ isOpen_univ (subset_univ _)
    hF.differentiableOn hC
  rw [R.jordanInterior_eq] at hZ
  refine ⟨Z, fun z => (hZ z).trans (by simp), hZtop, ?_⟩
  have hT : ↑Z ⊆ JordanCurve.jordanInterior (toComplexPath R.path) 0 4 := by
    intro z hz
    rw [R.jordanInterior_eq]
    exact ((hZ z).1 hz).1
  have h := dlmf_1_10_9_phase R.piecewise hJ R.isPositivelyOriented isOpen_univ (subset_univ _)
    hT (hF.differentiableOn.mono sdiff_subset) (fun z hz => ?_)
    (fun z => ((analyticOrderAt F z).toNat : ℤ))
    (fun t ht => exists_factor_of_analyticOrderAt (hF.analyticAt t) (hZtop t ht)) hθ hph
  · rw [← h]
    push_cast
    rfl
  · obtain ⟨hz1, hz2⟩ := hz
    rcases hz1 with hz1 | hz1
    · intro h0
      refine hz2 ((hZ z).2 ⟨?_, h0⟩)
      rwa [R.jordanInterior_eq] at hz1
    · exact hC z hz1

end Azurite.DLMF
