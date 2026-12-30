/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Directional
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

/-!
# Translates of the zero set of an analytic function along a curve

`docs/schneider_beta_plan.md`, F6.  In `E = ℂ^ι`:

* `volume_curve_sub_local` (S1, local): if `ψ` is analytic and `fderiv ψ z₀ v ≠ 0`, then for a
  neighbourhood `Nb` of `z₀` and a curve `γ` differentiable on an open set `J ⊂ ℝ`, the set
  `{γ t − z : t ∈ J, z ∈ Nb, ψ z = 0}` is null.  (Straighten the zero set by the inverse function
  theorem; the set is the image of a map with singular derivative; Sard.)
* `volume_curve_sub_regular` (S1): the same with `z` ranging over all of
  `{ψ = 0 ∧ fderiv ψ z v ≠ 0}` (Lindelöf).
* `exists_word_of_zero` (S2): at a zero of an analytic `θ ≢ 0` some iterated derivative in basis
  directions vanishes while one more derivative does not.
* **`volume_curve_sub_zero`**: `{e : ∃ t ∈ J, θ(γ t − e) = 0}` is null.
-/

namespace Azurite.Theta

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {ι : Type*} [Fintype ι]

theorem volume_curve_sub_local {ψ : (ι → ℂ) → ℂ} (hψ : ∀ z, ContDiffAt ℂ ω ψ z) (v : ι → ℂ)
    {γ : ℝ → ι → ℂ} {J : Set ℝ} (hγ : ∀ t ∈ J, DifferentiableAt ℝ γ t)
    {z₀ : ι → ℂ} (h0 : fderiv ℂ ψ z₀ v ≠ 0) :
    ∃ Nb ∈ 𝓝 z₀, volume {e : ι → ℂ | ∃ t ∈ J, ∃ z ∈ Nb, ψ z = 0 ∧ e = γ t - z} = 0 := by
  classical
  have hv : v ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  -- a functional with `lam v = 1`
  obtain ⟨lam, hlam⟩ : ∃ lam : (ι → ℂ) →L[ℂ] ℂ, lam v = 1 :=
    ⟨(v k)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k, by simp [hk]⟩
  -- the straightening map
  obtain ⟨Υ, hΥ⟩ : ∃ Υ : (ι → ℂ) → ι → ℂ, Υ = fun z => z + (ψ z - lam z) • v := ⟨_, rfl⟩
  have hlamΥ : ∀ z, lam (Υ z) = ψ z := fun z => by
    rw [hΥ]
    simp [hlam]
  have hΥc : ContDiffAt ℂ ω Υ z₀ := by
    rw [hΥ]
    exact contDiffAt_id.add (((hψ z₀).sub lam.contDiff.contDiffAt).smul contDiffAt_const)
  obtain ⟨μ, hμ⟩ : ∃ μ : (ι → ℂ) →L[ℂ] ℂ, μ = fderiv ℂ ψ z₀ - lam := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = fderiv ℂ ψ z₀ v := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := hd ▸ h0
  have hμv : μ v = d - 1 := by rw [hμ, hd]; simp [hlam]
  have hΥd : HasFDerivAt Υ (ContinuousLinearMap.id ℂ (ι → ℂ) + μ.smulRight v) z₀ := by
    rw [hΥ, hμ]
    exact (hasFDerivAt_id z₀).add
      ((((hψ z₀).differentiableAt (by simp)).hasFDerivAt.sub lam.hasFDerivAt).smul_const v)
  let A : (ι → ℂ) ≃L[ℂ] (ι → ℂ) := ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℂ (ι → ℂ) + μ.smulRight v)
    (ContinuousLinearMap.id ℂ (ι → ℂ) - (d⁻¹ • μ).smulRight v)
    (ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, map_sub, map_smul, hμv, smul_eq_mul]
      have hc : μ y - d⁻¹ * μ y - d⁻¹ * μ y * (d - 1) = 0 := by field_simp; ring
      calc y + μ y • v - (d⁻¹ * μ y) • (v + (d - 1) • v)
          = y + (μ y - d⁻¹ * μ y - d⁻¹ * μ y * (d - 1)) • v := by module
        _ = y := by rw [hc, zero_smul, add_zero])
    (ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, map_add, map_smul, hμv, smul_eq_mul]
      have hc : μ y - d⁻¹ * μ y - μ y * (d⁻¹ * (d - 1)) = 0 := by field_simp; ring
      calc y - (d⁻¹ * μ y) • v + μ y • (v - (d⁻¹ * (d - 1)) • v)
          = y + (μ y - d⁻¹ * μ y - μ y * (d⁻¹ * (d - 1))) • v := by module
        _ = y := by rw [hc, zero_smul, add_zero])
  have hΥd' : HasFDerivAt Υ (A : (ι → ℂ) →L[ℂ] (ι → ℂ)) z₀ := hΥd
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph (ι → ℂ) (ι → ℂ),
      Φ = hΥc.toOpenPartialHomeomorph Υ hΥd' hω := ⟨_, rfl⟩
  have hΦcoe : ∀ z, Φ z = Υ z := fun z => by rw [hΦ]; rfl
  have hz₀s : z₀ ∈ Φ.source := by
    rw [hΦ]
    exact hΥc.mem_toOpenPartialHomeomorph_source hΥd' hω
  have hsymm : ContDiffAt ℂ ω Φ.symm (Υ z₀) := by
    rw [hΦ]
    exact hΥc.to_localInverse hΥd' hω
  -- an open set on which the inverse is differentiable
  obtain ⟨O, hOsub, hOo, hOmem⟩ := _root_.eventually_nhds_iff.mp
    ((hsymm.eventually (by simp)).and (Φ.open_target.eventually_mem
      (by rw [← hΦcoe]; exact Φ.map_source hz₀s)))
  have hNb : Φ.source ∩ Υ ⁻¹' O ∈ 𝓝 z₀ :=
    inter_mem (Φ.open_source.mem_nhds hz₀s)
      (hΥc.continuousAt.preimage_mem_nhds (hOo.mem_nhds hOmem))
  refine ⟨Φ.source ∩ Υ ⁻¹' O, hNb, ?_⟩
  -- the parametrization
  obtain ⟨P, hP⟩ : ∃ P : (ι → ℂ) → ι → ℂ,
      P = fun u => γ (lam u).re - Φ.symm (u - lam u • v) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set (ι → ℂ), D = {u | (lam u).re ∈ J ∧ u - lam u • v ∈ O} := ⟨_, rfl⟩
  have hPd : ∀ u ∈ D, DifferentiableAt ℝ P u := by
    intro u hu
    rw [hD] at hu
    rw [hP]
    have h1 : DifferentiableAt ℝ (fun u : ι → ℂ => (lam u).re) u :=
      (Complex.reCLM.differentiableAt).comp u ((lam.restrictScalars ℝ).differentiableAt)
    have h2 : DifferentiableAt ℝ (fun u : ι → ℂ => u - lam u • v) u :=
      differentiableAt_id.sub (((lam.restrictScalars ℝ).differentiableAt).smul_const v)
    have h3 : DifferentiableAt ℝ Φ.symm (u - lam u • v) :=
      (((hOsub _ hu.2).1).differentiableAt (by simp)).restrictScalars ℝ
    exact ((hγ _ hu.1).comp u h1).sub (h3.comp u h2)
  have hPinv : ∀ (u : ι → ℂ) (s : ℝ), P (u + (s : ℂ) • (I • v)) = P u := by
    intro u s
    rw [hP]
    have e1 : lam (u + (s : ℂ) • (I • v)) = lam u + s * I := by simp [hlam]
    have e2 : u + (s : ℂ) • (I • v) - (lam u + s * I) • v = u - lam u • v := by
      rw [add_smul, smul_smul]
      abel
    simp only [e1, e2]
    congr 2
    simp
  have hnull : volume (P '' D) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
      (f' := fun u => fderiv ℝ P u)
      (fun u hu => (hPd u hu).hasFDerivAt.hasFDerivWithinAt) (fun u hu => ?_)
    have hker : fderiv ℝ P u (I • v) = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => P (u + (s : ℂ) • (I • v))) (fderiv ℝ P u (I • v)) 0 := by
        have hline : HasDerivAt (fun s : ℝ => u + (s : ℂ) • (I • v)) (I • v) 0 := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const (I • v)).const_add u
          simpa using this
        have hP0 : HasFDerivAt P (fderiv ℝ P u) (u + ((0 : ℝ) : ℂ) • (I • v)) := by
          simpa using (hPd u hu).hasFDerivAt
        exact hP0.comp_hasDerivAt 0 hline
      have h2 : HasDerivAt (fun s : ℝ => P (u + (s : ℂ) • (I • v))) 0 0 := by
        simp only [hPinv]
        exact hasDerivAt_const 0 (P u)
      exact h1.unique h2
    have hne : I • v ≠ 0 := smul_ne_zero I_ne_zero hv
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have : I • v ∈ LinearMap.ker ((fderiv ℝ P u : (ι → ℂ) →L[ℝ] (ι → ℂ))
        : (ι → ℂ) →ₗ[ℝ] (ι → ℂ)) := LinearMap.mem_ker.mpr hker
    rw [hbot, Submodule.mem_bot] at this
    exact hne this
  refine measure_mono_null ?_ hnull
  rintro e ⟨t, ht, z, ⟨hzs, hzO⟩, hz0, rfl⟩
  have hlz : lam (Υ z) = 0 := by rw [hlamΥ, hz0]
  refine ⟨Υ z + (t : ℂ) • v, ?_, ?_⟩
  · rw [hD]
    have e1 : lam (Υ z + (t : ℂ) • v) = t := by simp [hlz, hlam]
    refine ⟨by rw [e1]; simpa using ht, ?_⟩
    rw [e1, add_sub_cancel_right]
    exact hzO
  · rw [hP]
    have e1 : lam (Υ z + (t : ℂ) • v) = t := by simp [hlz, hlam]
    simp only [e1, add_sub_cancel_right, Complex.ofReal_re]
    rw [← hΦcoe, Φ.left_inv hzs]

/-- **S1.**  The translates along a differentiable curve of the regular part of the zero set of
an analytic function form a null set. -/
theorem volume_curve_sub_regular {ψ : (ι → ℂ) → ℂ} (hψ : ∀ z, ContDiffAt ℂ ω ψ z) (v : ι → ℂ)
    {γ : ℝ → ι → ℂ} {J : Set ℝ} (hγ : ∀ t ∈ J, DifferentiableAt ℝ γ t) :
    volume {e : ι → ℂ | ∃ t ∈ J, ∃ z, ψ z = 0 ∧ fderiv ℂ ψ z v ≠ 0 ∧ e = γ t - z} = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Set (ι → ℂ), M = {z | ψ z = 0 ∧ fderiv ℂ ψ z v ≠ 0} := ⟨_, rfl⟩
  have hloc : ∀ z₀ ∈ M, ∃ Nb ∈ 𝓝 z₀,
      volume {e : ι → ℂ | ∃ t ∈ J, ∃ z ∈ Nb, ψ z = 0 ∧ e = γ t - z} = 0 := fun z₀ hz₀ => by
    rw [hM] at hz₀
    exact volume_curve_sub_local hψ v hγ hz₀.2
  choose! Nb hNb hnull using hloc
  obtain ⟨c, hcM, hcc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := Nb) (s := M) fun z hz => mem_nhdsWithin_of_mem_nhds (hNb z hz)
  refine measure_mono_null (t := ⋃ z₀ ∈ c,
    {e : ι → ℂ | ∃ t ∈ J, ∃ z ∈ Nb z₀, ψ z = 0 ∧ e = γ t - z}) ?_
    ((measure_biUnion_null_iff hcc).mpr fun z₀ hz₀ => hnull z₀ (hcM hz₀))
  rintro e ⟨t, ht, z, hz0, hzv, rfl⟩
  have hzM : z ∈ M := by rw [hM]; exact ⟨hz0, hzv⟩
  obtain ⟨z₀, hz₀, hzNb⟩ := mem_iUnion₂.mp (hcover hzM)
  exact mem_iUnion₂.mpr ⟨z₀, hz₀, t, ht, z, hzNb, hz0, rfl⟩

open Azurite.SchneiderBeta in
/-- **S2.**  At a zero of an analytic function that is not identically zero, some iterated
derivative in basis directions vanishes while one more derivative does not. -/
theorem exists_word_of_zero [DecidableEq ι] {θ : (ι → ℂ) → ℂ} (hθ : ∀ z, ContDiffAt ℂ ω θ z)
    (hne : ∃ z, θ z ≠ 0) {z : ι → ℂ} (hz : θ z = 0) :
    ∃ (w : List ι) (b : ι),
      ddw (w.map fun i => (Pi.single i 1 : ι → ℂ)) θ z = 0 ∧
      fderiv ℂ (ddw (w.map fun i => (Pi.single i 1 : ι → ℂ)) θ) z (Pi.single b 1) ≠ 0 := by
  have hex : ∃ u : List ι, ddw (u.map fun i => (Pi.single i 1 : ι → ℂ)) θ z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev : θ =ᶠ[𝓝 z] 0 := by
      refine eventually_zero_of_ddw (hθ z) fun vs => ?_
      refine ddw_eq_zero_of_basis (fun i => (Pi.single i 1 : ι → ℂ)) vs.length (hθ z)
        (fun u _ => hall u) vs rfl fun v _ => ⟨v, ?_⟩
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have han : AnalyticOnNhd ℂ θ univ := fun x _ => (hθ x).analyticAt
    obtain ⟨x, hx⟩ := hne
    exact hx (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) hev (mem_univ x))
  have hP : ∃ n : ℕ, ∃ u : List ι, u.length = n ∧
      ddw (u.map fun i => (Pi.single i 1 : ι → ℂ)) θ z ≠ 0 :=
    ⟨_, hex.choose, rfl, hex.choose_spec⟩
  have hdec : DecidablePred fun n : ℕ => ∃ u : List ι, u.length = n ∧
      ddw (u.map fun i => (Pi.single i 1 : ι → ℂ)) θ z ≠ 0 := Classical.decPred _
  obtain ⟨u, hul, hu⟩ := Nat.find_spec hP
  have hmin : ∀ u' : List ι, u'.length < u.length →
      ddw (u'.map fun i => (Pi.single i 1 : ι → ℂ)) θ z = 0 := by
    intro u' hlt
    by_contra h
    exact Nat.find_min hP (hul ▸ hlt) ⟨u', rfl, h⟩
  rcases List.eq_nil_or_concat u with rfl | ⟨w, b, rfl⟩
  · exact absurd hz (by simpa using hu)
  · refine ⟨w, b, hmin w (by simp), ?_⟩
    rw [List.concat_eq_append, List.map_append, ddw_append] at hu
    exact hu

open Azurite.SchneiderBeta in
/-- **The translates of the zero set of an analytic function along a differentiable curve form
a null set.** -/
theorem volume_curve_sub_zero [DecidableEq ι] {θ : (ι → ℂ) → ℂ} (hθ : ∀ z, ContDiffAt ℂ ω θ z)
    (hne : ∃ z, θ z ≠ 0) {γ : ℝ → ι → ℂ} {J : Set ℝ} (hγ : ∀ t ∈ J, DifferentiableAt ℝ γ t) :
    volume {e : ι → ℂ | ∃ t ∈ J, θ (γ t - e) = 0} = 0 := by
  have hc : Countable ι := Finite.to_countable
  refine measure_mono_null (t := ⋃ (p : List ι × ι),
    {e : ι → ℂ | ∃ t ∈ J, ∃ z, ddw (p.1.map fun i => (Pi.single i 1 : ι → ℂ)) θ z = 0 ∧
      fderiv ℂ (ddw (p.1.map fun i => (Pi.single i 1 : ι → ℂ)) θ) z (Pi.single p.2 1) ≠ 0 ∧
      e = γ t - z}) ?_ (measure_iUnion_null fun p =>
        volume_curve_sub_regular (fun z => contDiffAt_ddw _ (hθ z)) _ hγ)
  rintro e ⟨t, ht, h0⟩
  obtain ⟨w, b, h1, h2⟩ := exists_word_of_zero hθ hne h0
  exact mem_iUnion.mpr ⟨(w, b), t, ht, γ t - e, h1, h2, by abel⟩

end Azurite.Theta
