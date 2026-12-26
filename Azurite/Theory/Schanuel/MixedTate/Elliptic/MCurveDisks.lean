/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Elliptic/MCurveDisks.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Geo.Analytic.Chart
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

set_option linter.all false -- as in the upstream build

section

/-!
# Modular curve models: interface

Used in the construction involving modular L-values.

We use a model of the compactified curve X₁(M), M ≥ 5, over ℚ with the cusp
at ∞ rational and with a rational q-expansion principle there. Over the
uncompactified curve we also use an elliptic curve with a rational section.
It has periods `Mz,1` (not `z,1`) and section given by `z`. Informally:
the base curve with its analytic uniformization is the curve classifying
embeddings of μ_M; our family is the quotient by the marked subgroup,
with a section from the duality pairing.

Instead of moduli descriptions or canonicity we use explicit analytic
properties throughout, and construct everything needed, including the
compactification and the rational structure, from scratch. `Model` collects
data and basic properties. There will be further data (regular functions
for dlog symbols). Existence statements and further properties (one-forms /
cusp forms identification) are separate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open UpperHalfPlane CongruenceSubgroup MatrixGroups
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open OAI.NumberTheory.Transcendence.Analytic

def ChartAt {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    (f : X → Y) (x : X) : Prop :=
  ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end

end

section

/-!
# Local charts and upper half plane plots

Analytic support for the geometry of modular curve models.
-/

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane MatrixGroups OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-! ## `ChartAt` API -/

namespace ChartAt

variable {X Y Z W : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W] {x : X} {z : Z} {f : X → Y}

lemma regAt (h : ChartAt f x) {k : Reg} : RegAt k f x := by
  obtain ⟨e, he, rfl⟩ := h
  exact (e.regAt he).mono k.le_hol

lemma map_nhds (h : ChartAt f x) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he, rfl⟩ := h
  exact e.map_nhds_eq he

lemma exists_inverse (h : ChartAt f x) : ∃ g : Y → X, RegAt .hol g (f x) ∧
    (∀ᶠ t in 𝓝 x, g (f t) = t) ∧ (∀ᶠ t in 𝓝 (f x), f (g t) = t) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e.symm, e.symm_regAt (e.map_source he), e.eventually_left_inv he,
    e.eventually_right_inv (e.map_source he)⟩


lemma of_inverse (g : Y → X) (hf : RegAt .hol f x) (hg : RegAt .hol g (f x))
    (hl : ∀ᶠ t in 𝓝 x, g (f t) = t) (hr : ∀ᶠ t in 𝓝 (f x), f (g t) = t) :
    ChartAt f x := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hl.and hf.eventually)
  obtain ⟨V, hV, hv, hy⟩ := mem_nhds_iff.mp (hr.and hg.eventually)
  have hc : ContinuousOn f U := fun _ ht => (hU ht).2.continuousAt.continuousWithinAt
  have hd : ContinuousOn g V := fun _ ht => (hV ht).2.continuousAt.continuousWithinAt
  let e : PartialEquiv X Y := {
    toFun := f, invFun := g, source := U ∩ f ⁻¹' V, target := V ∩ g ⁻¹' U
    map_source' := fun t ht =>
      ⟨ht.2, show g (f t) ∈ U by rw [(hU ht.1).1]; exact ht.1⟩
    map_target' := fun t ht =>
      ⟨ht.2, show f (g t) ∈ V by rw [(hV ht.1).1]; exact ht.1⟩
    left_inv' := fun _ ht => (hU ht.1).1
    right_inv' := fun _ ht => (hV ht.1).1
  }
  exact ⟨RegChart.ofPartialEquiv e (hc.isOpen_inter_preimage ho hv)
    (hd.isOpen_inter_preimage hv ho) (fun _ ht => (hU ht.1).2) (fun _ ht => (hV ht.1).2),
    ⟨hx, hy⟩, rfl⟩


lemma congr (h : ChartAt f x) {f' : X → Y} (he : f =ᶠ[𝓝 x] f') : ChartAt f' x := by
  obtain ⟨g, hg, hl, hr⟩ := h.exists_inverse
  apply of_inverse g (h.regAt.congr he) (he.self_of_nhds ▸ hg)
  · filter_upwards [hl, he] with t ht ht'
    rwa [← ht']
  · rw [← he.self_of_nhds]
    have lt : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa [hl.self_of_nhds] using hg.continuousAt.tendsto
    filter_upwards [hr, lt.eventually he] with t ht ht'
    exact ht'.symm.trans ht

lemma comp {g : Y → Z} (hg : ChartAt g (f x)) (hf : ChartAt f x) :
    ChartAt (g ∘ f) x := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  refine ⟨e.trans d, ?_, rfl⟩
  rw [RegChart.trans_source]
  exact ⟨he, hd⟩

end ChartAt

/-! ## Upper half plane -/

instance : Plots ℍ := Plots.induced (fun z : ℍ => (z : ℂ))

variable {k : Reg} {X : Type*} [TopologicalSpace X] [Plots X]

@[fun_prop] lemma regAt_upper_coe {z : ℍ} : RegAt k (fun w : ℍ => (w : ℂ)) z :=
  regAt_induced _ continuous_coe

lemma regAt_upper_iff {f : X → ℍ} {x : X} :
    RegAt k f x ↔ RegAt k (fun t => (f t : ℂ)) x :=
  regAt_induced_iff _ isEmbedding_coe.isInducing

@[fun_prop] lemma regAt_ofComplex {z : ℂ} (hz : 0 < z.im) : RegAt k ofComplex z :=
  regAt_upper_iff.mpr (regAt_id.congr (eventuallyEq_coe_comp_ofComplex hz).symm)

lemma chart_upper_coe (z : ℍ) : ChartAt (fun w : ℍ => (w : ℂ)) z :=
  .of_inverse ofComplex regAt_upper_coe (regAt_ofComplex z.im_pos)
    (.of_forall ofComplex_apply) (eventuallyEq_coe_comp_ofComplex z.im_pos)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end

end

/-!
# Uniformization and disks

Let H be a finite index neat subgroup of SL₂(ℤ) (e.g. contained in
Γ₁(M), M≥5, or Γ(M), M≥3).
On any compact smooth curve with an open ℍ / H and finite frontier,
disk parameters for cusps.

The cusp q-disk of the correct width is a chart on the punctured disk
near 0 by elementary fundamental domain calculations. It has no cluster
points in the open as q → 0. So by connectedness it tends to a limit;
this gives the extension over 0. Being injective, it is again a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology Set UpperHalfPlane CongruenceSubgroup MatrixGroups
open OAI.NumberTheory.Transcendence.Analytic

/-! ## Curve charts -/

variable {X : Type*} [TopologicalSpace X] [Plots X]

/-- A locally injective holomorphic map of curves is locally an isomorphism. -/
lemma chartAt_of_univalent_complex {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) (hi : InjOn f s) :
    ChartAt f z := by
  let g := Function.invFunOn f s
  have left : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have nonconst (w : ℂ) (hw : s ∈ 𝓝 w) :
      ¬ ∀ᶠ y in 𝓝 w, f y = f w := by
    intro h
    obtain ⟨y, ⟨hy,e⟩,ne⟩ := (((eventually_mem_set.mpr hw).and h).filter_mono
      (nhdsWithin_le_nhds (s := {w}ᶜ)) |>.and (eventually_mem_nhdsWithin)).exists
    exact ne (hi hy (mem_of_mem_nhds hw) e)
  have map (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) :
      map f (𝓝 w) = 𝓝 (f w) :=
    le_antisymm ha.continuousAt
      (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left (nonconst w hw))
  have d : ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
    refine hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    obtain ⟨u,hu,op,hz⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
    have ho := op.isOpen_inter_preimage_of_deriv_eq_zero
      (fun w hw => (hu hw).1.differentiableAt.differentiableWithinAt)
      (fun w hw => (hu hw).2) {f z}
    exact nonconst z hs ((ho.eventually_mem ⟨hz,rfl⟩).mono fun _ hw => hw.2)
  have rg : ∀ᶠ y in 𝓝 (f z), f (g y) = y := by
    rw [←map z hs hf, eventually_map]
    filter_upwards [hs] with w hw
    rw [left hw]
  have cg (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) : ContinuousAt g (f w) := by
    rw [ContinuousAt, ← map w hw ha, tendsto_map'_iff, left (mem_of_mem_nhds hw)]
    exact tendsto_id.congr' (by filter_upwards [hw] with y hy; exact (left hy).symm)
  have dg : ∀ᶠ y in 𝓝[≠] (f z), DifferentiableAt ℂ g y := by
    rw [eventually_nhdsWithin_iff]
    have eh := rg.eventually_nhds
    rw [←map z hs hf, eventually_map] at eh ⊢
    filter_upwards [eh, eventually_mem_nhds_iff.mpr hs, hf.eventually_analyticAt,
      eventually_nhdsWithin_iff.mp d] with w hw hu ha hn hne
    have hd := hn (show w ≠ z from ne_of_apply_ne f hne)
    refine (HasDerivAt.of_local_left_inverse (cg w hu ha) ?_ hd hw).differentiableAt
    rw [left (mem_of_mem_nhds hu)]
    exact ha.differentiableAt.hasDerivAt
  have ag := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt dg
    (cg z hs hf)
  exact .of_inverse g (holAt_iff.mpr hf) (holAt_iff.mpr ag)
    (by filter_upwards [hs] with y hy; exact left hy) rg

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
