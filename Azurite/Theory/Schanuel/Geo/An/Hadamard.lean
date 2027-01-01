/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Geo/An/Hadamard.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Geo.Analytic.SCV
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Analytic.Constructions

set_option linter.all false -- as in the upstream build

/-!
# Analytic Hadamard lemma

A holomorphic function (finite-dimensional source, Banach target) locally
admits a holomorphic divided difference with values in continuous linear maps.
For later use with division arguments, we include auxiliary results on
parametric integration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Set Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

public section

local instance (a b : ℝ) : CompactSpace (uIcc a b) :=
  inferInstanceAs (CompactSpace (Icc _ _))

def intervalCLM (a b : ℝ) : C(uIcc a b, F) →L[ℂ] F :=
  let p : ℝ → uIcc a b := projIcc _ _ inf_le_sup
  LinearMap.mkContinuous
    { toFun := fun f : C(uIcc a b, F) => ∫ t in a..b, f (p t)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_smul c (fun t => f (p t)) }
    |b - a| fun f => by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => f.norm_coe_le_norm _)

attribute [local implicit_reducible] Set.uIcc in
theorem intervalCLM_eq {a b : ℝ} (f : C(uIcc a b, F)) (g : ℝ → F)
    (h : ∀ t, f t = g t) : intervalCLM a b f = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr (f := fun t => f (projIcc _ _ inf_le_sup t)) fun t ht => ?_
  simp only [h, projIcc_of_mem _ ht]

section param

variable [FiniteDimensional ℂ E] [CompleteSpace F] {x : E} {U : Set E}

/-- Analytic dependence of a continuous function on parameters. -/
theorem analyticAt_mkD {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : E → K → F}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (ha : ∀ y ∈ U, ∀ k, AnalyticAt ℂ (fun z => f z k) y) (d : C(K, F)) :
    AnalyticAt ℂ (fun y => ContinuousMap.mkD (f y) d) x := by
  rw [analyticAt_continuousMap_iff]
  filter_upwards [eventually_eventually_nhds.mpr hU] with y hy
  refine ⟨(ContinuousMap.continuousOn_mkD_of_uncurry _ _ hc).continuousAt hy, fun k =>
    (ha y (mem_of_mem_nhds hy) k).congr ?_⟩
  filter_upwards [hy] with z hz
  symm
  exact ContinuousMap.mkD_apply_of_continuous
    (hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hz, trivial⟩)

theorem analyticAt_intervalIntegral {a b : ℝ} {f : E → ℝ → F}
    (hU : U ∈ 𝓝 x) (hc : ContinuousOn (Function.uncurry f) (U ×ˢ uIcc a b))
    (ha : ∀ y ∈ U, ∀ t ∈ uIcc a b, AnalyticAt ℂ (fun z => f z t) y) :
    AnalyticAt ℂ (fun y => ∫ t in a..b, f y t) x := by
  let g (y : E) (t : uIcc a b) := f y t
  have hg : ContinuousOn (Function.uncurry g) (U ×ˢ univ) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, p.2.2⟩)
  refine (((intervalCLM a b).analyticAt _).comp
    (analyticAt_mkD hU hg (fun y hy t => ha y hy _ t.2) 0)).congr ?_
  filter_upwards [hU] with y hy
  exact intervalCLM_eq _ _ fun t => ContinuousMap.mkD_apply_of_continuous
    (hg.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hy, trivial⟩)

end param

end

end OAI.NumberTheory.Transcendence.Analytic
