/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/An/IFT.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Geo.An.Immersion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option linter.all false -- as in the upstream build

/-! # Holomorphic inverse function and immersion criterion -/

public section
noncomputable section

open Filter Topology Function
open scoped ContDiff

namespace OAI.NumberTheory.ZetaValues.Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [Plots F] [IsHolModel F]
  {f : E → F} {x : E}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem HolIsoAt.of_fderiv_bijective (h : HolAt f x)
    (hd : Bijective (fderiv ℂ f x)) : HolIsoAt f x := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ f x)
    (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2)
  have hc := h.analyticAt.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) x :=
    hc.hasStrictFDerivAt (hc.differentiableAt pn).hasFDerivAt pn
  exact ⟨h,_,holAt_of_analyticAt (hc.to_localInverse hs.hasFDerivAt pn).analyticAt,
    hs.eventually_left_inverse,hs.eventually_right_inverse⟩

theorem HolImmersionAt.of_fderiv_injective (h : HolAt f x)
    (hd : Injective (fderiv ℂ f x)) : HolImmersionAt f x := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨p,hp⟩ := (fderiv ℂ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hd)
  let q := p.toContinuousLinearMap
  have ih : HolIsoAt (q ∘ f) x := by
    refine .of_fderiv_bijective ((holAt_of_analyticAt (q.analyticAt _)).comp h) ?_
    rw [(q.hasFDerivAt.comp x h.analyticAt.differentiableAt.hasFDerivAt).fderiv]
    change Bijective (p ∘ₗ (fderiv ℂ f x).toLinearMap)
    rw [hp]
    exact bijective_id
  exact .of_comp (holAt_of_analyticAt (q.analyticAt _)) h ih.holImmersionAt

theorem HolIsoAt.fderiv_bijective (h : HolIsoAt f x) : Bijective (fderiv ℂ f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.fderivEquivC hx).bijective

theorem HolImmersionAt.fderiv_injective (h : HolImmersionAt f x) :
    Injective (fderiv ℂ f x) := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  have he := e.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_id, fderiv_comp x hg.analyticAt.differentiableAt h.holAt.analyticAt.differentiableAt] at he
  refine LeftInverse.injective (g := fderiv ℂ g (f x)) fun v => ?_
  exact DFunLike.congr_fun he v

theorem holIsoAt_iff_fderiv :
    HolIsoAt f x ↔ HolAt f x ∧ Bijective (fderiv ℂ f x) :=
  ⟨fun h => ⟨h.holAt,h.fderiv_bijective⟩, fun h => .of_fderiv_bijective h.1 h.2⟩

theorem holImmersionAt_iff_fderiv :
    HolImmersionAt f x ↔ HolAt f x ∧ Injective (fderiv ℂ f x) :=
  ⟨fun h => ⟨h.holAt,h.fderiv_injective⟩, fun h => .of_fderiv_injective h.1 h.2⟩

end OAI.NumberTheory.ZetaValues.Analytic
