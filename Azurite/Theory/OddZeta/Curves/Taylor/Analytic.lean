/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/Taylor/Analytic.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.Taylor.Basic
public import Azurite.Theory.OddZeta.Shared.TaylorSeries

set_option linter.all false -- as in the upstream build

/-! # Analytic realization of ordinary Taylor series on covers

An analytic branch recovers exactly the formal Taylor series of each function
on a cover, by infinitesimal uniqueness. Thus also the derivative etc.
-/

public section

namespace OAI.NumberTheory.ZetaValues.Curves.Cover

open Filter PowerSeries
open scoped Topology

variable {k : Type} [Field k] {L : Line k} (A : Cover L) {ι : k →+* ℂ}
variable {z₀ : ℂ} {p : ℂ → A.Pt ι}
    (hz : ∀ᶠ z in 𝓝 z₀, A.z (p z) = z)
    (h : ∀ a, AnalyticAt ℂ (fun z => p z a) z₀)
include hz h

theorem taylorSeries_eq_taylor (a : A) :
    taylorSeries z₀ (fun z => p z a) = A.taylor (p z₀) a := by
  let T : A →+* PowerSeries ℂ := {
    toFun a := taylorSeries z₀ fun z => p z a
    map_zero' := by simp
    map_one' := by simp
    map_add' := by
      intro a b
      simp only [map_add]
      exact taylorSeries_fun_add (h a) (h b)
    map_mul' := by
      intro a b
      simp only [map_mul]
      exact taylorSeries_fun_mul (h a) (h b) }
  refine (A.taylor_eq (p z₀) T ?_ ?_ ?_ a).symm
  · simp [T]
  · rw [hz.self_of_nhds, add_comm, ← taylorSeries_id]
    exact taylorSeries_congr hz
  · exact fun _ => constantCoeff_taylorSeries ..

theorem hasDerivAt_δ (a : A) :
    HasDerivAt (fun z => p z a) (p z₀ (A.δ a)) z₀ := by
  rw [← hasse_one, ← coeff_taylor, ← taylorSeries_eq_taylor A hz h,
      coeff_one_taylorSeries]
  exact (h a).differentiableAt.hasDerivAt

end OAI.NumberTheory.ZetaValues.Curves.Cover
