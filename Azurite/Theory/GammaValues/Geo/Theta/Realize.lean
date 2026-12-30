/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Theta/Realize.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Theta.Spec
public import Azurite.Theory.GammaValues.Geo.Theta.Embedding

set_option linter.all false -- as in the upstream build

/-!
# Realization interface

Slight strengthening of `Algebraize` (with specified power).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Theta

open Exponential.Siegel Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}


open AlgebraicGeometry CategoryTheory Limits

variable {S : Scheme.{0}} {P : Power g}

namespace Power

/-- A successful fiber of the construction. -/
structure Realization (P : Power g) (τ : Mat g) (s : S.pt ℂ) where
  A : AGp S
  av : A.AbVar
  f : A.alg.X ⟶ PSpace P.K
  closed : IsClosedImmersion (prod.lift A.alg.π f)
  mark : A.Mark s (Idx g)
  integral : mark.Integral
  eq : mark.J = C τ
  good : P.Good τ
  rep (z : Vec g) :
    PSpace.Rep (f.pt (A.exp s (mark.lie good.siegel eq z)).val) (P.F τ z)

def Realization.model {s : S.pt ℂ} (r : P.Realization τ s) : Model τ s where
  A := r.A
  mark := r.mark
  siegel := r.good.siegel
  av := r.av
  integral := r.integral
  eq := r.eq
  K := P.K
  d := P.d
  pos := P.pos
  f := r.f
  closed := r.closed
  rep z := by
    have hc := (pow_ne_zero P.d r.good.2).isUnit
    have e : (fun i : P.K => θχ i.val τ z ^ P.d) = hc.unit • P.F τ z := by
      funext i
      change _ = θ₀ P.den τ ^ P.d * _
      rw [F, div_pow, mul_div_cancel₀ _ hc.ne_zero]
    rw [e]
    exact (r.rep z).unit_smul _

end Power

class RealizePoints : Prop where
  complex {g : ℕ} {τ : Mat g} {P : Power g} (h : P.Good τ) :
    Nonempty (P.Realization τ (Sp.pt (.id ℂ)))
  arithmetic {g : ℕ} {τ : Mat g} {P : Power g} (h : P.Good τ) (ha : IsArithmetic τ) :
    Nonempty (P.Realization τ qc)

theorem Algebraize.assemblyStep [RealizePoints] : Algebraize where
  complex h K :=
    let ⟨_,hK,hP⟩ := Power.exists_good h K
    let ⟨r⟩ := RealizePoints.complex (hP.self_of_nhds h)
    ⟨r.model, hK⟩
  arithmetic h ha K :=
    let ⟨_,hK,hP⟩ := Power.exists_good h K
    let ⟨r⟩ := RealizePoints.arithmetic (hP.self_of_nhds h) ha
    ⟨r.model, hK⟩

end OAI.NumberTheory.ZetaValues.Theta
