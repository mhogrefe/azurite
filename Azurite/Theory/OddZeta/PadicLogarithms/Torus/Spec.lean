/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Torus/Spec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Mobile.Spec
public import Azurite.Theory.OddZeta.PadicLogarithms.TorusData

set_option linter.all false -- as in the upstream build

/-!
# Torus worlds: interface

We construct arithmetic moves for the mobile sensor from finitely many
logarithms of algebraic numbers, with a finite-place bridge to trivial
logarithms. The comparison and finite-level actions are taken through an
arbitrary natural representation of the affine group (with a probe).

`Spec` is the assembly input to the deduction of the p-adic logarithm law.
Its dependence on parameters allows varying height data after fixing the
finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.PadicLogarithms.Torus

open Mobile Matrix Filter

variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {c : Config} {J : Type}

structure Ready (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w : World B c J) : Prop where
  period : w.P false = A.period L
  height : w.H ≤ Real.exp ((c.s : ℝ)^40) * c.goodPrec
  valid : w.Valid
  good : w.Good
  localizes : w.Localizes
  remarks (σ : GK K) : w.Remarks σ (A.gal L c.n σ)

def Splits (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w w' : World B c J) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : L.Split p c.n) (σ : GK K),
    MoveBridge w w' (s.tau.comp (σ : GQ).toRingEquiv.toRingHom) s.tau
      (fun v => if v then 1 else A.gl 1 (-s.ell))
      (A.gl 1 s.shift * A.gal L c.n σ)

def HasWorlds (A : AffRep I B) (L : LogData K I) (c : Config) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J),
    (Fintype.card J : ℝ) ≤ Real.exp c.ℓ ∧
    ∃ w w' : World B c J,
      Ready A L w ∧ Ready A (LogData.zero K I) w' ∧ Splits A L w w'

def Spec : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (I B : Type) [Fintype I] [Fintype B] [DecidableEq B]
    (A : AffRep I B) (L : LogData K I),
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k n : ℕ,
    Real.log n ≤ Real.exp s → Real.log k ≤ Real.exp s →
    ∀ᶠ ℓ : ℝ in atTop,
      let c : Config := {s, k, n, ℓ}
      c.Valid B → HasWorlds A L c

end OAI.NumberTheory.ZetaValues.PadicLogarithms.Torus
