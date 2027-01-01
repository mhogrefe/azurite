/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Qual.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Drive.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

set_option linter.all false -- as in the upstream build

/-!
# Qualitative de Rham stability, drive version

This is the analogue of D needed for the second paper; also used for
qualitative results related to papers 3, 4. It holds for the drive comparison
matrix directly. This interface is deliberately independent of motives,
algebraic groups, Hodge theory and of specific constructions of drives.
-/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.LoopD

open Matrix MvPolynomial

/-- Right stability of algebraic relations of the comparison matrix.
No extension of the field is necessary; one can use *any* absolute Galois
element. (Allows any prime and any embedding of the p-adics.) -/
def DQual : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (V : Drive.Vertex K ι),
  V.Ready False → Continuous V.gal →
  ∀ f : MvPolynomial (ι × ι) K,
    aeval (fun i => V.P.val i.1 i.2) f = 0 →
  ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K),
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0

theorem DQual.rat (d : DQual) {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    [DecidableEq ι] [Fintype ι] (V : Drive.Vertex K ι)
    (h : V.Ready False) (hc : Continuous V.gal)
    (f : MvPolynomial (ι × ι) ℚ) (hf : aeval (fun i => V.P.val i.1 i.2) f = 0)
    (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    aeval (fun i =>
      (V.P * GeneralLinearGroup.map (e.comp (ZHat.proj p)) (V.gal σ)).val i.1 i.2) f = 0 := by
  rw [← aeval_map_algebraMap K] at hf ⊢
  exact d V h hc _ hf p e σ

end OAI.NumberTheory.ZetaValues.LoopD
