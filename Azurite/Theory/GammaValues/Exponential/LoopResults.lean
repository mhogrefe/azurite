/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/LoopResults.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.Loop
public import Azurite.Theory.GammaValues.Exponential.PathCharacterObstruction
public import Azurite.Theory.OddZeta.MixedTate.CurveType
public import Azurite.Theory.OddZeta.Arith.Diophantine.Transfer

import Azurite.Theory.OddZeta.Curves.Integrals.Systems
import Azurite.Theory.GammaValues.Groups.MatrixFieldMore
import Azurite.Theory.GammaValues.Groups.Motion.Power

set_option linter.all false -- as in the upstream build

/-! Loop system results and extensions. -/

public noncomputable section

namespace OAI.NumberTheory.ZetaValues.Exponential

open Matrix Curves Groups Arith

theorem LoopTheorem.assemblyStep (h : PathCharacterObstruction) : LoopTheorem :=
  fun K _ S hS _ _ _ X hX G hc hz hd hi =>
    h K S X hX hS G (hi.motion hz) hc hz (hd.mono qbar)

theorem LoopGrowing.assemblyStep [CurveTopo] [Perfect] [IteratedComparison]
    [HybridTransfer] (b : GrowingTransfer) (h : MixedTate.CurveType) : LoopGrowing := by
  intro K _ S n _ _ X hX p hp ι _ x hx
  have hf : LinearHybridDiophantineType (matrixField qbar p : Set ℂ) :=
    LinearHybridDiophantineType.mono h (by
      rw [← hp.matrixField_eq]
      exact hX.matrixField_le)
  have grow := hf.algebraicClosure.growing ι x (fun i => (hx i).isIntegral)
  exact ⟨grow, b grow⟩

variable {K L : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
    {n : Type} [Fintype n] [DecidableEq n]
    {X : RSys qbar (↥S × ↥(GK K)) n} {G : Subgroup (GL n ℂ)}

theorem _root_.OAI.NumberTheory.ZetaValues.Groups.Motion.sysBase [NumberField L] (h : Motion G S X.T)
    (hc : ZConnected (G : Set (GL n ℂ)))
    (hm : ∀ p a b, X.T (p, a * b) = X.T (p, a) * X.T (p, b))
    (e : K ≤ L) :
    Motion G S (sysBase e X).T := by
  have : (Subgroup.inclusion (GK_antitone e)).range.FiniteIndex := by
    rw [Subgroup.inclusion_range]
    infer_instance
  exact h.restrict_finiteIndex hc hm (Subgroup.inclusion (GK_antitone e))

theorem PathCharacterObstruction.potential (h : PathCharacterObstruction)
    (hS : Sᶜ.Finite) (hX : PotentialPathGenerated X)
    (hm : ∀ p a b, X.T (p, a * b) = X.T (p, a) * X.T (p, b))
    (motion : Motion G S X.T)
    (hz : ZClosed (G : Set (GL n ℂ))) (hc : ZConnected (G : Set (GL n ℂ)))
    (hd : DefinedOver qbar (G : Set (GL n ℂ))) :
    TorsorCharObstruction G X.P := by
  obtain ⟨L, _, e, hL⟩ := hX
  exact h L S (sysBase e X) hL hS G (motion.sysBase hc hm e) hz hc hd

end OAI.NumberTheory.ZetaValues.Exponential
