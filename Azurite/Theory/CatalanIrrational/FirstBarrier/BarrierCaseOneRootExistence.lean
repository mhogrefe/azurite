/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 4eaee87,
`lean/OAI/NumberTheory/Catalan/FirstBarrier/BarrierCaseOneRootExistence.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace OAI

noncomputable section

namespace InternalCatalan

open Polynomial

theorem rationalPolynomial_root_mem_Ioo_of_eval_mul_neg (p : ℚ[X])
    {a b : ℚ} (hab : a < b) (hs : p.eval a * p.eval b < 0) :
    ∃ x : ℝ, x ∈ Set.Ioo (a : ℝ) (b : ℝ) ∧
      (p.map (Rat.castHom ℝ)).eval x = 0 := by
  have heval (q : ℚ) :
      (p.map (Rat.castHom ℝ)).eval (q : ℝ) = ((p.eval q : ℚ) : ℝ) := by
    change (p.map (Rat.castHom ℝ)).eval ((Rat.castHom ℝ) q) =
      (Rat.castHom ℝ) (p.eval q)
    exact Polynomial.eval_map_apply (Rat.castHom ℝ) q
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hs' : (p.map (Rat.castHom ℝ)).eval (a : ℝ) *
      (p.map (Rat.castHom ℝ)).eval (b : ℝ) < 0 := by
    simp only [heval]
    exact_mod_cast hs
  have hc : ContinuousOn (fun x : ℝ => (p.map (Rat.castHom ℝ)).eval x)
      (Set.Icc (a : ℝ) (b : ℝ)) := (p.map (Rat.castHom ℝ)).continuousOn
  rcases mul_neg_iff.mp hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hz : (0 : ℝ) ∈ Set.Ioo
        ((p.map (Rat.castHom ℝ)).eval (b : ℝ))
        ((p.map (Rat.castHom ℝ)).eval (a : ℝ)) := ⟨hb, ha⟩
    rcases (intermediate_value_Ioo' hab'.le hc) hz with ⟨x, hx, hroot⟩
    exact ⟨x, hx, hroot⟩
  · have hz : (0 : ℝ) ∈ Set.Ioo
        ((p.map (Rat.castHom ℝ)).eval (a : ℝ))
        ((p.map (Rat.castHom ℝ)).eval (b : ℝ)) := ⟨ha, hb⟩
    rcases (intermediate_value_Ioo hab'.le hc) hz with ⟨x, hx, hroot⟩
    exact ⟨x, hx, hroot⟩

end InternalCatalan

end

end OAI
