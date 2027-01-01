/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Compiler/Thin.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Compiler.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.all false -- as in the upstream build

/-!
# Thin sample sets

An interface on point samples packaging coverage by affine subspaces. The
power saving signals that the *total* cost of degree-k interpolation on all
the planes will be much smaller than ambient interpolation cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Compiler.Samples

variable {T S I : Type} [Fintype T]

def Thin (a : ℝ) (k : ℕ) (W : S → T → ℂ) : Prop :=
  ∃ d ≤ Fintype.card T, Covered d ((k : ℝ) ^ ((Fintype.card T : ℝ) - d - a⁻¹)) W

variable {a b : ℝ} {k : ℕ} {W : S → T → ℂ}

lemma Thin.mono (h : Thin a k W) (hk : 1 ≤ k) (ha : 0 < a) (hab : a ≤ b) : Thin b k W := by
  obtain ⟨d, hd, G, f, hG, hw⟩ := h
  exact ⟨d, hd, G, f, hG.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (sub_le_sub_left ((inv_le_inv₀ (ha.trans_le hab) ha).mpr hab) _)), hw⟩

lemma Thin.comp (h : Thin a k W) (j : I → S) : Thin a k (W ∘ j) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  exact ⟨d, hd, G, f, hG, M, c, fun i => hw (j i)⟩

lemma Thin.reindex (h : Thin a k W) {T' : Type} [Fintype T'] (e : T ≃ T') :
    Thin a k (fun i => W i ∘ e.symm) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  rw [Thin, ← Fintype.card_congr e]
  refine ⟨d, hd, G, f, hG, fun g => (M g).submatrix e.symm id,
    fun g => c g ∘ e.symm, fun i => ?_⟩
  obtain ⟨g, z, eq⟩ := hw i
  exact ⟨g, z, congrArg (fun f : T → ℂ => f ∘ e.symm) eq⟩

end OAI.NumberTheory.ZetaValues.Compiler.Samples
