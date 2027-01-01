/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/RCost/SplitMap.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.RCost.Split
public import Azurite.Theory.OddZeta.Curves.Cover.BaseChange

set_option linter.all false -- as in the upstream build

/-!
# Split covers and change of base
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ZetaValues.Curves
namespace Cover

open Function

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
variable {K : Type} [Field K] {M : Line K} {B S : Cover M}
variable {I : Type*} {f : I → A →ₐ[L.R] T} {σ : k →+* K}

theorem Splits.change (h : Splits f) (e : Change σ A B) (d : Change σ T S) :
    Splits (fun i => e.hom d (f i)) := by
  intro E _ _ ι x p
  apply (Bijective.of_comp_iff' (e.fiber ι x).bijective _).mp
  convert h (d.fiber ι x p) using 1
  funext i
  exact Subtype.ext (e.pt_pull d (f i) ι p.val)

theorem SplitBy.change (h : A.SplitBy T) (e : Change σ A B) (d : Change σ T S) :
    B.SplitBy S := by
  obtain ⟨_, hf⟩ := h
  exact Splits.splitBy (hf.change e d) (finCongr e.deg.symm)

theorem Regular.change (h : A.Regular) (e : Change σ A B) : B.Regular :=
  ⟨h.1.change e e, e.deg.trans_ne h.2⟩

theorem SplitBy.map (h : A.SplitBy T) (σ : k →+* K) :
    (A.map σ).SplitBy (T.map σ) := h.change (A.change σ) (T.change σ)

theorem Regular.map (h : A.Regular) (σ : k →+* K) :
    (A.map σ).Regular := h.change (A.change σ)

end Cover
end OAI.NumberTheory.ZetaValues.Curves
