/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Displacement/CharacterInputs.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.Displacement.Character
import Azurite.Theory.GammaValues.Groups.Group.Equations
import Azurite.Theory.GammaValues.Groups.Motion.Power
import Azurite.Theory.GammaValues.Groups.Group.Descent
import Azurite.Theory.GammaValues.Groups.Affine.Descent
import Azurite.Theory.GammaValues.Groups.Group.Image
import Azurite.Theory.GammaValues.Arith.Scale.Light

set_option linter.all false -- as in the upstream build

/-! Algebraic groups and scale facts used for the character reduction. -/

namespace OAI.NumberTheory.ZetaValues.Exponential.Displacement

open Groups

private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := by fun_prop
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩

public theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable

end OAI.NumberTheory.ZetaValues.Exponential.Displacement
