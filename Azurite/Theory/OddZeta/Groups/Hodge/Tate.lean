/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Tate.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Groups.RSys.WeightDefs
public import Azurite.Theory.OddZeta.Shared.TatePeriod

set_option linter.all false -- as in the upstream build

/-! The Tate line in Hodge comparison systems. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Groups

open Matrix

/-- Tate system ℚ(1). -/
def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹

@[simp]
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _

lemma hTate_P_apply : hTate.P () () = tatePeriod := rfl

@[simp]
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _

lemma hTate_tateAction : hTate.TateAction id := gl1_hTate_T

end OAI.NumberTheory.ZetaValues.Groups
