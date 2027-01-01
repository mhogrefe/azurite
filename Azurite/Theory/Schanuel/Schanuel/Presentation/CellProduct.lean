/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/CellProduct.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorProduct

set_option linter.all false -- as in the upstream build

/-!
# Wiring and tensoring
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

open Circuit

variable {ι : Type} {W : Env ι} {A B : ThermalReg W.thermalScale} [Sound] [HasInterchange] [HasCellAction]

omit [HasCellAction] in
lemma tensor_val' (x : Cell W A) (y : Cell W B)
    {p : Rep W A.bulk A.toFrame} {q : Rep W B.bulk B.toFrame}
    (hp : p.Small) (hq : q.Small) (ex : x.val = p.lat) (ey : y.val = q.lat) :
    (x.tensor y).val = (p.prod q).lat.rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm) :=
  (tensor_val hp hq ex.symm ey.symm).trans (Rep.rescale_lat ..)

lemma pack_eq_tensor (x : Cell W A) (y : Cell W B) : x ⊠ y = x.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply Cell.ext
  rw [pack_val x y hp hq ex.symm ey.symm]
  exact (tensor_val' x y hp hq ex.symm ey.symm).symm
