/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Arith/Gauge/Absolute.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Arith.Adelic.Defs
public import Azurite.Theory.OddZeta.Arith.Gauge.Defs

set_option linter.all false -- as in the upstream build

/-!
# Gauges over algebraic extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Arith.Gauge

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

instance : System (Emb K) K where
  abv := Emb.abv
  IsArch v := v.base = none
  nonarch := Emb.isNonarchimedean
  mean := Emb.mean K
  light := Emb.light

@[simp] theorem abv_emb (v : Emb K) : abv v = v.abv := rfl

@[simp] theorem isArch_emb (v : Emb K) : IsArch v ↔ v.base = none := Iff.rfl

@[simp] theorem arch_emb (v : Emb K) (c : ℝ) : arch v c = v.arch c := by
  simp [arch, Emb.arch]

theorem mean_emb (f : Emb K → ℝ) : mean f = Emb.mean K f := rfl

theorem light_emb (f : Emb K → ℝ) : Light f ↔ Emb.light f := Iff.rfl

end OAI.NumberTheory.ZetaValues.Arith.Gauge
