/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Arith/Gauge/AbsoluteLaws.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Arith.Gauge.Absolute
public import Azurite.Theory.OddZeta.Arith.AlgHeight.Basic

set_option linter.all false -- as in the upstream build

/-!
# Gauge system laws and heights over algebraic extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct


variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}

instance : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..

lemma log_sup_emb (v : Emb K) (x : ι → K) : log (sup v x) = v.logs x := rfl

lemma height_sup_emb {x : ι → K} (hx : (Set.range x).Finite) :
    height (sup (P := Emb K)) x = projectiveHeight x :=
  Emb.mean_logs hx

lemma height_sup_emb_finite [Finite ι] (x : ι → K) :
    height (sup (P := Emb K)) x = projectiveHeight x :=
  height_sup_emb (Set.finite_range _)

lemma height_test_emb [Finite ι] {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] (ι → K)) (x : V) :
    height (fun v : Emb K => test v f) x = projectiveHeight (f x) :=
  height_sup_emb_finite _

lemma height_affine_emb {x : ι → K} (hx : (Set.range x).Finite) :
    height (sup (P := Emb K)) (fun o => Option.elim o 1 x) = affineHeight x :=
  Emb.mean_logsAff hx

end OAI.NumberTheory.ZetaValues.Arith.Gauge
