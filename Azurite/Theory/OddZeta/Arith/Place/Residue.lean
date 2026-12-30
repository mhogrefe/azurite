/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Arith/Place/Residue.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Arith.Place.Approx
public import Azurite.Theory.OddZeta.Arith.Local.Basic

set_option linter.all false -- as in the upstream build

/-! # Residue field of a completion -/

@[expose] public section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.ZetaValues.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

/-- Map on integers. -/
def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))

@[simp] lemma coe_intHom (x : 𝓞 K) :
    (v.intHom x : v.place.Completion) = algebraMap K _ (x:K) := rfl

lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x

lemma denseRange_intHom : DenseRange v.intHom :=
  fun y => Metric.mem_closure_iff.mpr fun _ h => by
    obtain ⟨x,hx⟩ := v.approx_integer y y.prop h
    exact ⟨_, ⟨x,rfl⟩, by rw [dist_comm, dist_eq_norm_sub]; exact hx⟩

/-- Reduction to the residue field. -/
def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom

lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩

@[simp] lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]

lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..

def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)

@[simp] lemma residueEquiv_mk (x : 𝓞 K) :
    v.residueEquiv (Ideal.Quotient.mk _ x) = v.red x := by
  rw [residueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  (Nat.card_congr v.residueEquiv.toEquiv.symm).trans (by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply])

end FinPlace

lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res

end OAI.NumberTheory.ZetaValues.Arith
