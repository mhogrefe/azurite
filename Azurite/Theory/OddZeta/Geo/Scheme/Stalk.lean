/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Scheme/Stalk.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Azurite.Theory.Schanuel.Geo.Scheme.Stalk

set_option linter.all false -- as in the upstream build

/-!
# Pointwise regular functions on a scheme

We use Mathlib's scheme and structure sheaf unchanged. For faster elaboration,
`X.Os x` is a short synonym for the stalk of the structure sheaf at `x`.
We also work pointwise: a raw function (`X.Raw`) assigns each point an arbitrary
element of its stalk. There is a local predicate `X.RegAt` of regularity at a point.
-/

@[expose] public section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology

variable (X : Scheme.{u})

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

namespace Hom

instance (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)

lemma mapOs'_rfl (x : X) : f.mapOs' x _ rfl = f.mapOs x := rfl

lemma mapOs_germOs_zv (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s

lemma mapOs'_germOs (U : Y.Opens) (x : X) (y : Y) (h : f x = y) (hy : y ∈ U) (s : Γ(Y, U)) :
    f.mapOs' x y h (Y.germOs U y hy s) =
      X.germOs (f ⁻¹ᵁ U) x (show f x ∈ U by exact h.symm ▸ hy) (f.app U s) := by
  subst y; exact f.mapOs_germOs_zv U x hy s

lemma rawMap_apply' (s : Y.Raw) (x : X) (y : Y) (h : f x = y) :
    f.rawMap s x = f.mapOs' x y h (s y) := by
  subst y; rfl

lemma id_mapOs' (x : X) : (𝟙 X : X ⟶ X).mapOs' x x rfl = RingHom.id (X.Os x) :=
  id_mapOs x

end Hom

variable (X)

variable {X} {x : X} {s t : X.Raw}

variable {U : Set X}

lemma RegOn.neg (hs : X.RegOn U s) : X.RegOn U (-s) := fun y hy ↦ (hs y hy).neg

lemma RegAt.sub (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s - t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a - b, fun y hy ↦ by rw [Pi.sub_apply, ha y hy, hb y hy, map_sub]⟩

lemma RegOn.sub (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s - t) :=
  fun y hy ↦ (hs y hy).sub (ht y hy)

variable (X)

@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y

@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y

def regOnSubring (U : Set X) : Subring X.Raw where
  carrier := {s | X.RegOn U s}
  zero_mem' := X.regOn_zero U
  one_mem' := X.regOn_one U
  add_mem' := RegOn.add
  mul_mem' := RegOn.mul
  neg_mem' := RegOn.neg

variable {X}

lemma mem_regAtSubring : s ∈ X.regAtSubring x ↔ X.RegAt x s := .rfl
lemma mem_regOnSubring : s ∈ X.regOnSubring U ↔ X.RegOn U s := .rfl

lemma RegAt.of_mul (h : X.RegAt x (s * t)) (hs : X.RegAt x s) (u : IsUnit (s x)) :
    X.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv u
  refine (ha.mul h).congr (e.mono fun y hy ↦ ?_)
  change a y * (s y * t y) = _
  rw [← mul_assoc, mul_comm _ (s y), hy, one_mul]

lemma RegAt.units_inv {s : X.Rawˣ} (h : X.RegAt x ↑s) : X.RegAt x ↑(s⁻¹) :=
  RegAt.of_mul (by rw [Units.mul_inv]; apply regAt_one) h
    (s.isUnit.map (Pi.evalRingHom X.Os x))

lemma RegOn.units_inv {s : X.Rawˣ} (h : X.RegOn U ↑s) : X.RegOn U ↑(s⁻¹) :=
  fun y hy ↦ (h y hy).units_inv

end AlgebraicGeometry.Scheme
