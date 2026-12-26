/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Motion.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Pi

set_option linter.all false -- as in the upstream build

/-! Movement of sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

variable {S X Y : Type} [Finite X] [Nonempty X]

/-- Pay for moving sites. -/
lemma tp_motion [DecidableEq X] (L : Layout S X) (f g : S → Plane) :
    TP ((L.map f).prod (L.map g)) (vec (1 : Matrix X X ℂ))
      (∑ s ∈ L.finite_supp.toFinset, dist (f s) (g s) * bits (L.Leg s)) := by
  have h (s : S) : TP ((L.map f).prod (L.map g))
      (fun p => wire _ ℂ (L.coord s p.1, L.coord s p.2)) (dist (f s) (g s) * bits (L.Leg s)) := by
    apply (tp_wire (f s) (g s) (L.Leg s)).pull
    exact (((L.at_coord s).map f).local_atom.comp (Layout.local_fst _ _)).prod
      (((L.at_coord s).map g).local_atom.comp (Layout.local_snd _ _))
  apply (TP.prod (fun s _ => h s)).congr
  rintro ⟨i,j⟩
  by_cases hij : i = j
  · subst j; simp [wire, vec]
  simp only [vec, Matrix.one_apply, ite_eq_right hij]
  obtain ⟨s,hne⟩ := Function.ne_iff.mp
    ((L.legEquivOn _ Set.Subset.rfl).injective.ne hij)
  exact Finset.prod_eq_zero (L.finite_supp.mem_toFinset.mpr s.2) (ite_eq_right hne)

lemma leg_bits (L : Layout S X) :
    ∑ s ∈ L.finite_supp.toFinset, bits (L.Leg s) = bits X := by
  rw [← Finset.sum_attach]
  let e := L.legEquivOn L.finite_supp.toFinset (by simp)
  rw [Finset.attach_eq_univ, ← bits_pi]
  exact (congrArg (fun n : ℕ => Real.logb 2 n) (Nat.card_congr e.symm))

lemma tp_motion_le [DecidableEq X] (L : Layout S X) (f g : S → Plane)
    {d} (hd : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d) :
    TP ((L.map f).prod (L.map g)) (vec (1 : Matrix X X ℂ)) (d * bits X) := by
  apply (tp_motion L f g).mono
  rw [← leg_bits L, Finset.mul_sum]
  exact Finset.sum_le_sum (fun s hs =>
    mul_le_mul_of_nonneg_right (hd s (by simpa using hs)) (bits_nonneg _))

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
