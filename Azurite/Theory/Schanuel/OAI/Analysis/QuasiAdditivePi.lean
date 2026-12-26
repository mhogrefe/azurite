/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Analysis/QuasiAdditivePi.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.OAI.Analysis.QuasiAdditive

set_option linter.all false -- as in the upstream build

/-!
# Finite products and sums of quasi-additive maps
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis

namespace Scale

variable {ι J : Type*} {s : Scale ι}
  {X : ι → Type*} {Y : J → ι → Type*} {Z : J → ι → Type*}

private theorem thin_pi [Finite J] {f : ∀ j i, X i → Y j i} (h : ∀ j, s.Thin (f j)) :
    s.Thin (fun i x j => f j i x) := by
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    let d (i) : (∀ j, Y (e j) i) ≃ (∀ j, Y j i) := Equiv.piCongrLeft (fun j => Y j i) e
    exact ((ih (Y := Y ∘ e) (f := fun j => f (e j)) fun j => h (e j)).comp_left
      (fun i => d i)).congr (fun i x => (d i).apply_symm_apply (fun j => f j i x))
  | h_empty =>
    exact (Thin.const (fun i j => j.elim : ∀ i j, Y j i)).congr
      fun _ _ => Subsingleton.elim _ _
  | @h_option α _ ih =>
    let d (i) : (∀ j, Y j i) ≃ _ := Equiv.piOptionEquivProd
    exact (((h none).pair (ih (Y := Y ∘ some) (f := fun j => f (some j))
      fun j => h (some j))).comp_left (fun i => (d i).symm)).congr
      fun i x => (d i).symm_apply_apply (fun j => f j i x)

theorem Thin.pi [Finite J] {f : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.Thin (fun i x => f i x j)) : s.Thin f :=
  thin_pi (f := fun j i x => f i x j) h

section

variable [∀ j i, AddCommGroup (Y j i)]

theorem Near.pi [Finite J] {f g : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.Near (fun i x => f i x j) (fun i x => g i x j)) : s.Near f g :=
  Thin.pi h

theorem QuasiAdditive.proj (j : J) : s.QuasiAdditive (fun i (y : ∀ j, Y j i) => y j) :=
  .of_additive fun _ _ _ => rfl

theorem QuasiAdditive.single [DecidableEq J] (j : J) :
    s.QuasiAdditive (fun i (x : Y j i) => (Pi.single j x : ∀ j, Y j i)) :=
  .of_additive fun i => Pi.single_add (f := fun j => Y j i) j

variable [∀ i, AddCommGroup (X i)]

theorem QuasiAdditive.pi [Finite J] {f : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.QuasiAdditive (fun i x => f i x j)) : s.QuasiAdditive f :=
  Near.pi h

theorem QuasiAdditive.piMap [Finite J] [∀ j i, AddCommGroup (Z j i)] {f : ∀ j i, Y j i → Z j i}
    (hf : ∀ j, s.QuasiAdditive (f j)) :
    s.QuasiAdditive (fun i (y : ∀ j, Y j i) j => f j i (y j)) :=
  .pi fun j => (hf j).comp (.proj (Y := Y) j)

end

variable {W : ι → Type*}

variable [∀ i, AddCommGroup (W i)]

variable [∀ i, AddCommGroup (X i)]

theorem QuasiAdditive.map_sum {f : ∀ i, X i → W i} (hf : s.QuasiAdditive f)
    {V : ι → Type*} (t : Finset J) (x : ∀ i, V i → J → X i) :
    s.Near (fun i v => f i (∑ j ∈ t, x i v j)) (fun i v => ∑ j ∈ t, f i (x i v j)) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Thin.const _).near Thin.zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf.map_add (fun i v => x i v a) (fun i v => ∑ j ∈ t, x i v j)).trans
      ((Near.refl _).add ih)

/-- A quasi-additive map on a product agrees with the sum of its columns,
modulo a map with thin range. -/
theorem QuasiAdditive.columns [Fintype J] [DecidableEq J] [∀ j i, AddCommGroup (Y j i)]
    {f : ∀ i, (∀ j, Y j i) → W i} (hf : s.QuasiAdditive f) :
    s.Near f (fun i y => ∑ j, f i (Pi.single j (y j))) := by
  simpa only [Finset.univ_sum_single] using
    hf.map_sum Finset.univ (fun i (y : ∀ j, Y j i) j => Pi.single j (y j))

end Scale
end OAI.Analysis
