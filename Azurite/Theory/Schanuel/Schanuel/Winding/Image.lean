/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Winding/Image.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Winding.Parameters
public import Azurite.Theory.Schanuel.Schanuel.Presentation.PushPull
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellPush

set_option linter.all false -- as in the upstream build

/-!
# Using valid readings

The intended interpretation by pushes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Presentation Circuit Pairing Filter Matrix

variable {ι : Type} {W : Env ι} [Sound] {X Y : ThermalReg W.thermalScale} {r B : ℝ}

lemma pushes_takeImage {M : Mats Y.toFrame X}
    (h : BoundedSurj W.thermalScale X Y M B) (x : Cell W X) :
    Pushes x (takeImage Y x M) M :=
  Classical.epsilon_spec (h.exists_push x)

variable {g : ∀ i, PolyGate (X i)}

lemma Valid.pushes_turn (h : Valid W.thermalScale X r g B)
    (θ : ι → Circle) (x : Cell W X) :
    Pushes x (Winding.turn r θ g x) (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) :=
  pushes_takeImage (h.turn θ) x

variable [HasCellAction]

lemma Valid.turn_eq_run (h : Valid W.thermalScale X r g B)
    (θ : ι → Circle) (x : Cell W X) (d : X ⇝ X)
    (e : ∀ᶠ i in W.U, d.mat i = (Pairing.eval (r * (θ i : ℂ)) (g i)).val) :
    Winding.turn r θ g x = run d x :=
  (h.pushes_turn θ x).unique ((Cell.pushes_run d x).congr' (h.pushes_turn θ x).surj e)

lemma Valid.pushes_wound (h : Valid W.thermalScale X r g B)
    (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Cell W X) :
    Pushes (motif n x) (wound r n g x) (fun i => wind r (n i) (g i).val) :=
  pushes_takeImage (h.boundedSurj_wind n) _

lemma Valid.pushes_orbit (h : Valid W.thermalScale X r g B)
    (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Cell W X) :
    Pushes (motif n x) (orbit r n g x) (fun i => loop r (n i) (g i).val) :=
  pushes_takeImage (h.boundedSurj_loop n) _

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

/-! ## Square pushes preserve calls and distances -/

omit [HasCellAction]

open ShiftedLattice

variable {x x' y y' : Cell W X} {M : Mats X.toFrame X}

lemma call_square (h : Pushes x y M) (k : Pushes x' y' M) :
    call y y' = call x x' := by
  choose N hn using (fun i => (h.surj i).right)
  have e i : N i * M i = 1 := mul_eq_one_comm.mp (hn i)
  funext s
  exact le_antisymm (by simpa using h.call_le k s)
    (by simpa using (h.inverse e).call_le (k.inverse e) s)

lemma dist_square (h : Pushes x y M) (k : Pushes x' y' M) :
    dist y y' = dist x x' := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq,
    call_square h k, call_square k h]

lemma displacement (h : Pushes x y M) (f : BoundedSurj W.thermalScale X X M B) :
    dist x y ≤ 2 * dist x (cellO W X) + B := by
  have t := dist_square h (f.pushes (cellO W X))
  linear_combination dist_triangle x (cellO W X) y +
    dist_triangle (cellO W X) (f.push (cellO W X)) y +
    f.strip_origin.symm.dist_le +
    dist_comm (f.push (cellO W X)) y + t

lemma intertwines {A J : ThermalReg W.thermalScale} {u : Cell W X} {v : Cell W Y}
    {u' : Cell W A} {v' : Cell W J}
    {F : Mats Y.toFrame X} {N : Mats J.toFrame A}
    {i : Mats A.toFrame X} {o : Mats J.toFrame Y}
    (h : Pushes u v F) (k : Pushes u' v' N)
    (e : ∀ j, N j * i j = o j * F j)
    (s : Sends u u' i) : Sends v v' o :=
  h.out ((s.trans k.sends).congr e)

/-- Send the whole term by the same matrix. -/
lemma sends_read {α : Type*} (T : Term α) {u : α → Cell W X} {v : α → Cell W Y}
    {F : Mats Y.toFrame X} (s : ∀ i ∈ T.support, Sends (u i) (v i) F) :
    Sends (T.read u) (T.read v) F := by
  induction T with
  | leaf a t => exact (s a (by simp)).shift t
  | sup _ _ l r =>
    exact (l fun _ i => s _ (by simp [i])).sup (r fun _ i => s _ (by simp [i]))
  | inf _ _ l r =>
    exact (l fun _ i => s _ (by simp [i])).inf (r fun _ i => s _ (by simp [i]))

end OAI.NumberTheory.Transcendence.Schanuel.Winding
