/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/CellSum.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.PushPull

set_option linter.all false -- as in the upstream build

/-!
# Direct sum of cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Matrix

variable {ι : Type}

abbrev ThermalReg.combine {w : ThermalScale ι} (X Y : ThermalReg w) : ThermalReg w :=
  (X.toReg.sum Y).post w

variable [Sound] {W : Env ι} {X Y Z : ThermalReg W.thermalScale}
    {x x' : Cell W X} {y y' : Cell W Y} {z z' : Cell W Z}

lemma Sends.origin_zero (p : ComparableDims W.thermalScale X Y) {M : Mats Y.toFrame X} (h : Fare W M 0) :
    Sends (cellO W X) (cellO W Y) M := by simpa using origin p h

namespace Cell

private lemma origin_sum (p : ComparableDims W.thermalScale X Y) :
    ((cellO W X).plate p.left.fits).sum ((cellO W Y).plate p.right.fits) =
      (cellO W (X.combine Y)).val := by
  have l : ComparableDims W.thermalScale X (X.combine Y) := p.left
  have r : ComparableDims W.thermalScale Y (X.combine Y) := p.right
  apply le_antisymm
  · exact Lat.sum_le.mpr ⟨(Sends.origin_zero l (Fare.one.fromRows .zero)).arrow,
      (Sends.origin_zero r (Fare.zero.fromRows .one)).arrow⟩
  · exact Lat.le_sum.mpr ⟨(Sends.origin_zero l.symm (Fare.one.fromCols .zero)).arrow',
      (Sends.origin_zero r.symm (Fare.zero.fromCols .one)).arrow'⟩

def plus (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) : Cell W (X.combine Y) where
  point := {
    val := (x.plate p.left.fits).sum (y.plate p.right.fits)
    same := by
      rw [← val_cellO, ← origin_sum p]
      exact Lat.same_sum (Lat.same_rescale x.same _) (Lat.same_rescale y.same _) }
  small := (x.small_plate p.left.fits).sum (y.small_plate p.right.fits)

lemma plus_plate (x : Cell W X) (y : Cell W Y) (p : ComparableDims W.thermalScale X Y)
    {d} (s : W.Fits (X.combine Y).bulk d) :
    (x.plus y p).plate s =
      (x.plate (p.left.fits.trans s)).sum (y.plate (p.right.fits.trans s)) := by
  change ((x.plate _).sum (y.plate _)).rescale s = _
  rw [Lat.rescale_sum, rescale_plate, rescale_plate]

end Cell

variable {M : Mats Z.toFrame X} {N : Mats Z.toFrame Y}

lemma Pushes.cols (h : Pushes x z M) (k : Pushes y z' N) :
    Pushes (x.plus y (h.peer.trans k.peer.symm)) (z ⊔ z') (fun i => fromCols (M i) (N i)) := by
  have hs (i) : Surj (fromCols (M i) (N i)) := by
    obtain ⟨R,e⟩ := (h.surj i).right
    apply Surj.of_right (N := fromRows R 0)
    rw [fromCols_mul_fromRows, e, Matrix.mul_zero, add_zero]
  refine ⟨h.peer.sums k.peer, hs, ?_⟩
  change ((x.plus y _).plate _).push _ _ _ = _
  rw [Cell.plus_plate, Cell.val_sup, ← h.push, ← k.push]
  apply eq_of_forall_ge_iff
  intro l
  rw [Lat.push_le, Lat.arrow_cols, sup_le_iff, Lat.push_le, Lat.push_le]
  rfl
