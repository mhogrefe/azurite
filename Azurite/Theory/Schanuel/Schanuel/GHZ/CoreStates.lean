/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/CoreStates.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.ActionLaws
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Stable
public import Azurite.Theory.Schanuel.Schanuel.GHZ.System
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGenerator
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Perturbation
public import Azurite.Theory.Schanuel.Schanuel.Disk.System
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Particle
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Stabilization

set_option linter.all false -- as in the upstream build

/-!
# Realizing the thermal engine

Starting with a GHZ template system (`System`) on thermal cells,
we form the `ThermalSystem`: it has GHZ via embedding, and also is
saturated, centered and has disk interpolation by construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.System

open Circuit Presentation

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction]
  (T : System W) {X Y : ThermalReg W.thermalScale}

theorem play_wire (hX : X.Warm) (a : ℝ) :
    (T.ghz X a a).Play (fun i => .pulse (.atom (a * W.eps i) (X i))) := by
  simp only [← Gen.wire_pulse]
  exact ⟨(Rep.wire W X _ (mildPos W a)).rad, (T.val_wire hX a).symm⟩

variable [Stabilize.{1,1}]

/-- The stabilized GHZ, as a core state. -/
def coreGHZ (X : ThermalReg W.thermalScale) (b t : ℝ) :
    CoreState (Stable (Cell W)) X :=
  ⟨Stable.pure (T.ghz X b t), by
    rw [← Stable.pure_basePt, Stable.balanced_pure]
    exact T.balanced_ghz ..⟩

theorem val_coreGHZ (X : ThermalReg W.thermalScale) (b t : ℝ) :
    (T.coreGHZ X b t).val = Stable.pure (T.ghz X b t) := rfl

variable [Disk.HasSystem] [Disk.AtHeat W]

open CoreState

/-- The thermal engine based on a template system.
Its states are definitionally `CoreState (Stable (Cell W))`;
see also `System.embed` for their embedding. -/
def motor : ThermalSystem W.thermalScale where
  state := CoreState (Stable (Cell W))
  run_congr h x := val_injective (MatrixIso.run_congr _ _ h x.val)
  perm_small e h x := val_injective (MatrixIso.perm_small e h x.val)
  ghz := T.coreGHZ
  cold := origin _
  pack_cold X Y := (origin_pair X Y).symm
  run_cold e := val_injective (MatrixIso.run_perm_base (Stable (Cell W)) e)
  ghz_zero X := by
    apply CoreState.ext
    rw [val_coreGHZ, T.ghz_zero, val_origin, ← Stable.pure_basePt]
    rfl
  pack_ghz hX hY _ _ h := by
    apply CoreState.ext
    simp only [val_pack, val_coreGHZ, ← Stable.pure_pack, T.pack_ghz hX hY h]
  dist_ghz_sq hX _ _ _ _ h h' := by
    rw [← dist_val, val_coreGHZ, val_coreGHZ, Stable.dist_pure, T.dist_ghz_sq hX h h']
  run_ghz e hX _ _ h := by
    apply CoreState.ext
    rw [val_run, val_coreGHZ, val_coreGHZ, ← Stable.pure_run, T.run_ghz e hX h]
  ghz_ctrl e he hX hY _ _ _ _ ha hb hc := by
    apply CoreState.ext
    simp only [val_run, val_pack, val_coreGHZ, ← Stable.pure_pack,
      ← Stable.pure_run, T.ghz_ctrl e he hX hY ha hb hc]
  ghz_unitary g he hX b := by
    apply CoreState.ext
    rw [val_run, val_coreGHZ, ← Stable.pure_run, T.ghz_unitary g he hX b]

/-- The natural map to stabilized cells. -/
def embed : T.motor X → Stable (Cell W) X :=
  CoreState.val

theorem isometry_embed : Isometry (T.embed (X := X)) :=
  CoreState.isometry_val

theorem injective_embed : Function.Injective (T.embed (X := X)) :=
  T.isometry_embed.injective

@[simp] theorem dist_embed (x y : T.motor X) :
    dist (T.embed x) (T.embed y) = dist x y := rfl

theorem wMap_embed : CAT.WMap (T.embed (X := X)) :=
  CoreState.wMap_val

theorem embed_chord (x y : T.motor X) (t) :
    T.embed (CAT.chord x y t) = CAT.chord (T.embed x) (T.embed y) t :=
  T.isometry_embed.map_chord ..

theorem embed_pack (x : T.motor X) (y : T.motor Y) :
    T.embed (x ⊠ y) = T.embed x ⊠ T.embed y := rfl

theorem embed_run (d : X ⇝ Y) (x : T.motor X) :
    T.embed (run d x) = run d (T.embed x) := rfl

theorem embed_cold (X : ThermalReg W.thermalScale) :
    T.embed (T.motor.cold X) = basePt X := rfl

theorem embed_ghz (X : ThermalReg W.thermalScale) (b t : ℝ) :
    T.embed (T.motor.ghz X b t) = Stable.pure (T.ghz X b t) := rfl

theorem motor_unitCtrl : T.motor.UnitCtrl := by
  intro X Y hX hY a b c ha hb g hu hz
  apply T.injective_embed
  simp only [embed_run, embed_pack, embed_ghz, ← Stable.pure_pack, ← Stable.pure_run,
    T.unit_ctrl hX hY ha hb g hu hz]

theorem motor_dialLaw : MatrixIso.DiagonalLaw T.motor :=
  MatrixIso.dialLaw_core (Stable (Cell W))

theorem motor_gauge : Disk.Gauge T.motor :=
  inferInstanceAs (Disk.Gauge (CoreState (Stable (Cell W))))

theorem rigidity (d : X ⇝ Y) (h : MatrixIso.Tight W.thermalScale.U W.thermalScale.temp d.mat) :
    run d (T.motor.cold X) = T.motor.cold Y :=
  T.injective_embed (MatrixIso.run_base_of_tight (Stable (Cell W)) d h)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
