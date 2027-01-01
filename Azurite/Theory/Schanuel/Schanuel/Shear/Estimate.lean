/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Shear/Estimate.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GHZ.CoreStates
public import Azurite.Theory.Schanuel.Schanuel.ThermalSystem.TemperaturePair
public import Azurite.Theory.Schanuel.Schanuel.Shear.Maximum
import Azurite.Theory.Schanuel.Schanuel.Shear.Gram
import Azurite.Theory.Schanuel.Schanuel.Shear.Sample
import Azurite.Theory.Schanuel.Schanuel.Presentation.GramBound
import Azurite.Theory.Schanuel.Schanuel.Presentation.Holomorphic

set_option linter.all false -- as in the upstream build

/-!
# Thermal estimate for a shear

A diagonal change of weights transfers the midpoint bound to sampled volumes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Presentation
open scoped Classical

namespace Shear

open Spectrum Real

private def dial (r : Tune) := keys (fun x => r.row x / r.t)

private lemma dial_surj (r : Tune) : Surj (dial r) :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, keys_mul_neg _⟩

private lemma dial_det (r : Tune) :
    r.t * log ‖(dial r).det‖ = ∑ x, r.row x := by
  rw [dial, det_keys, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, log_exp,
    ← Finset.sum_div, mul_div_cancel₀ _ r.good.t_pos.ne']

private lemma sampleBound (mp : ExteriorCost.MidpointBound) : SampleBound := by
  intro r v ht hc p c h
  obtain ⟨d,hd,rfl⟩ := r.half_coupling c h
  let c₀ := p.σ.symm d
  let z₀ := p.σ.symm ↑(exp r.decayExponent)
  let f := (r.shearPacket c₀ z₀).galois p.σ
  have mat : f.mat = (r.shearPacket d (exp r.decayExponent)).mat :=
    Matrix.ext fun x ⟨y,b⟩ => (r.map_shearPacket p.σ c₀ z₀ x y b).trans
      (by rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply])
  have push : r.shearPacket (r.echo * d) (exp (-r.s/r.t)) =
      (f.thaw r.t r.col).push (dial r) (dial_surj r) := by
    refine Gen.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq (Matrix.ext fun x ⟨y,b⟩ => ?_)⟩
    change (r.shearPacket (r.echo * d) (exp (-r.s/r.t))).mat x (y,b) = _
    rw [r.weightSum_shearPacket, Tune.weightSum, dial, keys, Matrix.diagonal_mul, Gen.thaw_mat,
      mat, add_div, exp_add, Complex.ofReal_mul]
    ring
  rw [push, Gen.vol_push, dial_det]
  linarith [(r.shearPacket c₀ z₀).sample_upper ht (r.col_score c₀ z₀) p r.side,
    r.switch_bound mp ht hc c₀ z₀, mat ▸ r.surcharge d hd]

end Shear

open Shear Circuit

public theorem GHZ.System.motor_flame {ι : Type} {W : Env ι}
    [Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem] [Disk.AtHeat W] [HasInterchange]
    (T : GHZ.System W) (mp : ExteriorCost.MidpointBound) :
    T.motor.TwoTempBound ThermalSystem.peak where
  one_le := ThermalSystem.one_le_peak
  bound := by
    intro te P u v hu hv a ha p q i j hp _ d h g x hg
    have e : T.embed x = Stable.pure (Lantern.beam P T u v) := by
      dsimp only [x, Pattern.ghz]
      rw [T.embed_pack, T.embed_ghz, T.embed_ghz, ← Stable.pure_pack]
      rfl
    rw [← T.dist_embed, T.embed_run, e, ← Stable.pure_run, Stable.dist_pure]
    exact Lantern.flame P T (sampleBound mp) te ⟨p,q,i,j,hp⟩ hu hv ha d
      (fun b => Matrix.ext fun r s => hg b r s)

end OAI.NumberTheory.Transcendence.Schanuel
