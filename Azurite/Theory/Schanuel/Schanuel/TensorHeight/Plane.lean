/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Plane.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.TensorHeight.Defect
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Height
import Azurite.Theory.Schanuel.Tensor.Tropical.Laws
import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Operator

set_option linter.all false -- as in the upstream build

/-!
# From obstructions on finite sets of sites to the planar height bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open Filter

theorem fence_plane {K} [Field K] [NumberField K] (H : Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → Plane), FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨S, _, _, f, g, _, eg⟩ := Tropical.finite_sites _ L.finite_supp
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  filter_upwards [fail] with n h
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := h t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz

theorem height_of_fence (K : Subfield ℂ) [NumberField K]
    (H : Price K Plane) (p : Flat.Profile)
    (match_price : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (v : X → K),
      p.ρ L (K.subtype ∘ v) = H.ρ (Raw.of L v).obj)
    (fence : FiniteObstruction K Plane H) : ThermalPrice.Height K p := by
  intro X tX ne L v hn hv a b δ hd ha fail

  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (t : LocalIndex K) : ℝ := t.elim b a / Real.log 2
  have hu : tax u < 0 := (tax_neg_iff _).mpr (by
    simpa only [u, Option.elim, ← add_div, ← Finset.sum_div] using div_neg_of_neg_of_pos ha hp)
  refine fence L v hn hv u hu (δ / Real.log 2) (div_pos hd hp) (fail.mono fun n h => ?_)
  have cheap (e : (Fin n → X) → K) (he : p.ρ (L.pow n) (K.subtype ∘ (tpow v n - e)) ≤
      Real.exp (n * (ThermalPrice.ice p L (K.subtype ∘ v) - δ))) : AtMost H (Raw.of (L.pow n)
      (tpow v n - e)).obj (n * (H (Raw.of L v).obj - δ / Real.log 2)) := fun nz => by
    rw [match_price, H.ρ_of nz, ThermalPrice.ice, match_price, H.ρ_of (mt Raw.obj_zero.mp hn),
      Real.log_rpow two_pos, Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2),
      Real.exp_le_exp] at he
    exact le_of_mul_le_mul_right (by rwa [mul_assoc (n:ℝ), sub_mul, div_mul_cancel₀ δ hp.ne']) hp
  have conv (t) : 2 ^ (n * u t) = Real.exp (n * t.elim b a) := by
    rw [Real.rpow_def_of_pos two_pos, mul_left_comm, mul_div_cancel₀ _ hp.ne']
  rintro (_ | σ)
  · obtain ⟨e, he, k, d, odd, sz, hi⟩ := h.2
    exact ⟨e, fun i => ⟨-k, (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
      (by rwa [conv, Real.rpow_intCast]), d, odd, hi i⟩, cheap e he⟩
  obtain ⟨e, he, sz⟩ := h.1 σ
  have sq := (ThermalPrice.eu_sq (σ ∘ e)).symm.trans_le
    (pow_le_pow_left₀ (ThermalPrice.eu_nonneg _) sz 2)
  exact ⟨e, (by simpa only [LocalBound, conv, Option.elim, Function.comp] using sq), cheap e he⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
