/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PeriodRelations/KugaSato/Siegel.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.MixedTate.Elliptic.Theta
public import Mathlib.Data.ZMod.Units

set_option linter.all false -- as in the upstream build


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel

open MixedTate.Elliptic UpperHalfPlane Filter Topology
open scoped Classical

open ModularGroup MatrixGroups
open Poch

/-- Jacobi inversion for theta normalized at zero. -/
theorem theta_S (τ : ℍ) (z : ℂ) :
    theta (ModularGroup.S • τ : ℍ) (z / τ) =
      ex (z ^ 2 / (2*τ)) * theta τ z / τ := by
  set σ := ModularGroup.S • τ
  have hσ : (σ:ℂ) = -(τ:ℂ)⁻¹ := by rw [show σ = ModularGroup.S • τ from rfl, modular_S_smul]; exact inv_neg
  let a (w : ℂ) := w ^ 2 / (2*τ)
  let H (w : ℂ) := ((τ:ℂ) * theta σ (w / τ)) / (ex (a w) * theta τ w)
  have ht := τ.ne_zero
  have p1 : Per H 1 := by
    rw [← neg_neg (1:ℂ)]
    apply Per.neg
    apply Per.of_periodic
    intro w
    have e : theta τ (w + -1) = -theta τ w := by
      rw [← neg_neg (theta τ (w + -1)), ← theta_one]
      simp
    dsimp [H]
    rw [show (w + -1)/τ = w/τ + σ by rw [hσ]; ring, theta_tau, e,
      show a (w + -1) = (-((σ:ℂ)/2) - w/τ) + a w by dsimp [a]; rw [hσ]; ring, ex_add]
    rw [← mul_assoc, mul_comm (τ:ℂ), mul_assoc, mul_neg, mul_assoc, ← neg_mul]
    exact mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _))

  have p2 : Per H τ := by
    apply Per.of_periodic
    intro w
    dsimp [H]
    rw [add_div, div_self ht, theta_one, theta_tau]
    have e : a (w + τ) + (-((τ:ℂ)/2)-w) = a w := by
      dsimp [a]; field_simp; ring
    rw [← mul_assoc, mul_neg (ex _), ← ex_add, e]
    simp
  have aa (w) : AnalyticAt ℂ (fun v => ex (a v)) w :=
    (ex_ana _).comp (by dsimp [a]; fun_prop)
  let H0 (w : ℂ) := thetaUnit σ (w/τ) / (ex (a w) * thetaUnit τ w)
  have H0a : AnalyticAt ℂ H0 0 := by
    have : AnalyticAt ℂ (thetaUnit σ) ((0:ℂ)/τ) := by
      rw [zero_div]; exact (joint_thetaUnit σ).slice
    exact (this.comp (f := fun w : ℂ => w/τ) (by fun_prop)).div ((aa _).mul (joint_thetaUnit τ).slice)
      (by simp [thetaUnit_zero])
  have H0eq : H =ᶠ[𝓝[≠] 0] H0 := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    dsimp [H, H0]
    rw [theta_factor, theta_factor, ← mul_assoc, mul_div_cancel₀ _ ht,
      mul_left_comm (ex _), mul_div_mul_left _ _ hw]
  have Ha (w) (hw : w ∉ lat τ) : AnalyticAt ℂ H w :=
    (analyticAt_const.mul ((joint_theta _ _).slice.comp (by fun_prop))).div
      ((aa _).mul (joint_theta _ _).slice) (mul_ne_zero (ex_ne _) (theta_ne hw))
  have Hex := ext_lattice (L := stdPair τ) p2 p1 ⟨_, H0a, H0eq⟩
    (fun w hw => ExtHol.analytic (Ha w hw))
  by_cases hz : z ∈ lat τ
  · have e : z/τ ∈ lat σ := by
      have := std_scale ModularGroup.S τ
      rw [denom_S] at this
      exact (this.mem _).mp (by rwa [mul_div_cancel₀ _ ht])
    rw [(theta_zero_iff _ _).mpr hz, (theta_zero_iff _ _).mpr e]
    simp
  · have E : H z = 1 := by
      rw [← fill_apply (Ha z hz).continuousAt, elliptic_const (stdPair τ) p2 p1 Hex z 0,
        fill_of_eq H0a.continuousAt H0eq]
      simp [H0, thetaUnit_zero, a]
    rw [eq_div_iff ht, mul_comm]
    exact (div_eq_one_iff_eq (mul_ne_zero (ex_ne _) (theta_ne hz))).mp E
