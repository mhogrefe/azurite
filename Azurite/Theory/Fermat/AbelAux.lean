/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.GoodOpen
public import Azurite.Theory.Fermat.LdDeriv
public import Azurite.Theory.Fermat.RectParam

@[expose] public section

/-!
# Auxiliary lemmas for Abel's theorem on the Fermat curve

`docs/schneider_beta_plan.md`, plan Y′ (Y′2).

* `rectBoundary_congr`, `rectBoundary_sub`: the rectangle integral only depends on the values on
  the boundary and is additive on continuous functions.
* `continuousOn_ld`, `continuousOn_ldD`: continuity of the first and second logarithmic
  derivatives along continuous families.
* `ldD_neg_left`: `ldD z (−h) w = −ldD z h w`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology ContDiff

theorem rectBoundary_congr {f g : ℂ → ℂ} {p q : ℂ} (hx : p.re ≤ q.re) (hy : p.im ≤ q.im)
    (h : EqOn f g (bRect p q)) : rectBoundary f p q = rectBoundary g p q := by
  unfold rectBoundary
  have h1 : ∀ y : ℝ, (y = p.im ∨ y = q.im) → ∫ x : ℝ in p.re..q.re, f (x + y * I)
      = ∫ x : ℝ in p.re..q.re, g (x + y * I) := fun y hy' =>
    intervalIntegral.integral_congr fun x hx' => by
      rw [uIcc_of_le hx] at hx'
      exact h (hor_mem_bRect hy hy' hx')
  have h2 : ∀ x : ℝ, (x = p.re ∨ x = q.re) → ∫ y : ℝ in p.im..q.im, f (x + y * I)
      = ∫ y : ℝ in p.im..q.im, g (x + y * I) := fun x hx' =>
    intervalIntegral.integral_congr fun y hy' => by
      rw [uIcc_of_le hy] at hy'
      exact h (ver_mem_bRect hx hx' hy')
  rw [h1 p.im (Or.inl rfl), h1 q.im (Or.inr rfl), h2 q.re (Or.inr rfl), h2 p.re (Or.inl rfl)]

theorem rectBoundary_sub {f g : ℂ → ℂ} {p q : ℂ} (hx : p.re ≤ q.re) (hy : p.im ≤ q.im)
    (hf : ContinuousOn f (bRect p q)) (hg : ContinuousOn g (bRect p q)) :
    rectBoundary (fun z => f z - g z) p q = rectBoundary f p q - rectBoundary g p q := by
  unfold rectBoundary
  have hH : ∀ (k : ℂ → ℂ), ContinuousOn k (bRect p q) → ∀ y : ℝ, (y = p.im ∨ y = q.im) →
      IntervalIntegrable (fun x : ℝ => k (x + y * I)) volume p.re q.re := fun k hk y hy' =>
    (hk.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).continuousOn fun x hx' => by
      rw [uIcc_of_le hx] at hx'
      exact hor_mem_bRect hy hy' hx').intervalIntegrable
  have hVv : ∀ (k : ℂ → ℂ), ContinuousOn k (bRect p q) → ∀ x : ℝ, (x = p.re ∨ x = q.re) →
      IntervalIntegrable (fun y : ℝ => k (x + y * I)) volume p.im q.im := fun k hk x hx' =>
    (hk.comp (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + y * I).continuousOn fun y hy' => by
      rw [uIcc_of_le hy] at hy'
      exact ver_mem_bRect hx hx' hy').intervalIntegrable
  rw [intervalIntegral.integral_sub (hH f hf _ (Or.inl rfl)) (hH g hg _ (Or.inl rfl)),
    intervalIntegral.integral_sub (hH f hf _ (Or.inr rfl)) (hH g hg _ (Or.inr rfl)),
    intervalIntegral.integral_sub (hVv f hf _ (Or.inr rfl)) (hVv g hg _ (Or.inr rfl)),
    intervalIntegral.integral_sub (hVv f hf _ (Or.inl rfl)) (hVv g hg _ (Or.inl rfl))]
  simp only [smul_eq_mul]
  ring

variable {N : ℕ} [NeZero N]

namespace FermatTheta

variable (T : FermatTheta N)

theorem continuous_fderiv_fderiv : Continuous (fderiv ℂ (fderiv ℂ T.θ)) :=
  (T.contDiff.fderiv_right (m := ω) le_rfl).continuous_fderiv (by simp)

theorem ldD_neg_left (z h w : Idx N → ℂ) : T.ldD z (-h) w = -T.ldD z h w := by
  simp only [ldD, map_neg, neg_apply]
  ring

theorem continuousOn_ld {X : Type*} [TopologicalSpace X] {s : Set X} {Z W : X → Idx N → ℂ}
    (hZ : ContinuousOn Z s) (hW : ContinuousOn W s) (hne : ∀ x ∈ s, T.θ (Z x) ≠ 0) :
    ContinuousOn (fun x => T.ld (Z x) (W x)) s := by
  have h1 : ContinuousOn (fun x => (T.θ (Z x))⁻¹) s :=
    (T.continuous.comp_continuousOn hZ).inv₀ hne
  have h2 : ContinuousOn (fun x => fderiv ℂ T.θ (Z x) (W x)) s :=
    (T.continuous_fderiv.comp_continuousOn hZ).clm_apply hW
  have := h1.mul h2
  refine this.congr fun x _ => ?_
  simp [ld]

theorem continuousOn_ldD {X : Type*} [TopologicalSpace X] {s : Set X} {Z H W : X → Idx N → ℂ}
    (hZ : ContinuousOn Z s) (hH : ContinuousOn H s) (hW : ContinuousOn W s)
    (hne : ∀ x ∈ s, T.θ (Z x) ≠ 0) :
    ContinuousOn (fun x => T.ldD (Z x) (H x) (W x)) s := by
  have h0 : ContinuousOn (fun x => T.θ (Z x)) s := T.continuous.comp_continuousOn hZ
  have h1 : ContinuousOn (fun x => (T.θ (Z x))⁻¹) s := h0.inv₀ hne
  have h1' : ContinuousOn (fun x => (T.θ (Z x) ^ 2)⁻¹) s :=
    (h0.pow 2).inv₀ fun x hx => pow_ne_zero 2 (hne x hx)
  have h2 : ContinuousOn (fun x => fderiv ℂ T.θ (Z x) (H x)) s :=
    (T.continuous_fderiv.comp_continuousOn hZ).clm_apply hH
  have h3 : ContinuousOn (fun x => fderiv ℂ T.θ (Z x) (W x)) s :=
    (T.continuous_fderiv.comp_continuousOn hZ).clm_apply hW
  have h4 : ContinuousOn (fun x => fderiv ℂ (fderiv ℂ T.θ) (Z x) (H x) (W x)) s :=
    ((T.continuous_fderiv_fderiv.comp_continuousOn hZ).clm_apply hH).clm_apply hW
  exact (((h1'.mul h2).mul h3).neg).add (h1.mul h4)

end FermatTheta

end Azurite.Fermat
