/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Sheets
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# The theta function of the Fermat curve and its logarithmic derivative

`docs/schneider_beta_plan.md`, F5.

* `FermatTheta N`: a theta function for the period lattice of the Fermat curve
  (`PeriodData.exists_theta`), bundled; `exists_fermatTheta`.
* `ld z = (θ z)⁻¹ • dθ(z)`; **`ld_add`**: `ld (z + λ) = ld z + 2πi·ell λ` for periods `λ`.
* **`sum_ell_cj_Dv`**: `Σ_g ell (cj g) (Dv g) = |Idx N|` (the trace of the identity) — the number
  of zeros of `θ(U − e)` on the curve.
-/

namespace Azurite.Fermat

open Complex Set Filter
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

variable (N) in
/-- A theta function for the period lattice of the Fermat curve. -/
structure FermatTheta where
  /-- The theta function. -/
  θ : (Idx N → ℂ) → ℂ
  /-- The exponents of the quasi-periodicity. -/
  ell : (Idx N → ℂ) → (Idx N → ℂ) →L[ℂ] ℂ
  hθ : ∀ z, ContDiffAt ℂ ω θ z
  hgrow : ∃ C : ℝ, ∀ z, ‖θ z‖ ≤ C * Real.exp (C * ‖z‖ ^ 2)
  hne : ∃ z, θ z ≠ 0
  hper : ∀ x ∈ (PD N).Λ, ∃ q : ℂ, ∀ z,
    θ (z + x) = cexp (2 * π * I * (ell x z + q)) * θ z
  hkey : ∀ z, ∑ g : Grp N, ell ((PD N).cj g) z • (PD N).Dv g = z
  hell : ∀ x z, ell x z = Theta.herm (PD N).hw z x / (2 * I)

theorem exists_fermatTheta : Nonempty (FermatTheta N) := by
  obtain ⟨θ, ell, h1, h2, h3, h4, h5, h6⟩ := (PD N).exists_theta
  exact ⟨⟨θ, ell, h1, h2, h3, h4, h5, h6⟩⟩

namespace FermatTheta

variable (T : FermatTheta N)

theorem differentiable : Differentiable ℂ T.θ := fun z => (T.hθ z).differentiableAt (by simp)

theorem continuous : Continuous T.θ := T.differentiable.continuous

/-- The logarithmic derivative of the theta function. -/
noncomputable def ld (z : Idx N → ℂ) : (Idx N → ℂ) →L[ℂ] ℂ := (T.θ z)⁻¹ • fderiv ℂ T.θ z

theorem theta_add_ne_zero {x : Idx N → ℂ} (hx : x ∈ (PD N).Λ) {z : Idx N → ℂ}
    (hz : T.θ z ≠ 0) : T.θ (z + x) ≠ 0 := by
  obtain ⟨q, hq⟩ := T.hper x hx
  rw [hq]
  exact mul_ne_zero (Complex.exp_ne_zero _) hz

theorem theta_sub_ne_zero {x : Idx N → ℂ} (hx : x ∈ (PD N).Λ) {z : Idx N → ℂ}
    (hz : T.θ z ≠ 0) : T.θ (z - x) ≠ 0 := by
  rw [sub_eq_add_neg]
  exact T.theta_add_ne_zero ((PD N).Λ.neg_mem hx) hz

/-- **The logarithmic derivative is periodic up to a constant.** -/
theorem ld_add {x : Idx N → ℂ} (hx : x ∈ (PD N).Λ) {z : Idx N → ℂ} (hz : T.θ z ≠ 0) :
    T.ld (z + x) = T.ld z + (2 * π * I : ℂ) • T.ell x := by
  obtain ⟨q, hq⟩ := T.hper x hx
  have h1 : HasFDerivAt (fun w => T.θ (w + x)) (fderiv ℂ T.θ (z + x)) z := by
    have := (T.differentiable (z + x)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const x)
    simpa [Function.comp_def] using this
  have h2 : HasFDerivAt (fun w : Idx N → ℂ => 2 * π * I * (T.ell x w + q))
      ((2 * π * I : ℂ) • T.ell x) z :=
    ((T.ell x).hasFDerivAt.add_const q).const_mul (2 * π * I)
  have h3 := h2.cexp.mul (T.differentiable z).hasFDerivAt
  have hfun : (fun w => T.θ (w + x))
      = fun w => cexp (2 * π * I * (T.ell x w + q)) * T.θ w := funext hq
  rw [hfun] at h1
  have h4 := h1.unique h3
  have hE : cexp (2 * π * I * (T.ell x z + q)) ≠ 0 := Complex.exp_ne_zero _
  ext v
  have h5 := congrArg (fun L : (Idx N → ℂ) →L[ℂ] ℂ => L v) h4
  simp only [add_apply, smul_apply, smul_eq_mul] at h5
  simp only [ld, add_apply, smul_apply, smul_eq_mul,
    hq z, h5]
  field_simp

theorem ld_sub {x : Idx N → ℂ} (hx : x ∈ (PD N).Λ) {z : Idx N → ℂ} (hz : T.θ z ≠ 0) :
    T.ld (z - x) = T.ld z - (2 * π * I : ℂ) • T.ell x := by
  have h := T.ld_add hx (T.theta_sub_ne_zero hx hz)
  rw [sub_add_cancel] at h
  rw [h]
  abel

/-- **The trace of the identity**: the number of zeros of `θ(U − e)` on the curve. -/
theorem sum_ell_cj_Dv :
    ∑ g : Grp N, T.ell ((PD N).cj g) ((PD N).Dv g) = Fintype.card (Idx N) := by
  classical
  have h1 : ∀ k : Idx N, ∑ g : Grp N,
      T.ell ((PD N).cj g) (Pi.single k 1) * (PD N).Dv g k = 1 := by
    intro k
    have := congrFun (T.hkey (Pi.single k 1)) k
    simpa [Finset.sum_apply] using this
  have h2 : ∀ g : Grp N, T.ell ((PD N).cj g) ((PD N).Dv g)
      = ∑ k, T.ell ((PD N).cj g) (Pi.single k 1) * (PD N).Dv g k := by
    intro g
    have hD : (PD N).Dv g = ∑ k, (PD N).Dv g k • (Pi.single k 1 : Idx N → ℂ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hD]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  simp only [h2]
  rw [Finset.sum_comm]
  simp [h1]

end FermatTheta

end Azurite.Fermat
