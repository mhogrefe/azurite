/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Master
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# The derivative of the logarithmic derivative

`docs/schneider_beta_plan.md`, plan Y (P3).

* `ldD z h w = −θ⁻²·dθ(h)·dθ(w) + θ⁻¹·d²θ(h, w)` — the second logarithmic derivative of the
  theta function; **`ldD_symm`**.
* `hasFDerivAt_ld_apply`: `z ↦ ld z w` has derivative `h ↦ ldD z h w` where `θ z ≠ 0`;
  `hasDerivAt_ld_comp`, `hasDerivAt_ld_comp_real`: along curves.
-/

namespace Azurite.Fermat

open Complex Set Filter
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

namespace FermatTheta

variable (T : FermatTheta N)

/-- The second logarithmic derivative of the theta function. -/
noncomputable def ldD (z h w : Idx N → ℂ) : ℂ :=
  -((T.θ z ^ 2)⁻¹ * fderiv ℂ T.θ z h * fderiv ℂ T.θ z w)
    + (T.θ z)⁻¹ * fderiv ℂ (fderiv ℂ T.θ) z h w

/-- **The second logarithmic derivative is symmetric.** -/
theorem ldD_symm (z h w : Idx N → ℂ) : T.ldD z h w = T.ldD z w h := by
  have hs : IsSymmSndFDerivAt ℂ T.θ z := (T.hθ z).isSymmSndFDerivAt_of_omega
  unfold ldD
  rw [hs h w]
  ring

theorem hasFDerivAt_ld_apply {z : Idx N → ℂ} (hz : T.θ z ≠ 0) (w : Idx N → ℂ) :
    HasFDerivAt (fun z => T.ld z w)
      ((T.θ z)⁻¹ • (fderiv ℂ (fderiv ℂ T.θ) z).flip w
        + fderiv ℂ T.θ z w • (-(T.θ z ^ 2)⁻¹ • fderiv ℂ T.θ z)) z := by
  have h1 : HasFDerivAt (fun z => (T.θ z)⁻¹) (-(T.θ z ^ 2)⁻¹ • fderiv ℂ T.θ z) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z (T.differentiable z).hasFDerivAt
  have h2 : HasFDerivAt (fun z => fderiv ℂ T.θ z w) ((fderiv ℂ (fderiv ℂ T.θ) z).flip w) z := by
    have := (T.differentiable_fderiv z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    simpa using this
  have h3 := h1.mul h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [ld]

theorem hasFDerivAt_ld_apply_apply (z w h : Idx N → ℂ) :
    ((T.θ z)⁻¹ • (fderiv ℂ (fderiv ℂ T.θ) z).flip w
        + fderiv ℂ T.θ z w • (-(T.θ z ^ 2)⁻¹ • fderiv ℂ T.θ z)) h = T.ldD z h w := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, ldD]
  ring

/-- The derivative of `ld (c φ) w` along a holomorphic curve. -/
theorem hasDerivAt_ld_comp {c : ℂ → Idx N → ℂ} {c' : Idx N → ℂ} {φ : ℂ}
    (hc : HasDerivAt c c' φ) (hz : T.θ (c φ) ≠ 0) (w : Idx N → ℂ) :
    HasDerivAt (fun φ => T.ld (c φ) w) (T.ldD (c φ) c' w) φ := by
  have := (T.hasFDerivAt_ld_apply hz w).comp_hasDerivAt φ hc
  rwa [T.hasFDerivAt_ld_apply_apply] at this

/-- The derivative of `ld (c t) w` along a real curve. -/
theorem hasDerivAt_ld_comp_real {c : ℝ → Idx N → ℂ} {c' : Idx N → ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hz : T.θ (c t) ≠ 0) (w : Idx N → ℂ) :
    HasDerivAt (fun t => T.ld (c t) w) (T.ldD (c t) c' w) t := by
  have h1 : HasFDerivAt (fun z => T.ld z w)
      (((T.θ (c t))⁻¹ • (fderiv ℂ (fderiv ℂ T.θ) (c t)).flip w
        + fderiv ℂ T.θ (c t) w • (-(T.θ (c t) ^ 2)⁻¹ • fderiv ℂ T.θ (c t))).restrictScalars ℝ)
      (c t) := (T.hasFDerivAt_ld_apply hz w).restrictScalars ℝ
  have := h1.comp_hasDerivAt t hc
  rw [ContinuousLinearMap.coe_restrictScalars', T.hasFDerivAt_ld_apply_apply] at this
  exact this

end FermatTheta

end Azurite.Fermat
