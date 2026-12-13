/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section18Hermite
public import Azurite.Texts.DLMF.Chapter7.Section9

@[expose] public section

/-!
# DLMF §7.10 Derivatives

* 7.10.1: `erf^{(n+1)}(z) = (−1)ⁿ (2/√π) Hₙ(z) e^{−z²}`, `Hₙ` the physicists' Hermite polynomials
  `physHermite` (§18.3), by induction with `H_{n+1} = 2xHₙ − Hₙ′`.
* 7.10.2: `w′ = −2zw + 2i/√π`, from the definition 7.2.3.
* 7.10.3: `w^{(n+2)} + 2z w^{(n+1)} + 2(n+1) w^{(n)} = 0`, by differentiating 7.10.2.
* 7.10.4: `f′ = −πz g`, `g′ = πz f − 1`, from `C′ = cos(πz²/2)`, `S′ = sin(πz²/2)`.
-/

open Complex Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### 7.10.1 -/

/-- **DLMF 7.10.1**: `d^{n+1} erf z/dz^{n+1} = (−1)ⁿ (2/√π) Hₙ(z) e^{−z²}`. -/
theorem dlmf_7_10_1 (n : ℕ) :
    iteratedDeriv (n + 1) erf = fun z =>
      (-1) ^ n * (2 / ((√π : ℝ) : ℂ)) * aeval z (physHermite n) * cexp (-z ^ 2) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_one]
    funext z
    rw [(hasDerivAt_erf z).deriv]
    simp [physHermite_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hE : HasDerivAt (fun z : ℂ => cexp (-z ^ 2)) (cexp (-z ^ 2) * (-(2 * z))) z := by
      have := ((hasDerivAt_pow 2 z).neg).cexp
      convert this using 1; simp
    have h := ((Polynomial.hasDerivAt_aeval (q := physHermite n) z).const_mul
      ((-1) ^ n * (2 / ((√π : ℝ) : ℂ)))).mul hE
    have h' : HasDerivAt (fun z => (-1) ^ n * (2 / ((√π : ℝ) : ℂ)) * aeval z (physHermite n) *
        cexp (-z ^ 2)) _ z := h
    rw [h'.deriv, physHermite_succ]
    simp only [map_sub, map_mul, aeval_X, map_ofNat]
    ring

/-! ### 7.10.2 and 7.10.3 -/

/-- **DLMF 7.10.2**: `w′(z) = −2z w(z) + 2i/√π`. -/
theorem dlmf_7_10_2 (z : ℂ) :
    HasDerivAt faddeeva (-2 * z * faddeeva z + 2 * I / ((√π : ℝ) : ℂ)) z := by
  have hint : faddeeva = fun z => cexp (-z ^ 2) *
      (1 + 2 * I / ((√π : ℝ) : ℂ) * originSegInt (fun w => cexp (w ^ 2)) z) := by
    funext z; rfl
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hE : HasDerivAt (fun z : ℂ => cexp (-z ^ 2)) (cexp (-z ^ 2) * (-(2 * z))) z := by
    have := ((hasDerivAt_pow 2 z).neg).cexp
    convert this using 1; simp
  have hO := hasDerivAt_originSegInt (f := fun w : ℂ => cexp (w ^ 2)) (by fun_prop) z
  rw [hint]
  refine (hE.mul ((hO.const_mul (2 * I / ((√π : ℝ) : ℂ))).const_add 1)).congr_deriv ?_
  have he : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (2 * I / ((√π : ℝ) : ℂ)) * he

theorem deriv_faddeeva : deriv faddeeva = fun z => -2 * z * faddeeva z + 2 * I / ((√π : ℝ) : ℂ) :=
  funext fun z => (dlmf_7_10_2 z).deriv

theorem contDiff_faddeeva : ContDiff ℂ ⊤ faddeeva :=
  dlmf_7_2_i_faddeeva_entire.contDiff

theorem hasDerivAt_iteratedDeriv_faddeeva (k : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv k faddeeva) (iteratedDeriv (k + 1) faddeeva z) z := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_faddeeva.differentiable_iteratedDeriv k
    (WithTop.coe_lt_top _)).differentiableAt).hasDerivAt

/-- **DLMF 7.10.3**: `w^{(n+2)}(z) + 2z w^{(n+1)}(z) + 2(n+1) w^{(n)}(z) = 0`. -/
theorem dlmf_7_10_3 (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 2) faddeeva z + 2 * z * iteratedDeriv (n + 1) faddeeva z +
      2 * (n + 1) * iteratedDeriv n faddeeva z = 0 := by
  induction n generalizing z with
  | zero =>
    have h1 : iteratedDeriv 1 faddeeva = fun z => -2 * z * faddeeva z + 2 * I / ((√π : ℝ) : ℂ) := by
      rw [iteratedDeriv_one, deriv_faddeeva]
    have h2 : HasDerivAt (iteratedDeriv 1 faddeeva)
        (-2 * faddeeva z + -2 * z * iteratedDeriv 1 faddeeva z) z := by
      rw [h1]
      have := ((((hasDerivAt_id z).const_mul (-2)).mul (dlmf_7_10_2 z)).add_const
        (2 * I / ((√π : ℝ) : ℂ)))
      refine this.congr_deriv ?_
      simp only [id, mul_one]
    rw [show (0 : ℕ) + 2 = 1 + 1 by rfl, (hasDerivAt_iteratedDeriv_faddeeva 1 z).unique h2]
    simp
  | succ n ih =>
    -- differentiate the identity for `n`
    have hd := (((hasDerivAt_iteratedDeriv_faddeeva (n + 2) z).add
      (((hasDerivAt_id z).const_mul 2).mul (hasDerivAt_iteratedDeriv_faddeeva (n + 1) z))).add
      ((hasDerivAt_iteratedDeriv_faddeeva n z).const_mul (2 * ((n : ℂ) + 1))))
    have hzero : HasDerivAt (fun z => iteratedDeriv (n + 2) faddeeva z +
        2 * id z * iteratedDeriv (n + 1) faddeeva z +
          2 * ((n : ℂ) + 1) * iteratedDeriv n faddeeva z) 0 z := by
      have : (fun z => iteratedDeriv (n + 2) faddeeva z +
          2 * id z * iteratedDeriv (n + 1) faddeeva z +
          2 * ((n : ℂ) + 1) * iteratedDeriv n faddeeva z) = fun _ => 0 := by
        funext z; simp only [id]; exact ih z
      rw [this]
      exact hasDerivAt_const z 0
    have := hd.unique hzero
    simp only [id, mul_one] at this
    push_cast
    linear_combination this

/-! ### 7.10.4 -/

/-- **DLMF 7.10.4**: `df(z)/dz = −πz g(z)`, `dg(z)/dz = πz f(z) − 1`. -/
theorem dlmf_7_10_4 (z : ℂ) :
    HasDerivAt fresnelAuxF (-(π * z * fresnelAuxG z)) z ∧
      HasDerivAt fresnelAuxG (π * z * fresnelAuxF z - 1) z := by
  have hu : HasDerivAt (fun z : ℂ => (π : ℂ) / 2 * z ^ 2) (π * z) z := by
    have := (hasDerivAt_pow 2 z).const_mul ((π : ℂ) / 2)
    convert this using 1; simp; ring
  have hcos := (Complex.hasDerivAt_cos _).comp z hu
  have hsin := (Complex.hasDerivAt_sin _).comp z hu
  have hC := hasDerivAt_fresnelC z
  have hS := hasDerivAt_fresnelS z
  have hcs := Complex.sin_sq_add_cos_sq ((π : ℂ) / 2 * z ^ 2)
  constructor
  · have h := (((hS.const_sub (1 / 2)).mul hcos).sub ((hC.const_sub (1 / 2)).mul hsin))
    refine h.congr_deriv ?_
    simp only [fresnelAuxG, Function.comp_apply]
    ring
  · have h := (((hC.const_sub (1 / 2)).mul hcos).add ((hS.const_sub (1 / 2)).mul hsin))
    refine h.congr_deriv ?_
    simp only [fresnelAuxF, Function.comp_apply]
    linear_combination (-1 : ℂ) * hcs

end Azurite.DLMF
