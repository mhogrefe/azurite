/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxKernel
public import Azurite.Texts.DLMF.Chapter10.Section20JConst
public import Azurite.Texts.DLMF.Chapter10.Section14Paris

@[expose] public section

/-!
# `J_ν(νz)` in Liouville form, complex `z`

`u(z) = J_ν(νz)` solves `z²u″ + zu′ + ν²(z² − 1)u = 0` on the cut plane (`besselJsc_ode`), so
`Ŷ = q^{−1/2}u` (`besselYc`) solves `D²Ŷ = (ν²ζ + ψ)Ŷ` (`besselYc_liouville`). On `(0, ∞)`,
`Ŷ(x) = W_J(ζ(x))` (`besselYc_ofReal`, `W_J` of `Section20JWr`), and `D` of a holomorphic function
that is real on `(0, ∞)` is the real `ζ`-derivative (`dOp_ofReal`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem ofReal_mul_mem_slitPlane {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    (ν : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [re_ofReal_mul, im_ofReal_mul]
  rcases hz with h | h
  · exact Or.inl (mul_pos hν h)
  · exact Or.inr (mul_ne_zero hν.ne' h)

/-- `u(z) = J_ν(νz)`. -/
noncomputable def besselJsc (ν : ℝ) (z : ℂ) : ℂ := besselJ ν (ν * z)

theorem hasDerivAt_besselJsc {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJsc ν) (ν * deriv (besselJ ν) (ν * z)) z := by
  have h1 := (hasDerivAt_besselJ ν (ofReal_mul_mem_slitPlane hν hz))
  have := h1.comp z ((hasDerivAt_id z).const_mul (ν : ℂ))
  rw [deriv_besselJ ν (ofReal_mul_mem_slitPlane hν hz)]
  exact this.congr_deriv (by ring)

theorem differentiableOn_besselJ' (ν : ℂ) : DifferentiableOn ℂ (besselJ ν) slitPlane :=
  fun _ hw => (hasDerivAt_besselJ ν hw).differentiableAt.differentiableWithinAt

theorem differentiableOn_besselJsc {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (besselJsc ν) slitPlane :=
  fun _ hz => (hasDerivAt_besselJsc hν hz).differentiableAt.differentiableWithinAt

/-- **Bessel's equation for `J_ν(νz)`**: `z²u″ + zu′ + ν²(z² − 1)u = 0`. -/
theorem besselJsc_ode {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselJsc ν)) z + z * deriv (besselJsc ν) z +
      (ν : ℂ) ^ 2 * (z ^ 2 - 1) * besselJsc ν z = 0 := by
  have hνz := ofReal_mul_mem_slitPlane hν hz
  have hdJ := (differentiableOn_besselJ' ν).deriv isOpen_slitPlane
  have hev : deriv (besselJsc ν) =ᶠ[𝓝 z] fun w => ν * deriv (besselJ ν) (ν * w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_besselJsc hν hw).deriv
  have h2 : HasDerivAt (fun w => (ν : ℂ) * deriv (besselJ ν) (ν * w))
      (ν * (deriv (deriv (besselJ ν)) (ν * z) * ν)) z := by
    have := ((hdJ.differentiableAt (isOpen_slitPlane.mem_nhds hνz)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (ν : ℂ))).const_mul (ν : ℂ)
    exact this.congr_deriv (by ring)
  rw [hev.deriv_eq, h2.deriv, (hasDerivAt_besselJsc hν hz).deriv]
  have h := dlmf_10_2_1_besselJ ν hνz
  simp only [besselJsc]
  linear_combination h

/-- `Ŷ = q^{−1/2}J_ν(νz)`. -/
noncomputable def besselYc (ν : ℝ) (z : ℂ) : ℂ := rC z * besselJsc ν z

theorem differentiableOn_besselYc {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (besselYc ν) slitPlane :=
  differentiableOn_rC.mul (differentiableOn_besselJsc hν)

/-- **`D²Ŷ = (ν²ζ + ψ)Ŷ`.** -/
theorem besselYc_liouville {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    dOp (dOp (besselYc ν)) z = ((ν : ℂ) ^ 2 * zetaCut z + psiC z) * besselYc ν z := by
  have h := liouville_bessel_cx (ν := (ν : ℂ)) (differentiableOn_besselJsc hν)
    (fun w hw => besselJsc_ode hν hw) hz
  simp only [dOp, besselYc]
  exact h

/-- **On `(0, ∞)`, `Ŷ(x) = W_J(ζ(x))`.** -/
theorem besselYc_ofReal {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    besselYc ν x = (besselWJ ν (unifZeta x) : ℂ) := by
  rw [besselYc, rC_ofReal hx, besselJsc, besselWJ, liouvilleW, besselJs, unifZOf_unifZeta hx,
    ofReal_mul (unifQ (unifZeta x) ^ (-(1 / 2 : ℝ))), besselJR_eq (mul_pos hν hx)]
  push_cast; ring

/-- **`D` on `(0, ∞)` is the real `ζ`-derivative**: if `G` is holomorphic and `G(x) = g(ζ(x))` near
`x₀ > 0` with `g′(ζ(x₀)) = g₁`, then `DG(x₀) = g₁`. -/
theorem dOp_ofReal {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G slitPlane) {g : ℝ → ℝ} {g₁ x₀ : ℝ}
    (hx₀ : 0 < x₀) (hg : ∀ᶠ x : ℝ in 𝓝 x₀, G (x : ℂ) = (g (unifZeta x) : ℂ))
    (hgd : HasDerivAt g g₁ (unifZeta x₀)) : dOp G x₀ = g₁ := by
  have hs : (x₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hx₀)
  have h1 := ((hG.differentiableAt (isOpen_slitPlane.mem_nhds hs)).hasDerivAt).comp_ofReal
  have hζd : HasDerivAt unifZeta (deriv unifZeta x₀) x₀ :=
    (((contDiffOn_unifZeta (n := 1)).differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hx₀)).hasDerivAt
  have h2 := (hgd.comp x₀ hζd).ofReal_comp
  have hu := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [hg] with x hx; simpa using hx))
  have e := deriv_zetaCut_eq hs
  rw [deriv_zetaCut_ofReal hx₀] at e
  simp only [dOp, hu]
  push_cast
  linear_combination (-(g₁ : ℂ)) * e

end Azurite.DLMF
