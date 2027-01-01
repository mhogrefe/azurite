/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxMain

@[expose] public section

/-!
# `H^{(1)}_ν(νz)` in Liouville form; approximants built on `Ai(ωx)`

`Ŷ_H = r(z)H^{(1)}_ν(νz)` solves `D²Ŷ = (ν²ζ + ψ)Ŷ` (`besselYHc_liouville`). The approximant
`W^H_n = 𝒜(u)∑A_s/c^{3s} + 𝒜′(u)∑B_s/(c^{3s}c²)` with `𝒜(x) = Ai(xω)`, `𝒜′(x) = ωAi′(xω)`
(`apprWH`) satisfies the complex 2.8.15 residual identity (`CaseIIDataC.formal` is generic in the
Airy solution), so `E_H = Ŷ_H/Λ − W^H_n` (`errEH`) has `D²E_H = (ν²ζ + ψ)E_H − R_n𝒜(u)`.
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem differentiableOn_hankelH1 (ν : ℂ) : DifferentiableOn ℂ (hankelH1 ν) slitPlane :=
  (isODESolution_hankelH1 ν).1

/-- `u(z) = H^{(1)}_ν(νz)`. -/
noncomputable def besselHsc (ν : ℝ) (z : ℂ) : ℂ := hankelH1 ν (ν * z)

theorem hasDerivAt_besselHsc {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselHsc ν) (ν * deriv (hankelH1 ν) (ν * z)) z := by
  have hνz := ofReal_mul_mem_slitPlane hν hz
  have h1 := ((differentiableOn_hankelH1 ν).differentiableAt
    (isOpen_slitPlane.mem_nhds hνz)).hasDerivAt
  have := h1.comp z ((hasDerivAt_id z).const_mul (ν : ℂ))
  exact this.congr_deriv (by simp; ring)

theorem differentiableOn_besselHsc {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (besselHsc ν) slitPlane :=
  fun _ hz => (hasDerivAt_besselHsc hν hz).differentiableAt.differentiableWithinAt

/-- **Bessel's equation for `H^{(1)}_ν(νz)`.** -/
theorem besselHsc_ode {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselHsc ν)) z + z * deriv (besselHsc ν) z +
      (ν : ℂ) ^ 2 * (z ^ 2 - 1) * besselHsc ν z = 0 := by
  have hνz := ofReal_mul_mem_slitPlane hν hz
  have hdH := (differentiableOn_hankelH1 (ν : ℂ)).deriv isOpen_slitPlane
  have hev : deriv (besselHsc ν) =ᶠ[𝓝 z] fun w => ν * deriv (hankelH1 ν) (ν * w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_besselHsc hν hw).deriv
  have h2 : HasDerivAt (fun w => (ν : ℂ) * deriv (hankelH1 ν) (ν * w))
      (ν * (deriv (deriv (hankelH1 ν)) (ν * z) * ν)) z := by
    have := ((hdH.differentiableAt (isOpen_slitPlane.mem_nhds hνz)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (ν : ℂ))).const_mul (ν : ℂ)
    exact this.congr_deriv (by simp)
  rw [hev.deriv_eq, h2.deriv, (hasDerivAt_besselHsc hν hz).deriv]
  have h := bessel_eq_of_isODESolution (isODESolution_hankelH1 (ν : ℂ)) hνz
  simp only [besselHsc]
  linear_combination h

/-- `Ŷ_H = q^{−1/2}H^{(1)}_ν(νz)`. -/
noncomputable def besselYHc (ν : ℝ) (z : ℂ) : ℂ := rC z * besselHsc ν z

theorem differentiableOn_besselYHc {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (besselYHc ν) slitPlane :=
  differentiableOn_rC.mul (differentiableOn_besselHsc hν)

/-- **`D²Ŷ_H = (ν²ζ + ψ)Ŷ_H`.** -/
theorem besselYHc_liouville {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    dOp (dOp (besselYHc ν)) z = ((ν : ℂ) ^ 2 * zetaCut z + psiC z) * besselYHc ν z := by
  have h := liouville_bessel_cx (ν := (ν : ℂ)) (differentiableOn_besselHsc hν)
    (fun w hw => besselHsc_ode hν hw) hz
  simp only [dOp, besselYHc]
  exact h

/-! ### The rotated Airy function -/

/-- `𝒜(x) = Ai(xω)`. -/
noncomputable def aiW (x : ℂ) : ℂ := airyAi (x * omegaA)
/-- `𝒜′(x) = ωAi′(xω)`. -/
noncomputable def aiWD (x : ℂ) : ℂ := omegaA * airyAiD (x * omegaA)

theorem hasDerivAt_aiW (x : ℂ) : HasDerivAt aiW (aiWD x) x := by
  have := (hasDerivAt_airyAi (x * omegaA)).comp x ((hasDerivAt_id x).mul_const omegaA)
  exact this.congr_deriv (by simp [aiWD]; ring)

theorem hasDerivAt_aiWD (x : ℂ) : HasDerivAt aiWD (x * aiW x) x := by
  have := ((hasDerivAt_airyAiD (x * omegaA)).comp x ((hasDerivAt_id x).mul_const omegaA)).const_mul
    omegaA
  refine this.congr_deriv ?_
  simp only [aiW, one_mul]
  have h3 := omegaA_cube
  linear_combination x * airyAi (x * omegaA) * h3

/-! ### The approximant and the error -/

/-- `W^H_n = 𝒜(u)∑A_s/c^{3s} + 𝒜′(u)∑B_s/(c^{3s}c²)`. -/
noncomputable def apprWH (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  aiW (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z + aiWD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z

/-- `dW^H_n/dζ`. -/
noncomputable def apprW1H (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  aiW (cN ν * zetaCut z) * (sumAc (fun s => dOp (ucAh s)) (cN ν) n z +
      cN ν ^ 2 * zetaCut z * sumBc ucBh (cN ν) n z) +
    aiWD (cN ν * zetaCut z) * (cN ν * sumAc ucAh (cN ν) n z +
      sumBc (fun s => dOp (ucBh s)) (cN ν) n z)

theorem hasDerivAt_apprWH {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (apprWH ν n) (apprW1H ν n z * deriv zetaCut z) z ∧
      HasDerivAt (apprW1H ν n) (((cN ν ^ 3 * zetaCut z + psiC z) * apprWH ν n z +
        remR ν n z * aiW (cN ν * zetaCut z)) * deriv zetaCut z) z :=
  (caseIIDataC_bessel n).formal hn hasDerivAt_aiW hasDerivAt_aiWD (cN_ne_zero hν) hz

/-- `E_H = Ŷ_H/Λ − W^H_n`. -/
noncomputable def errEH (ν : ℝ) (n : ℕ) (Λ : ℂ) (z : ℂ) : ℂ := besselYHc ν z / Λ - apprWH ν n z

/-- `DE_H`. -/
noncomputable def errE1H (ν : ℝ) (n : ℕ) (Λ : ℂ) (z : ℂ) : ℂ :=
  dOp (besselYHc ν) z / Λ - apprW1H ν n z

theorem hasDerivAt_errEH {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) : HasDerivAt (errEH ν n Λ) (errE1H ν n Λ z * deriv zetaCut z) z := by
  have h1 := (hasDerivAt_of_dOp (differentiableOn_besselYHc hν) hz).div_const Λ
  have h2 := (hasDerivAt_apprWH hν hn hz).1
  exact (h1.sub h2).congr_deriv (by simp only [errE1H]; ring)

theorem hasDerivAt_errE1H {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (errE1H ν n Λ) ((((ν : ℂ) ^ 2 * zetaCut z + psiC z) * errEH ν n Λ z -
      remR ν n z * aiW (cN ν * zetaCut z)) * deriv zetaCut z) z := by
  have h1 := (hasDerivAt_of_dOp (differentiableOn_dOp (differentiableOn_besselYHc hν)) hz).div_const Λ
  have h2 := (hasDerivAt_apprWH hν hn hz).2
  refine (h1.sub h2).congr_deriv ?_
  rw [besselYHc_liouville hν hz, cN_cube hν]
  simp only [errEH]
  ring

theorem differentiableOn_errEH {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) :
    DifferentiableOn ℂ (errEH ν n Λ) slitPlane :=
  fun _ hz => (hasDerivAt_errEH hν hn Λ hz).differentiableAt.differentiableWithinAt

theorem differentiableOn_errE1H {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) :
    DifferentiableOn ℂ (errE1H ν n Λ) slitPlane :=
  fun _ hz => (hasDerivAt_errE1H hν hn Λ hz).differentiableAt.differentiableWithinAt

end Azurite.DLMF
