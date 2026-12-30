/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19DebyeData
public import Azurite.Texts.DLMF.Chapter10.Section19

@[expose] public section

/-!
# Bessel functions in Debye's variable `s = ln z`

For `a, c ∈ ℂ` with `a² = −σν²` real, `w(s) = ℜ(c J_ν(a eˢ))` solves `w_ss = ν²(1 + σe^{2s})w`
(`debyeBesselW`, `hasDerivAt_debyeBesselW`): `J_ν(νz)` is `a = ν, c = 1` (`σ = −1`), and
`I_ν(νz) = ℜ(e^{−iνπ/2} J_ν(iνz))` is `a = iν, c = e^{−iνπ/2}` (`σ = 1`). Hence
`√q · w(S(ξ))` is a Liouville–Green solution of `W″ = (ν² + ψ)W` (`isLGSolution_debyeBessel`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `w(s) = ℜ(c J_ν(a eˢ))`. -/
noncomputable def debyeBesselW (ν : ℝ) (a c : ℂ) (s : ℝ) : ℂ := c * besselJ ν (a * (Real.exp s : ℂ))

/-- `s ↦ ℜ(c a eˢ J_ν′(a eˢ))`. -/
noncomputable def debyeBesselW₁ (ν : ℝ) (a c : ℂ) (s : ℝ) : ℂ :=
  c * (a * (Real.exp s : ℂ) * deriv (besselJ ν) (a * (Real.exp s : ℂ)))

theorem hasDerivAt_aexp (a : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a * (Real.exp s : ℂ)) (a * (Real.exp s : ℂ)) s := by
  have := ((Real.hasDerivAt_exp s).ofReal_comp).const_mul a
  simpa using this

theorem hasDerivAt_debyeBesselW (ν : ℝ) (a c : ℂ) {s : ℝ}
    (h : a * (Real.exp s : ℂ) ∈ slitPlane) :
    HasDerivAt (debyeBesselW ν a c) (debyeBesselW₁ ν a c s) s ∧
      HasDerivAt (debyeBesselW₁ ν a c)
        (((ν : ℂ) ^ 2 - a ^ 2 * (Real.exp (2 * s) : ℂ)) * debyeBesselW ν a c s) s := by
  obtain ⟨hJ, hJ'⟩ := (isODESolution_besselJ (ν : ℂ)).hasDerivAt isOpen_slitPlane h
  have hz := hasDerivAt_aexp a s
  have hz0 : a * (Real.exp s : ℂ) ≠ 0 := slitPlane_ne_zero h
  constructor
  · have := (hJ.comp s hz).const_mul c
    convert this using 1
    · rfl
    · simp only [debyeBesselW₁]; ring
  · have := ((hz.mul (hJ'.comp s hz))).const_mul c
    convert this using 1
    · rfl
    simp only [debyeBesselW, Function.comp_apply]
    rw [show (Real.exp (2 * s) : ℂ) = (Real.exp s : ℂ) ^ 2 by
      rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf]
    have ha : a ≠ 0 := left_ne_zero_of_mul hz0
    have he : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
    field_simp
    ring

/-- Real parts of derivatives. -/
theorem HasDerivAt.re_of_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h)

/-- **The Bessel side as a Liouville–Green solution**: `√q · ℜ(c J_ν(a e^{S(ξ)}))` solves
`W″ = (ν² + ψ)W` when `a² = −σν²`. -/
theorem isLGSolution_debyeBessel {σ ν : ℝ} {a c : ℂ} (ha : a ^ 2 = ((-σ * ν ^ 2 : ℝ) : ℂ))
    {S : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hS : ∀ ξ ∈ I, HasDerivAt S (debyeQ σ (S ξ))⁻¹ ξ)
    (hpos : ∀ ξ ∈ I, 0 < 1 + σ * Real.exp (2 * S ξ))
    (hslit : ∀ ξ ∈ I, a * (Real.exp (S ξ) : ℂ) ∈ slitPlane) :
    IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (debyeQ σ (S ξ)))
      (fun ξ => √(debyeQ σ (S ξ)) * (debyeBesselW ν a c (S ξ)).re) := by
  refine isLGSolution_debye (Q := debyeQ σ) (w := fun s => (debyeBesselW ν a c s).re)
    (w₁ := fun s => (debyeBesselW₁ ν a c s).re) hI hS
    (fun ξ hξ => hasDerivAt_debyeQ (hpos ξ hξ)) (fun ξ hξ => debyeQ_pos (hpos ξ hξ))
    (fun ξ hξ => HasDerivAt.re_of_real (hasDerivAt_debyeBesselW ν a c (hslit ξ hξ)).1)
    (fun ξ hξ => ?_)
  have h := HasDerivAt.re_of_real (hasDerivAt_debyeBesselW ν a c (hslit ξ hξ)).2
  convert h using 1
  rw [ha, debyeQ_sq (hpos ξ hξ).le]
  rw [show ((ν : ℂ) ^ 2 - ((-σ * ν ^ 2 : ℝ) : ℂ) * (Real.exp (2 * S ξ) : ℂ)) =
    ((ν ^ 2 * (1 + σ * Real.exp (2 * S ξ)) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]

/-! ### Any solution of Bessel's equation -/

/-- `w(s) = c F(a eˢ)` for a solution `F` of Bessel's equation. -/
noncomputable def debyeODEW (F : ℂ → ℂ) (a c : ℂ) (s : ℝ) : ℂ := c * F (a * (Real.exp s : ℂ))

noncomputable def debyeODEW₁ (F : ℂ → ℂ) (a c : ℂ) (s : ℝ) : ℂ :=
  c * (a * (Real.exp s : ℂ) * deriv F (a * (Real.exp s : ℂ)))

theorem hasDerivAt_debyeODEW {ν : ℝ} {F : ℂ → ℂ}
    (hF : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - (ν : ℂ) ^ 2 / z ^ 2) F)
    (a c : ℂ) {s : ℝ} (h : a * (Real.exp s : ℂ) ∈ slitPlane) :
    HasDerivAt (debyeODEW F a c) (debyeODEW₁ F a c s) s ∧
      HasDerivAt (debyeODEW₁ F a c)
        (((ν : ℂ) ^ 2 - a ^ 2 * (Real.exp (2 * s) : ℂ)) * debyeODEW F a c s) s := by
  obtain ⟨hJ, hJ'⟩ := hF.hasDerivAt isOpen_slitPlane h
  have hz := hasDerivAt_aexp a s
  have hz0 : a * (Real.exp s : ℂ) ≠ 0 := slitPlane_ne_zero h
  constructor
  · have := (hJ.comp s hz).const_mul c
    convert this using 1
    · rfl
    · simp only [debyeODEW₁]; ring
  · have := ((hz.mul (hJ'.comp s hz))).const_mul c
    convert this using 1
    · rfl
    simp only [debyeODEW, Function.comp_apply]
    rw [show (Real.exp (2 * s) : ℂ) = (Real.exp s : ℂ) ^ 2 by
      rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf]
    have ha : a ≠ 0 := left_ne_zero_of_mul hz0
    have he : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos s).ne'
    field_simp
    ring

theorem isLGSolution_debyeODE {σ ν : ℝ} {F : ℂ → ℂ}
    (hF : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - (ν : ℂ) ^ 2 / z ^ 2) F)
    {a c : ℂ} (ha : a ^ 2 = ((-σ * ν ^ 2 : ℝ) : ℂ))
    {S : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hS : ∀ ξ ∈ I, HasDerivAt S (debyeQ σ (S ξ))⁻¹ ξ)
    (hpos : ∀ ξ ∈ I, 0 < 1 + σ * Real.exp (2 * S ξ))
    (hslit : ∀ ξ ∈ I, a * (Real.exp (S ξ) : ℂ) ∈ slitPlane) :
    IsLGSolution I (fun _ => ν ^ 2) (fun ξ => debyePsi (debyeQ σ (S ξ)))
      (fun ξ => √(debyeQ σ (S ξ)) * (debyeODEW F a c (S ξ)).re) := by
  refine isLGSolution_debye (Q := debyeQ σ) (w := fun s => (debyeODEW F a c s).re)
    (w₁ := fun s => (debyeODEW₁ F a c s).re) hI hS
    (fun ξ hξ => hasDerivAt_debyeQ (hpos ξ hξ)) (fun ξ hξ => debyeQ_pos (hpos ξ hξ))
    (fun ξ hξ => HasDerivAt.re_of_real (hasDerivAt_debyeODEW hF a c (hslit ξ hξ)).1)
    (fun ξ hξ => ?_)
  have h := HasDerivAt.re_of_real (hasDerivAt_debyeODEW hF a c (hslit ξ hξ)).2
  convert h using 1
  rw [ha, debyeQ_sq (hpos ξ hξ).le]
  rw [show ((ν : ℂ) ^ 2 - ((-σ * ν ^ 2 : ℝ) : ℂ) * (Real.exp (2 * S ξ) : ℂ)) =
    ((ν ^ 2 * (1 + σ * Real.exp (2 * S ξ)) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]

end Azurite.DLMF
