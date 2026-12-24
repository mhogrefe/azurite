/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# DLMF 10.21.11: the differential equation of `ρ_ν(t)`

`dρ/dt = g(ρ)` with `g(x) = (π²/2)x(J_ν(x)² + Y_ν(x)²)` (`hasDerivAt_besselRho`, `M² = J² + Y²`),
so `ρ″ = g′(ρ)g(ρ)` and `ρ‴ = (g″(ρ)g(ρ) + g′(ρ)²)g(ρ)`. With `S = J² + Y²`, `T = JJ′ + YY′`,
`U = J′² + Y′²` and Bessel's equation, `2x²g″g − x²g′² + (4x² + 1 − 4ν²)g² = π⁴x⁴(SU − T²)`, and
Lagrange's identity `SU − T² = (JY′ − YJ′)² = (2/(πx))²` gives **10.21.11**
`2ρ²ρ′ρ‴ − 3ρ²ρ″² − 4π²ρ²ρ′² + (4ρ² + 1 − 4ν²)ρ′⁴ = 0`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

section ode

variable (ν : ℝ)

/-- `g(x) = (π²/2)x(J_ν² + Y_ν²)`. -/
noncomputable def rhoG (x : ℝ) : ℝ := π ^ 2 / 2 * x * (besselJr ν x ^ 2 + besselYr ν x ^ 2)

/-- `g′`. -/
noncomputable def rhoG1 (x : ℝ) : ℝ :=
  π ^ 2 / 2 * ((besselJr ν x ^ 2 + besselYr ν x ^ 2) +
    x * (2 * besselJr ν x * besselJrD ν x + 2 * besselYr ν x * besselYrD ν x))

/-- `g″` (with `J″`, `Y″` from Bessel's equation). -/
noncomputable def rhoG2 (x : ℝ) : ℝ :=
  π ^ 2 / 2 * ((2 * besselJr ν x * besselJrD ν x + 2 * besselYr ν x * besselYrD ν x) +
    ((2 * besselJr ν x * besselJrD ν x + 2 * besselYr ν x * besselYrD ν x) +
      x * (2 * besselJrD ν x * besselJrD ν x +
        2 * besselJr ν x * (-(besselJrD ν x / x + (1 - ν ^ 2 / x ^ 2) * besselJr ν x)) +
        2 * besselYrD ν x * besselYrD ν x +
        2 * besselYr ν x * (-(besselYrD ν x / x + (1 - ν ^ 2 / x ^ 2) * besselYr ν x)))))

variable {ν}

theorem hasDerivAt_rhoG {x : ℝ} (hx : 0 < x) : HasDerivAt (rhoG ν) (rhoG1 ν x) x := by
  have h := ((hasDerivAt_id' x).const_mul (π ^ 2 / 2)).mul
    (((hasDerivAt_besselJr (ν := ν) hx).pow 2).add ((hasDerivAt_besselYr (ν := ν) hx).pow 2))
  refine h.congr_deriv ?_
  simp only [rhoG1, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

theorem hasDerivAt_rhoG1 {x : ℝ} (hx : 0 < x) : HasDerivAt (rhoG1 ν) (rhoG2 ν x) x := by
  have hJ := hasDerivAt_besselJr (ν := ν) hx
  have hY := hasDerivAt_besselYr (ν := ν) hx
  have hJD := hasDerivAt_besselJrD (ν := ν) hx
  have hYD := hasDerivAt_besselYrD (ν := ν) hx
  have h := ((hJ.pow 2).add (hY.pow 2)).add ((hasDerivAt_id' x).mul
    ((((hJ.const_mul 2).mul hJD)).add ((hY.const_mul 2).mul hYD)))
  have h2 := h.const_mul (π ^ 2 / 2)
  refine h2.congr_deriv ?_
  simp only [rhoG2, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

theorem rhoG_pos {x : ℝ} (hx : 0 < x) : 0 < rhoG ν x := by
  have hM := besselM_pos ν hx
  have hS : besselM ν x ^ 2 = besselJr ν x ^ 2 + besselYr ν x ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [rhoG, ← hS]; have := Real.pi_pos; positivity

theorem hasDerivAt_besselRho_rhoG (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselRho ν) (rhoG ν (besselRho ν t)) t := by
  have h := hasDerivAt_besselRho hν ht
  have hS : besselM ν (besselRho ν t) ^ 2 =
      besselJr ν (besselRho ν t) ^ 2 + besselYr ν (besselRho ν t) ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine h.congr_deriv ?_
  rw [hS, rhoG]; ring

/-- The identity `2x²g″g − x²g′² − 4π²x² + (4x² + 1 − 4ν²)g² = 0`. -/
theorem rhoG_identity {x : ℝ} (hx : 0 < x) :
    2 * x ^ 2 * rhoG2 ν x * rhoG ν x - x ^ 2 * rhoG1 ν x ^ 2 - 4 * π ^ 2 * x ^ 2 +
      (4 * x ^ 2 + 1 - 4 * ν ^ 2) * rhoG ν x ^ 2 = 0 := by
  have hW := besselJr_wronskian (ν := ν) hx
  have hπ := Real.pi_pos
  have hW2 : (besselJr ν x * besselYrD ν x - besselYr ν x * besselJrD ν x) * (π * x) = 2 := by
    rw [hW]; field_simp
  simp only [rhoG, rhoG1, rhoG2]
  field_simp
  linear_combination (4 * π ^ 2 * x ^ 2 *
    ((besselJr ν x * besselYrD ν x - besselYr ν x * besselJrD ν x) * (π * x) + 2)) * hW2

/-- **DLMF 10.21.11**: `2ρ²ρ′ρ‴ − 3ρ²(ρ″)² − 4π²ρ²(ρ′)² + (4ρ² + 1 − 4ν²)(ρ′)⁴ = 0`,
`ρ = ρ_ν(t)`, primes `d/dt` (`ν ≥ 0`, `t > 0`). -/
theorem dlmf_10_21_11 (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    2 * besselRho ν t ^ 2 * deriv (besselRho ν) t * deriv (deriv (deriv (besselRho ν))) t -
      3 * besselRho ν t ^ 2 * deriv (deriv (besselRho ν)) t ^ 2 -
      4 * π ^ 2 * besselRho ν t ^ 2 * deriv (besselRho ν) t ^ 2 +
      (4 * besselRho ν t ^ 2 + 1 - 4 * ν ^ 2) * deriv (besselRho ν) t ^ 4 = 0 := by
  set ρ := besselRho ν
  have hρpos : ∀ s, 0 < s → 0 < ρ s := fun s hs => besselRho_pos hν hs
  -- first derivative
  have d1 : ∀ s, 0 < s → deriv ρ =ᶠ[𝓝 s] fun r => rhoG ν (ρ r) := by
    intro s hs
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (hasDerivAt_besselRho_rhoG hν hr).deriv
  -- second derivative
  have h2 : ∀ s, 0 < s → HasDerivAt (fun r => rhoG ν (ρ r))
      (rhoG1 ν (ρ s) * rhoG ν (ρ s)) s := fun s hs =>
    (hasDerivAt_rhoG (hρpos s hs)).comp s (hasDerivAt_besselRho_rhoG hν hs)
  have d2 : deriv (deriv ρ) =ᶠ[𝓝 t] fun r => rhoG1 ν (ρ r) * rhoG ν (ρ r) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [(d1 r hr).deriv_eq]; exact (h2 r hr).deriv
  -- third derivative
  have h3 : HasDerivAt (fun r => rhoG1 ν (ρ r) * rhoG ν (ρ r))
      (rhoG2 ν (ρ t) * rhoG ν (ρ t) * rhoG ν (ρ t) +
        rhoG1 ν (ρ t) * (rhoG1 ν (ρ t) * rhoG ν (ρ t))) t :=
    ((hasDerivAt_rhoG1 (hρpos t ht)).comp t (hasDerivAt_besselRho_rhoG hν ht)).mul (h2 t ht)
  rw [d2.deriv_eq, h3.deriv, (d2.eq_of_nhds), (hasDerivAt_besselRho_rhoG hν ht).deriv]
  have key := rhoG_identity (ν := ν) (hρpos t ht)
  set x := ρ t
  set g := rhoG ν x
  set g1 := rhoG1 ν x
  set g2 := rhoG2 ν x
  linear_combination g ^ 2 * key

end ode

end Azurite.DLMF
