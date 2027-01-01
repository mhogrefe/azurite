/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section2Y
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# DLMF §10.3: Graphics

§10.3 consists of figures. Formalized here is what they display, as far as §10.2 provides it:

* Figures 10.3.1, 10.3.5: `J₀(0) = 1` and `J_ν(0) = 0` for `ν ≠ 0` (`dlmf_figure_10_3_1_J0_zero`,
  `dlmf_figure_10_3_5_zero`).
* Figures 10.3.2, 10.3.3: the moduli `M_ν = (J_ν² + Y_ν²)^{1/2}`, `N_ν = (J_ν′² + Y_ν′²)^{1/2}`
  (10.18.1, 10.18.2; `besselM`, `besselN`) envelope `±J_ν`, `±Y_ν`, resp. `±J_ν′`, `±Y_ν′`
  (`besselM_envelope`, `besselN_envelope`).
* Figures 10.3.9–10.3.16: for real `ν` the surfaces `|J_ν(x + iy)|`, `|Y_ν(x+iy)|` are symmetric
  in `y` with the phase reversed, off the cut (`besselJ_conj`, `besselY_conj`,
  `dlmf_figure_10_3_9_symm`); `|H^{(1)}_ν(x − iy)| = |H^{(2)}_ν(x + iy)|` (`hankelH1_conj`); for
  integer order `J_n` is symmetric in `y` and in `x` on the whole plane (`besselJ_int_conj`,
  `dlmf_figure_10_3_9_int`).

Not formalized here: the phases `θ_ν`, `φ_ν` of Figure 10.3.4 (§10.18), positivity of `M_ν` (needs
the Wronskian 10.5.2), the zeros and the behaviour as `x → 0+` visible in the figures (§10.7,
§10.21), the cut of Figures 10.3.15–10.3.16 (§10.11), and Figures 10.3.17–10.3.19 (`J̃_ν`, `Ỹ_ν`,
§10.24).
-/

open Complex Filter Topology Set ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-! ### Values at `0` -/

/-- **Figure 10.3.1**: `J₀(0) = 1`. -/
theorem dlmf_figure_10_3_1_J0_zero : besselJ 0 0 = 1 := by
  rw [besselJ_eq_complexBesselJ, Complex.besselJ_zero]; simp

/-- **Figure 10.3.5**: `J_ν(0) = 0` for `ν ≠ 0`. -/
theorem dlmf_figure_10_3_5_zero {ν : ℂ} (hν : ν ≠ 0) : besselJ ν 0 = 0 := by
  rw [besselJ_eq_complexBesselJ, Complex.besselJ_zero]; simp [hν]

/-! ### Moduli -/

/-- `M_ν(x) = (J_ν(x)² + Y_ν(x)²)^{1/2}` (10.18.1). -/
noncomputable def besselM (ν x : ℝ) : ℝ :=
  Real.sqrt ((besselJ ν x).re ^ 2 + (besselY ν x).re ^ 2)

/-- `N_ν(x) = (J_ν′(x)² + Y_ν′(x)²)^{1/2}` (10.18.2). -/
noncomputable def besselN (ν x : ℝ) : ℝ :=
  Real.sqrt ((deriv (besselJ ν) x).re ^ 2 + (deriv (besselY ν) x).re ^ 2)

/-- **Figure 10.3.2**: `M_ν` envelopes `±J_ν`, `±Y_ν`. -/
theorem besselM_envelope (ν x : ℝ) :
    |(besselJ ν x).re| ≤ besselM ν x ∧ |(besselY ν x).re| ≤ besselM ν x :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (besselY ν x).re]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (besselJ ν x).re])⟩

/-- **Figure 10.3.3**: `N_ν` envelopes `±J_ν′`, `±Y_ν′`. -/
theorem besselN_envelope (ν x : ℝ) :
    |(deriv (besselJ ν) x).re| ≤ besselN ν x ∧ |(deriv (besselY ν) x).re| ≤ besselN ν x :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (deriv (besselY ν) x).re]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (deriv (besselJ ν) x).re])⟩

/-! ### Reflection in the real axis -/

theorem arg_half_mul (z : ℂ) : (1 / 2 * z).arg = z.arg := by
  have := arg_ofReal_mul (r := 1 / 2) (by norm_num) z
  simpa using this

/-- `J_{ν̄}(z̄) = conj J_ν(z)` off the negative real axis. -/
theorem besselJ_conj {z : ℂ} (hz : z.arg ≠ π) (ν : ℂ) :
    besselJ (conj ν) (conj z) = conj (besselJ ν z) := by
  have hq : (1 / 2 * z).arg ≠ π := by rwa [arg_half_mul]
  have hq' : (conj (1 / 2 * z)).arg ≠ π := by
    rw [arg_conj]; simp only [hq, ↓reduceIte]
    intro h
    have := neg_pi_lt_arg (1 / 2 * z)
    linarith
  have hp : (1 / 2 * conj z) ^ conj ν = conj ((1 / 2 * z) ^ ν) := by
    have := cpow_conj (conj (1 / 2 * z)) ν hq'
    rw [conj_conj] at this
    rw [← this, map_mul, map_div₀, map_one, map_ofNat]
  rw [besselJ, besselJ, map_mul, ← hp, conj_tsum]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, ← Gamma_conj,
    map_add, map_ofNat]

/-- `∂J_ν/∂ν` at `(ν̄, z̄)` is `conj` of its value at `(ν, z)`. -/
theorem besselJD_conj {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) (ν : ℂ) :
    besselJD (conj ν) (conj z) = conj (besselJD ν z) := by
  have h := ((dlmf_10_2_2_entire_nu hz0) ν).hasDerivAt.conj_conj
  have e : (conj ∘ (fun μ => besselJ μ z) ∘ conj) = fun μ => besselJ μ (conj z) := by
    funext μ
    simp only [Function.comp_apply]
    rw [← besselJ_conj hz, conj_conj]
  rw [e] at h
  exact h.deriv

theorem conj_ofReal_mul_pi (ν : ℝ) : conj ((ν : ℂ) * π) = (ν : ℂ) * π := by
  rw [map_mul, conj_ofReal, conj_ofReal]

/-- `Y_ν(z̄) = conj Y_ν(z)` for real `ν`, off the cut. -/
theorem besselY_conj {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) (ν : ℝ) :
    besselY ν (conj z) = conj (besselY ν z) := by
  by_cases h : ∃ n : ℤ, (ν : ℂ) = n
  · obtain ⟨n, hn⟩ := h
    rw [hn, dlmf_10_2_4, dlmf_10_2_4]
    have e1 := besselJD_conj hz hz0 (n : ℂ)
    have e2 := besselJD_conj hz hz0 (-(n : ℂ))
    rw [map_intCast] at e1
    rw [map_neg, map_intCast] at e2
    rw [e1, e2]
    simp only [map_add, map_mul, map_div₀, map_one, conj_ofReal, map_zpow₀, map_neg]
  · push Not at h
    rw [dlmf_10_2_3 h, dlmf_10_2_3 h]
    have e1 := besselJ_conj hz (ν : ℂ)
    have e2 := besselJ_conj hz (-(ν : ℂ))
    rw [conj_ofReal] at e1
    rw [map_neg, conj_ofReal] at e2
    rw [e1, e2]
    have hc : conj (cos ((ν : ℂ) * π)) = cos ((ν : ℂ) * π) := by
      rw [← cos_conj, conj_ofReal_mul_pi]
    have hs : conj (sin ((ν : ℂ) * π)) = sin ((ν : ℂ) * π) := by
      rw [← sin_conj, conj_ofReal_mul_pi]
    simp only [map_div₀, map_sub, map_mul, hc, hs]

/-- `H^{(1)}_ν(z̄) = conj H^{(2)}_ν(z)` for real `ν`, off the cut; in particular
`|H^{(1)}_ν(x − iy)| = |H^{(2)}_ν(x + iy)|`. -/
theorem hankelH1_conj {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) (ν : ℝ) :
    hankelH1 ν (conj z) = conj (hankelH2 ν z) := by
  have e := besselJ_conj hz (ν : ℂ)
  rw [conj_ofReal] at e
  rw [hankelH1, hankelH2, e, besselY_conj hz hz0, map_sub, map_mul, conj_I]
  ring

/-- **Figures 10.3.9–10.3.16**: for real `ν` the moduli `|J_ν|`, `|Y_ν|` are symmetric under
`z ↦ z̄` off the cut. -/
theorem dlmf_figure_10_3_9_symm {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) (ν : ℝ) :
    ‖besselJ ν (conj z)‖ = ‖besselJ ν z‖ ∧ ‖besselY ν (conj z)‖ = ‖besselY ν z‖ := by
  have e := besselJ_conj hz (ν : ℂ)
  rw [conj_ofReal] at e
  rw [e, besselY_conj hz hz0, Complex.norm_conj, Complex.norm_conj]
  exact ⟨rfl, rfl⟩

/-- For integer order, `J_n(z̄) = conj J_n(z)` on the whole plane. -/
theorem besselJ_int_conj (n : ℤ) (z : ℂ) : besselJ n (conj z) = conj (besselJ n z) := by
  by_cases hz : z.arg = π
  · have hre : z.re < 0 := by
      have h := arg_eq_pi_iff.1 hz; exact h.1
    have him : z.im = 0 := (arg_eq_pi_iff.1 hz).2
    have hzc : conj z = z := by rw [conj_eq_iff_im]; exact him
    rw [hzc]
    set x : ℝ := -z.re
    have hx : 0 < x := by simp only [x]; linarith
    have hzx : z = -(x : ℂ) := by
      apply Complex.ext <;> simp [x, him]
    rw [hzx, besselJ_eq_complexBesselJ, Complex.besselJ_int_neg, ← besselJ_eq_complexBesselJ]
    have hJ := besselJ_ofReal_im (n : ℝ) hx
    push_cast at hJ
    have hr : conj (besselJ n x) = besselJ n x := by rw [conj_eq_iff_im]; exact hJ
    rw [map_mul, hr, map_zpow₀, map_neg, map_one]
  · have := besselJ_conj hz (n : ℂ)
    rwa [map_intCast] at this

/-- **Figures 10.3.9, 10.3.11, 10.3.13**: `|J_n(x + iy)|` is symmetric in `x` and in `y`. -/
theorem dlmf_figure_10_3_9_int (n : ℤ) (z : ℂ) :
    ‖besselJ n (-z)‖ = ‖besselJ n z‖ ∧ ‖besselJ n (conj z)‖ = ‖besselJ n z‖ := by
  refine ⟨?_, by rw [besselJ_int_conj, Complex.norm_conj]⟩
  rw [besselJ_eq_complexBesselJ, besselJ_eq_complexBesselJ, Complex.besselJ_int_neg, norm_mul,
    norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

end Azurite.DLMF
