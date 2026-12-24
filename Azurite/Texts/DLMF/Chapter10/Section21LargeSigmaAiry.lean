/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeAiry
public import Azurite.Texts.DLMF.Chapter10.Section21LargeSigmaCoeff

@[expose] public section

/-!
# `α′(t)` for the zeros of `𝒞′_ν` of large order (DLMF 10.21.29)

`α′ = α′(t)` is fixed by **10.21.29** `ϕ(−2^{1/3}α′) = πt` on the branch `−2^{1/3}α′ ≤ 0`, where
`ϕ` decreases from `∞` to `ϕ(0) = −π/6` (`besselZeroAlphaD`, `t ≥ 0`, so `α′ > 0`). There
`B′_t(α′) = 0` and, by the Wronskian, `B_t(α′) = 1/(πN(−2^{1/3}α′))` (`zB_besselZeroAlphaD`). For
`t = m − 1` and `t = m − ½`: `α′ = −2^{−1/3}a′_m`, `−2^{−1/3}b′_m`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `α′(t) = −2^{−1/3} ϕ⁻¹(πt)` on the branch `(−∞, 0]` (`t ≥ 0`). -/
noncomputable def besselZeroAlphaD (t : ℝ) : ℝ := -invIic airyPhi (π * t) / cbrt2

theorem airyPhi_zero_lt {t : ℝ} (ht : 0 ≤ t) : airyPhi 0 < π * t := by
  rw [airyPhi_zero]; have := mul_nonneg Real.pi_pos.le ht; linarith [Real.pi_pos]

/-- **DLMF 10.21.29**: `ϕ(−2^{1/3}α′) = πt`. -/
theorem dlmf_10_21_29 {t : ℝ} (ht : 0 ≤ t) :
    airyPhi (-(cbrt2 * besselZeroAlphaD t)) = π * t := by
  rw [besselZeroAlphaD, mul_div_cancel₀ _ cbrt2_pos.ne', neg_neg]
  exact (invIic_spec continuous_airyPhi exists_airyPhi_ge (airyPhi_zero_lt ht).le).2

theorem besselZeroAlphaD_pos {t : ℝ} (ht : 0 ≤ t) : 0 < besselZeroAlphaD t := by
  have := invIic_neg continuous_airyPhi exists_airyPhi_ge (airyPhi_zero_lt ht)
  exact div_pos (by linarith) cbrt2_pos

/-- For `j′_{ν,m}` (`t = m − 1`): `α′ = −2^{−1/3}a′_m`. -/
theorem besselZeroAlphaD_nat (m : ℕ) : besselZeroAlphaD (m - 1) = -airyZeroAD m / cbrt2 := by
  rw [besselZeroAlphaD, airyZeroAD, mul_comm]

/-- For `y′_{ν,m}` (`t = m − ½`): `α′ = −2^{−1/3}b′_m`. -/
theorem besselZeroAlphaD_half (m : ℕ) :
    besselZeroAlphaD (m - 1 / 2) = -airyZeroBD m / cbrt2 := by
  rw [besselZeroAlphaD, airyZeroBD, mul_comm]

theorem zBD_ofReal_phi (t a : ℝ) :
    zBD t a = ((-cbrt2 * (airyN (-(cbrt2 * a)) * Real.sin (airyPhi (-(cbrt2 * a)) - π * t)) : ℝ) : ℂ) := by
  rw [zBD_ofReal, dlmf_9_8_5, dlmf_9_8_6, Real.sin_sub]
  congr 1; ring

theorem zBD_besselZeroAlphaD {t : ℝ} (ht : 0 ≤ t) : zBD t (besselZeroAlphaD t) = 0 := by
  rw [zBD_ofReal_phi, dlmf_10_21_29 ht, sub_self, Real.sin_zero, mul_zero, mul_zero, ofReal_zero]

/-- **`B_t(α′) = 1/(πN(−2^{1/3}α′))`** (Wronskian). -/
theorem zB_besselZeroAlphaD {t : ℝ} (ht : 0 ≤ t) :
    zB t (besselZeroAlphaD t) = ((1 / (π * airyN (-(cbrt2 * besselZeroAlphaD t))) : ℝ) : ℂ) := by
  rw [zB_ofReal]
  congr 1
  set z := -(cbrt2 * besselZeroAlphaD t)
  have hA := dlmf_9_8_5 z
  have hB := dlmf_9_8_6 z
  rw [dlmf_10_21_29 ht] at hA hB
  have hW := airy_wronskian_real z
  rw [hA, hB] at hW
  have hN := airyN_pos z
  have hA1 := dlmf_9_8_1 z
  have hB1 := dlmf_9_8_2 z
  have hW' : π * (Airy.Ai z * (airyN z * Real.cos (π * t)) -
      airyN z * Real.sin (π * t) * Airy.Bi z) = 1 := by rw [hW]; field_simp
  rw [Real.sin_sub, eq_div_iff (by positivity)]
  linear_combination hW' - (π * airyN z * Real.cos (π * t)) * hA1 +
    (π * airyN z * Real.sin (π * t)) * hB1

end Azurite.DLMF
