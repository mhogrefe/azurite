/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10LaplaceNeg

@[expose] public section

/-!
# DLMF §9.10(i): indefinite integrals and the Scorer functions

The Scorer functions are defined by DLMF 9.12.4–9.12.5,

  `Gi(z) = Bi(z) ∫_z^∞ Ai(t) dt + Ai(z) ∫_0^z Bi(t) dt`,
  `Hi(z) = Bi(z) ∫_{−∞}^z Ai(t) dt − Ai(z) ∫_{−∞}^z Bi(t) dt`,

where, `Ai` and `Bi` being entire, the integrals depend only on the endpoints:
`∫_z^∞ Ai = ∫_0^∞ Ai − ∫_0^z Ai = 1/3 − ∫_0^z Ai`, `∫_{−∞}^z Ai = 2/3 + ∫_0^z Ai`,
`∫_{−∞}^z Bi = ∫_0^z Bi` (9.10.11, 9.10.12). With these, 9.10.1–9.10.3 follow from the Wronskian
9.2.7.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `∫_z^∞ Ai(t) dt = 1/3 − ∫_0^z Ai(t) dt`. -/
noncomputable def airyAiTail (z : ℂ) : ℂ := 1 / 3 - airyAiPrim z

/-- `∫_{−∞}^z Ai(t) dt = 2/3 + ∫_0^z Ai(t) dt`. -/
noncomputable def airyAiHead (z : ℂ) : ℂ := 2 / 3 + airyAiPrim z

/-- **DLMF 9.12.4**: the Scorer function `Gi`. -/
noncomputable def scorerGi (z : ℂ) : ℂ := airyBi z * airyAiTail z + airyAi z * airyBiPrim z

/-- **DLMF 9.12.5**: the Scorer function `Hi`. -/
noncomputable def scorerHi (z : ℂ) : ℂ := airyBi z * airyAiHead z - airyAi z * airyBiPrim z

/-- `Gi′`. -/
noncomputable def scorerGiD (z : ℂ) : ℂ := airyBiD z * airyAiTail z + airyAiD z * airyBiPrim z

/-- `Hi′`. -/
noncomputable def scorerHiD (z : ℂ) : ℂ := airyBiD z * airyAiHead z - airyAiD z * airyBiPrim z

theorem hasDerivAt_scorerGi (z : ℂ) : HasDerivAt scorerGi (scorerGiD z) z := by
  have hT : HasDerivAt airyAiTail (-airyAi z) z := by
    have := (hasDerivAt_airyAiPrim z).const_sub (1 / 3 : ℂ); exact this
  have := ((hasDerivAt_airyBi z).mul hT).add ((hasDerivAt_airyAi z).mul (hasDerivAt_airyBiPrim z))
  refine this.congr_deriv ?_
  unfold scorerGiD; ring

theorem hasDerivAt_scorerHi (z : ℂ) : HasDerivAt scorerHi (scorerHiD z) z := by
  have hT : HasDerivAt airyAiHead (airyAi z) z := (hasDerivAt_airyAiPrim z).const_add _
  have := ((hasDerivAt_airyBi z).mul hT).sub ((hasDerivAt_airyAi z).mul (hasDerivAt_airyBiPrim z))
  refine this.congr_deriv ?_
  unfold scorerHiD; ring

theorem deriv_scorerGi (z : ℂ) : deriv scorerGi z = scorerGiD z := (hasDerivAt_scorerGi z).deriv
theorem deriv_scorerHi (z : ℂ) : deriv scorerHi z = scorerHiD z := (hasDerivAt_scorerHi z).deriv

theorem hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero

/-- **DLMF 9.10.1**: `∫_z^∞ Ai(t) dt = π(Ai(z) Gi′(z) − Ai′(z) Gi(z))`. -/
theorem dlmf_9_10_1 (z : ℂ) :
    airyAiTail z = π * (airyAi z * deriv scorerGi z - airyAiD z * scorerGi z) := by
  rw [deriv_scorerGi, scorerGiD, scorerGi]
  have hW := dlmf_9_2_7 z
  have := hpi_ne
  field_simp at hW
  linear_combination (-airyAiTail z) * hW

/-- **DLMF 9.10.2**: `∫_{−∞}^z Ai(t) dt = π(Ai(z) Hi′(z) − Ai′(z) Hi(z))`. -/
theorem dlmf_9_10_2 (z : ℂ) :
    airyAiHead z = π * (airyAi z * deriv scorerHi z - airyAiD z * scorerHi z) := by
  rw [deriv_scorerHi, scorerHiD, scorerHi]
  have hW := dlmf_9_2_7 z
  have := hpi_ne
  field_simp at hW
  linear_combination (-airyAiHead z) * hW

/-- **DLMF 9.10.3**: `∫_{−∞}^z Bi(t) dt = ∫_0^z Bi(t) dt = π(Bi′(z) Gi(z) − Bi(z) Gi′(z))
= π(Bi(z) Hi′(z) − Bi′(z) Hi(z))`. -/
theorem dlmf_9_10_3 (z : ℂ) :
    airyBiPrim z = π * (airyBiD z * scorerGi z - airyBi z * deriv scorerGi z) ∧
      airyBiPrim z = π * (airyBi z * deriv scorerHi z - airyBiD z * scorerHi z) := by
  rw [deriv_scorerGi, scorerGiD, scorerGi, deriv_scorerHi, scorerHiD, scorerHi]
  have hW := dlmf_9_2_7 z
  have := hpi_ne
  field_simp at hW
  constructor
  · linear_combination (-airyBiPrim z) * hW
  · linear_combination (-airyBiPrim z) * hW

/-! ### The real integrals -/

theorem integrableOn_airyAi_Ioi_zero : IntegrableOn Airy.Ai (Ioi 0) := by
  have h2 : IntegrableOn (fun t : ℝ => ((Airy.Ai t : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_laplace_airyAi 0 0).congr_fun (fun t _ => by simp) measurableSet_Ioi
  simpa using h2.re

/-- For real `x`, `airyAiTail x = ∫_x^∞ Ai(t) dt`, the integral in 9.10.1. -/
theorem airyAiTail_ofReal (x : ℝ) :
    airyAiTail x = ((∫ t in Ioi x, Airy.Ai t : ℝ) : ℂ) := by
  have h := intervalIntegral.integral_interval_add_Ioi'
    (continuous_airyAi_real.intervalIntegrable x 0) integrableOn_airyAi_Ioi_zero
  rw [dlmf_9_10_11_pos, intervalIntegral.integral_symm] at h
  rw [airyAiTail, airyAiPrim_ofReal, ← h]
  push_cast; ring

/-- For real `x`, `airyAiHead x = ∫_{−∞}^x Ai(t) dt` (improper), the integral in 9.10.2. -/
theorem tendsto_airyAiHead_ofReal (x : ℝ) :
    Tendsto (fun R : ℝ => ((∫ t in (-R)..x, Airy.Ai t : ℝ) : ℂ)) atTop (𝓝 (airyAiHead x)) := by
  have h := (continuous_ofReal.tendsto _).comp (dlmf_9_10_11_neg.add_const (∫ t in (0 : ℝ)..x, Airy.Ai t))
  rw [airyAiHead, airyAiPrim_ofReal]
  convert h using 1
  · funext R
    simp only [Function.comp]
    rw [intervalIntegral.integral_add_adjacent_intervals (continuous_airyAi_real.intervalIntegrable _ _)
      (continuous_airyAi_real.intervalIntegrable _ _)]
  · push_cast; rfl

/-- For real `x`, `airyBiPrim x = ∫_{−∞}^x Bi(t) dt` (improper), the integral in 9.10.3. -/
theorem tendsto_airyBiPrim_ofReal (x : ℝ) :
    Tendsto (fun R : ℝ => ((∫ t in (-R)..x, Airy.Bi t : ℝ) : ℂ)) atTop (𝓝 (airyBiPrim x)) := by
  have h := (continuous_ofReal.tendsto _).comp (dlmf_9_10_12.add_const (∫ t in (0 : ℝ)..x, Airy.Bi t))
  rw [airyBiPrim_ofReal]
  convert h using 1
  · funext R
    simp only [Function.comp]
    rw [intervalIntegral.integral_add_adjacent_intervals (continuous_airyBi_real.intervalIntegrable _ _)
      (continuous_airyBi_real.intervalIntegrable _ _)]
  · simp

end Azurite.DLMF
