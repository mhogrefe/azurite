/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeRes
public import Azurite.Texts.DLMF.Chapter9.Section9Real

@[expose] public section

/-!
# The Airy combination for the zeros of large order (DLMF 10.21.24)

`B_t(a) = Ai(−2^{1/3}a) cos πt − Bi(−2^{1/3}a) sin πt` (`zB`) satisfies `B″ = −2aB`
(`hasDerivAt_zB`, `hasDerivAt_zBD`) and, for real `a`, `B_t(a) = M(z) sin(θ(z) − πt)`,
`z = −2^{1/3}a` (`zB_ofReal`). Its zero `α = α(t)` is fixed by **10.21.24** `θ(−2^{1/3}α) = πt`
(`besselZeroAlpha`, `dlmf_10_21_24`; `θ` decreases from `∞` to `0`, `tendsto_airyTheta_atTop`),
and there `B′_t(α) = 2^{1/3}/(πM(−2^{1/3}α)) > 0` by the Wronskian (`zBD_besselZeroAlpha`).
For `t = m`, `m − ½` the argument is the Airy zero: `α = −2^{−1/3}a_m`, `−2^{−1/3}b_m`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### The phase `θ` on `[0, ∞)` -/

theorem tendsto_airyTheta_atTop : Tendsto airyTheta atTop (𝓝 0) := by
  have hb0 := airyBi_zero_pos
  have hc2 := Airy.c₂_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hup : Tendsto (fun x : ℝ => π / 2 * Airy.c₁ / (Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x))
      atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun x => (airyTheta_pos x).le) ?_ hup
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hθ6 : airyTheta x ≤ π / 6 := by
    have := airyTheta_strictAnti.antitone hx; rwa [airyTheta_zero] at this
  have hθ0 := airyTheta_pos x
  have hM := airyM_pos x
  have hBi := airyBi_ge hx
  have hBiM := (airyM_envelope x).2
  have hAi := airyAi_le_c₁ hx
  have hsin : 2 / π * airyTheta x ≤ Real.sin (airyTheta x) :=
    Real.mul_le_sin hθ0.le (by linarith [Real.pi_pos])
  have h1 : Real.sin (airyTheta x) = Airy.Ai x / airyM x := by
    rw [dlmf_9_8_1 x]; field_simp
  have hBpos : 0 < Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x := by positivity
  have hBiM' : Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x ≤ airyM x :=
    hBi.trans ((le_abs_self _).trans hBiM)
  rw [h1] at hsin
  have hAi0 : 0 ≤ Airy.Ai x := (airyAi_pos_of_nonneg hx).le
  have h2 : Airy.Ai x / airyM x ≤ Airy.c₁ / (Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x) :=
    div_le_div₀ (hAi0.trans hAi) hAi hBpos hBiM'
  have h3 : airyTheta x ≤ π / 2 * (Airy.Ai x / airyM x) := by
    have := mul_le_mul_of_nonneg_left hsin (show 0 ≤ π / 2 by positivity)
    rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at this
  calc airyTheta x ≤ π / 2 * (Airy.Ai x / airyM x) := h3
    _ ≤ π / 2 * (Airy.c₁ / (Airy.Bi 0 + Real.sqrt 3 * Airy.c₂ * x)) := by gcongr
    _ = _ := by ring

theorem exists_airyTheta_eq {s : ℝ} (hs : 0 < s) : ∃ x, airyTheta x = s := by
  obtain ⟨a, -, ha⟩ := exists_airyTheta_ge s
  obtain ⟨b, hb⟩ := ((tendsto_airyTheta_atTop.eventually (eventually_lt_nhds hs)).and
    (eventually_ge_atTop a)).exists
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc' hb.2 continuous_airyTheta.continuousOn
    ⟨hb.1.le, ha⟩
  exact ⟨x, hx⟩

/-! ### `α(t)`: DLMF 10.21.24 -/

/-- `α(t)`: `θ(−2^{1/3}α) = πt` (`t > 0`; `0` otherwise). -/
noncomputable def besselZeroAlpha (t : ℝ) : ℝ :=
  if h : 0 < t then -Classical.choose (exists_airyTheta_eq (mul_pos Real.pi_pos h)) / cbrt2 else 0

/-- **DLMF 10.21.24**: `θ(−2^{1/3}α) = πt`. -/
theorem dlmf_10_21_24 {t : ℝ} (ht : 0 < t) : airyTheta (-(cbrt2 * besselZeroAlpha t)) = π * t := by
  simp only [besselZeroAlpha, ht, ↓reduceDIte]
  rw [mul_div_cancel₀ _ cbrt2_pos.ne', neg_neg]
  exact Classical.choose_spec (exists_airyTheta_eq (mul_pos Real.pi_pos ht))

theorem besselZeroAlpha_eq_iff {t : ℝ} (ht : 0 < t) (α : ℝ) :
    besselZeroAlpha t = α ↔ airyTheta (-(cbrt2 * α)) = π * t := by
  constructor
  · rintro rfl; exact dlmf_10_21_24 ht
  · intro h
    have := airyTheta_strictAnti.injective ((dlmf_10_21_24 ht).trans h.symm)
    have hc := cbrt2_pos
    have : cbrt2 * besselZeroAlpha t = cbrt2 * α := by linarith
    exact mul_left_cancel₀ hc.ne' this

/-- For `j_{ν,m}`: `α = −2^{−1/3}a_m`. -/
theorem besselZeroAlpha_nat {m : ℕ} (hm : 1 ≤ m) : besselZeroAlpha m = -airyZeroA m / cbrt2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [besselZeroAlpha_eq_iff hm', mul_div_cancel₀ _ cbrt2_pos.ne', neg_neg,
    (airyZeroA_spec hm).2, mul_comm]

/-- For `y_{ν,m}`: `α = −2^{−1/3}b_m`. -/
theorem besselZeroAlpha_half {m : ℕ} (hm : 1 ≤ m) :
    besselZeroAlpha (m - 1 / 2) = -airyZeroB m / cbrt2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [besselZeroAlpha_eq_iff (by linarith), mul_div_cancel₀ _ cbrt2_pos.ne', neg_neg,
    (airyZeroB_spec hm).2, mul_comm]

/-! ### `B_t` -/

/-- `B_t(a) = Ai(−2^{1/3}a) cos πt − Bi(−2^{1/3}a) sin πt`. -/
noncomputable def zB (t a : ℝ) : ℂ :=
  airyAi (-(cbrt2 * (a : ℂ))) * Real.cos (π * t) - airyBi (-(cbrt2 * (a : ℂ))) * Real.sin (π * t)

/-- `B′_t(a)`. -/
noncomputable def zBD (t a : ℝ) : ℂ :=
  -cbrt2 * (airyAiD (-(cbrt2 * (a : ℂ))) * Real.cos (π * t) -
    airyBiD (-(cbrt2 * (a : ℂ))) * Real.sin (π * t))

theorem hasDerivAt_neg_cbrt2_mul (a : ℝ) :
    HasDerivAt (fun w : ℂ => -(cbrt2 * w)) (-cbrt2) (a : ℂ) := by
  have h := ((hasDerivAt_id (a : ℂ)).const_mul (cbrt2 : ℂ)).neg
  rw [mul_one] at h
  exact h

theorem hasDerivAt_zB (t a : ℝ) : HasDerivAt (zB t) (zBD t a) a := by
  have hA := ((hasDerivAt_airyAi _).comp (a : ℂ) (hasDerivAt_neg_cbrt2_mul a)).mul_const
    ((Real.cos (π * t) : ℝ) : ℂ)
  have hB := ((hasDerivAt_airyBi _).comp (a : ℂ) (hasDerivAt_neg_cbrt2_mul a)).mul_const
    ((Real.sin (π * t) : ℝ) : ℂ)
  have h := (hA.sub hB).comp_ofReal
  refine h.congr_deriv ?_
  simp only [zBD]; ring

theorem hasDerivAt_zBD (t a : ℝ) : HasDerivAt (zBD t) (-2 * a * zB t a) a := by
  have hA := ((hasDerivAt_airyAiD _).comp (a : ℂ) (hasDerivAt_neg_cbrt2_mul a)).mul_const
    ((Real.cos (π * t) : ℝ) : ℂ)
  have hB := ((hasDerivAt_airyBiD _).comp (a : ℂ) (hasDerivAt_neg_cbrt2_mul a)).mul_const
    ((Real.sin (π * t) : ℝ) : ℂ)
  have h := ((hA.sub hB).const_mul (-(cbrt2 : ℂ))).comp_ofReal
  refine h.congr_deriv ?_
  have hc : (cbrt2 : ℂ) ^ 3 = 2 := by exact_mod_cast cbrt2_cube
  simp only [zB]
  linear_combination (-(a : ℂ) * (airyAi (-(cbrt2 * (a : ℂ))) * Real.cos (π * t) -
    airyBi (-(cbrt2 * (a : ℂ))) * Real.sin (π * t))) * hc

theorem neg_cbrt2_mul_ofReal (a : ℝ) : -((cbrt2 : ℂ) * (a : ℂ)) = ((-(cbrt2 * a) : ℝ) : ℂ) := by
  push_cast; ring

/-- `B_t(a) = M(z) sin(θ(z) − πt)`, `z = −2^{1/3}a`. -/
theorem zB_ofReal (t a : ℝ) :
    zB t a = ((airyM (-(cbrt2 * a)) * Real.sin (airyTheta (-(cbrt2 * a)) - π * t) : ℝ) : ℂ) := by
  rw [zB, neg_cbrt2_mul_ofReal, airyAi_ofReal, airyBi_ofReal, dlmf_9_8_1, dlmf_9_8_2,
    Real.sin_sub]
  push_cast; ring

theorem zBD_ofReal (t a : ℝ) :
    zBD t a = ((-cbrt2 * (Airy.AiD (-(cbrt2 * a)) * Real.cos (π * t) -
      Airy.BiD (-(cbrt2 * a)) * Real.sin (π * t)) : ℝ) : ℂ) := by
  rw [zBD, neg_cbrt2_mul_ofReal, airyAiD_ofReal, airyBiD_ofReal]
  push_cast; ring

theorem zB_besselZeroAlpha {t : ℝ} (ht : 0 < t) : zB t (besselZeroAlpha t) = 0 := by
  rw [zB_ofReal, dlmf_10_21_24 ht, sub_self, Real.sin_zero, mul_zero, ofReal_zero]

/-- **`B′_t(α) = 2^{1/3}/(πM(−2^{1/3}α))`** (Wronskian `Ai Bi′ − Ai′ Bi = 1/π`). -/
theorem zBD_besselZeroAlpha {t : ℝ} (ht : 0 < t) :
    zBD t (besselZeroAlpha t) =
      ((cbrt2 / (π * airyM (-(cbrt2 * besselZeroAlpha t))) : ℝ) : ℂ) := by
  rw [zBD_ofReal]
  congr 1
  set z := -(cbrt2 * besselZeroAlpha t)
  have hA := dlmf_9_8_1 z
  have hB := dlmf_9_8_2 z
  rw [dlmf_10_21_24 ht] at hA hB
  have hW := airy_wronskian_real z
  have hM := airyM_pos z
  rw [hA, hB] at hW
  have hW' : π * (airyM z * Real.sin (π * t) * Airy.BiD z - Airy.AiD z * (airyM z * Real.cos (π * t))) = 1 := by
    rw [hW]; field_simp
  have hX : π * airyM z * (Airy.AiD z * Real.cos (π * t) - Airy.BiD z * Real.sin (π * t)) = -1 := by
    linear_combination -hW'
  rw [eq_div_iff (by positivity)]
  linear_combination (-cbrt2) * hX

theorem zBD_besselZeroAlpha_pos (t : ℝ) :
    0 < cbrt2 / (π * airyM (-(cbrt2 * besselZeroAlpha t))) :=
  div_pos cbrt2_pos (mul_pos Real.pi_pos (airyM_pos _))

/-- `|B_t|, |B′_t| ≤ L` on `[−A, A]`, uniformly in `t`. -/
theorem zB_bound (A : ℝ) : ∃ L : ℝ, ∀ t x : ℝ, |x| ≤ A → ‖zB t x‖ ≤ L ∧ ‖zBD t x‖ ≤ L := by
  have hc : Continuous fun x : ℝ => -(cbrt2 * x) := by fun_prop
  obtain ⟨K₁, h₁⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    ((continuous_airyAi_real.comp hc).abs.add (continuous_airyBi_real.comp hc).abs).continuousOn
  obtain ⟨K₂, h₂⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    ((continuous_airyAiD_real.comp hc).abs.add (continuous_airyBiD_real.comp hc).abs).continuousOn
  refine ⟨max K₁ (cbrt2 * K₂), fun t x hx => ?_⟩
  have hx' : x ∈ Icc (-A) A := abs_le.1 hx
  have e1 := h₁ x hx'
  have e2 := h₂ x hx'
  simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs] at e1 e2
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at e1 e2
  have hcos := Real.abs_cos_le_one (π * t)
  have hsin := Real.abs_sin_le_one (π * t)
  have hz := neg_cbrt2_mul_ofReal x
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    rw [zB, hz, airyAi_ofReal, airyBi_ofReal]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg (Airy.Ai (-(cbrt2 * x))), abs_nonneg (Airy.Bi (-(cbrt2 * x))),
      abs_nonneg (Real.cos (π * t)), abs_nonneg (Real.sin (π * t))]
  · refine le_trans ?_ (le_max_right _ _)
    rw [zBD, hz, airyAiD_ofReal, airyBiD_ofReal, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos cbrt2_pos]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) cbrt2_pos.le
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg (Airy.AiD (-(cbrt2 * x))), abs_nonneg (Airy.BiD (-(cbrt2 * x))),
      abs_nonneg (Real.cos (π * t)), abs_nonneg (Real.sin (π * t))]

end Azurite.DLMF
