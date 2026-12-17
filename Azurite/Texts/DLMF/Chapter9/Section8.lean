/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section3
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# DLMF §9.8(i)–(ii): modulus and phase

DLMF works with real `x ≤ 0`; every identity below holds for all real `x`.

* `M`, `N` (9.8.3, 9.8.7) are `airyM`, `airyN` of `Section3.lean`.
* `θ`, `ϕ` (9.8.4, 9.8.8) are the continuous branches of `arctan(Ai/Bi)`, `arctan(Ai′/Bi′)`
  fixed by `θ(0) = −ϕ(0) = π/6`. We define them by integrating 9.8.14,
  `θ(x) = π/6 − π⁻¹ ∫_0^x M⁻²`, `ϕ(x) = −π/6 + π⁻¹ ∫_0^x t N⁻²` (`airyTheta`, `airyPhi`), and
  prove 9.8.1–9.8.2, 9.8.5–9.8.6 (`(Ai/M, Bi/M)` turns with angular speed `θ′`), the `arctan`
  forms 9.8.4, 9.8.8, and that any continuous branch on `x ≤ 0` with the same value at `0` is
  this one (`airyTheta_unique`, `airyPhi_unique`).
* **9.8.13**–**9.8.19** (`dlmf_9_8_13`–`dlmf_9_8_19`): consequences of the Wronskian 9.2.7 and
  Lagrange's identity `(a² + b²)(c² + d²) = (ac + bd)² + (ad − bc)²`.

9.8.9–9.8.12 (Bessel functions of order `1/3`, `2/3`) are deferred with §9.6.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Basic facts -/

theorem continuous_airyAi_real : Continuous Airy.Ai :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Ai x).continuousAt

theorem continuous_airyBi_real : Continuous Airy.Bi :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Bi x).continuousAt

theorem continuous_airyAiD_real : Continuous Airy.AiD :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_AiD x).continuousAt

theorem continuous_airyBiD_real : Continuous Airy.BiD :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_BiD x).continuousAt

theorem airyM_sq (x : ℝ) : airyM x ^ 2 = Airy.Ai x ^ 2 + Airy.Bi x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem airyN_sq (x : ℝ) : airyN x ^ 2 = Airy.AiD x ^ 2 + Airy.BiD x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem airy_sum_sq_pos (x : ℝ) : 0 < Airy.Ai x ^ 2 + Airy.Bi x ^ 2 := by
  rw [← airyM_sq]; exact pow_pos (airyM_pos x) 2

theorem airy_sum_sqD_pos (x : ℝ) : 0 < Airy.AiD x ^ 2 + Airy.BiD x ^ 2 := by
  rw [← airyN_sq]; exact pow_pos (airyN_pos x) 2

/-- Lagrange's identity with the Wronskian: `M² N² = (Ai Ai′ + Bi Bi′)² + π⁻²`. -/
theorem airy_lagrange (x : ℝ) :
    airyM x ^ 2 * airyN x ^ 2 =
      (Airy.Ai x * Airy.AiD x + Airy.Bi x * Airy.BiD x) ^ 2 + 1 / π ^ 2 := by
  rw [airyM_sq, airyN_sq]
  have hW := Airy.wronskian_Ai_Bi x
  have : (1 : ℝ) / π ^ 2 = (1 / π) ^ 2 := by ring
  rw [this, ← hW]; ring

theorem continuous_airyM : Continuous airyM := by
  unfold airyM
  have := continuous_airyAi_real; have := continuous_airyBi_real
  fun_prop

theorem continuous_airyN : Continuous airyN := by
  unfold airyN
  have := continuous_airyAiD_real; have := continuous_airyBiD_real
  fun_prop

/-- `M′ = (Ai Ai′ + Bi Bi′)/M`. -/
theorem hasDerivAt_airyM (x : ℝ) :
    HasDerivAt airyM ((Airy.Ai x * Airy.AiD x + Airy.Bi x * Airy.BiD x) / airyM x) x := by
  have h := HasDerivAt.sqrt (f := fun y => Airy.Ai y ^ 2 + Airy.Bi y ^ 2)
    (((Airy.hasDerivAt_Ai x).pow 2).add ((Airy.hasDerivAt_Bi x).pow 2)) (airy_sum_sq_pos x).ne'
  have hM : airyM = fun y => Real.sqrt (Airy.Ai y ^ 2 + Airy.Bi y ^ 2) := rfl
  rw [hM]
  convert h using 1
  rw [← hM, show Real.sqrt (Airy.Ai x ^ 2 + Airy.Bi x ^ 2) = airyM x from rfl]
  have := (airyM_pos x).ne'
  field_simp
  push_cast
  ring

/-- `N′ = x(Ai Ai′ + Bi Bi′)/N`. -/
theorem hasDerivAt_airyN (x : ℝ) :
    HasDerivAt airyN (x * (Airy.Ai x * Airy.AiD x + Airy.Bi x * Airy.BiD x) / airyN x) x := by
  have h := HasDerivAt.sqrt (f := fun y => Airy.AiD y ^ 2 + Airy.BiD y ^ 2)
    (((Airy.hasDerivAt_AiD x).pow 2).add ((Airy.hasDerivAt_BiD x).pow 2)) (airy_sum_sqD_pos x).ne'
  have hN : airyN = fun y => Real.sqrt (Airy.AiD y ^ 2 + Airy.BiD y ^ 2) := rfl
  rw [hN]
  convert h using 1
  rw [← hN, show Real.sqrt (Airy.AiD x ^ 2 + Airy.BiD x ^ 2) = airyN x from rfl]
  have := (airyN_pos x).ne'
  field_simp
  push_cast
  ring

/-! ### The phases -/

/-- **DLMF 9.8.4**: `θ(x)`, the continuous branch of `arctan(Ai(x)/Bi(x))` with `θ(0) = π/6`,
written as `π/6 − π⁻¹ ∫_0^x M⁻²` (9.8.14). -/
noncomputable def airyTheta (x : ℝ) : ℝ := π / 6 - 1 / π * ∫ t in (0 : ℝ)..x, (airyM t ^ 2)⁻¹

/-- **DLMF 9.8.8**: `ϕ(x)`, the continuous branch of `arctan(Ai′(x)/Bi′(x))` with
`ϕ(0) = −π/6`, written as `−π/6 + π⁻¹ ∫_0^x t N⁻²` (9.8.14). -/
noncomputable def airyPhi (x : ℝ) : ℝ := -(π / 6) + 1 / π * ∫ t in (0 : ℝ)..x, t / airyN t ^ 2

theorem continuous_airyM_sq_inv : Continuous fun t => (airyM t ^ 2)⁻¹ :=
  (continuous_airyM.pow 2).inv₀ fun t => (pow_pos (airyM_pos t) 2).ne'

theorem continuous_airyN_div : Continuous fun t => t / airyN t ^ 2 :=
  continuous_id.div (continuous_airyN.pow 2) fun t => (pow_pos (airyN_pos t) 2).ne'

/-- `θ′ = −1/(πM²)`. -/
theorem hasDerivAt_airyTheta (x : ℝ) : HasDerivAt airyTheta (-1 / (π * airyM x ^ 2)) x := by
  have h := (continuous_airyM_sq_inv.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 := (h.const_mul (1 / π)).const_sub (π / 6)
  rw [show airyTheta = fun x => π / 6 - 1 / π * ∫ t in (0 : ℝ)..x, (airyM t ^ 2)⁻¹ from rfl]
  convert h2 using 1
  have := Real.pi_pos.ne'
  have := (airyM_pos x).ne'
  field_simp

/-- `ϕ′ = x/(πN²)`. -/
theorem hasDerivAt_airyPhi (x : ℝ) : HasDerivAt airyPhi (x / (π * airyN x ^ 2)) x := by
  have h := (continuous_airyN_div.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 := (h.const_mul (1 / π)).const_add (-(π / 6))
  rw [show airyPhi = fun x => -(π / 6) + 1 / π * ∫ t in (0 : ℝ)..x, t / airyN t ^ 2 from rfl]
  convert h2 using 1
  have := Real.pi_pos.ne'
  have := (airyN_pos x).ne'
  field_simp

theorem continuous_airyTheta : Continuous airyTheta :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyTheta x).continuousAt

theorem continuous_airyPhi : Continuous airyPhi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyPhi x).continuousAt

theorem airyTheta_zero : airyTheta 0 = π / 6 := by simp [airyTheta]

theorem airyPhi_zero : airyPhi 0 = -(π / 6) := by simp [airyPhi]

/-- A unit vector `(u, v)` turning with angular speed `θ′`, starting at `(sin θ, cos θ)`, is
`(sin θ, cos θ)`. -/
theorem eq_sin_cos_of_rotation {u v θ θ' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (v x * θ' x) x)
    (hv : ∀ x, HasDerivAt v (-(u x * θ' x)) x) (hθ : ∀ x, HasDerivAt θ (θ' x) x)
    (h0 : u 0 = Real.sin (θ 0) ∧ v 0 = Real.cos (θ 0)) (x : ℝ) :
    u x = Real.sin (θ x) ∧ v x = Real.cos (θ x) := by
  set E : ℝ → ℝ := fun y => (u y - Real.sin (θ y)) ^ 2 + (v y - Real.cos (θ y)) ^ 2 with hE
  have hd : ∀ y, HasDerivAt E 0 y := fun y => by
    have h := (((hu y).sub ((hθ y).sin)).pow 2).add (((hv y).sub ((hθ y).cos)).pow 2)
    convert h using 1
    simp only [Pi.sub_apply]; push_cast; ring
  have hc : E x = E 0 := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  have hE0 : E 0 = 0 := by simp [hE, h0.1, h0.2]
  rw [hE0] at hc
  simp only [hE] at hc
  constructor <;> nlinarith [sq_nonneg (u x - Real.sin (θ x)), sq_nonneg (v x - Real.cos (θ x))]

theorem airyM_zero : airyM 0 = 2 * Airy.c₁ := by
  rw [airyM, Airy.Ai_zero,
    Airy.Bi_zero]
  rw [show Airy.c₁ ^ 2 + (Real.sqrt 3 * Airy.c₁) ^ 2 = (2 * Airy.c₁) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring]
  exact Real.sqrt_sq (by linarith [Airy.c₁_pos])

theorem airyN_zero : airyN 0 = 2 * Airy.c₂ := by
  rw [airyN, Airy.AiD_zero,
    Airy.BiD_zero]
  rw [show (-Airy.c₂) ^ 2 + (Real.sqrt 3 * Airy.c₂) ^ 2 = (2 * Airy.c₂) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring]
  exact Real.sqrt_sq (by linarith [Airy.c₂_pos])

/-- **DLMF 9.8.1**, **9.8.2**: `Ai(x) = M(x) sin θ(x)`, `Bi(x) = M(x) cos θ(x)`. -/
theorem dlmf_9_8_1_2 (x : ℝ) :
    Airy.Ai x = airyM x * Real.sin (airyTheta x) ∧
      Airy.Bi x = airyM x * Real.cos (airyTheta x) := by
  have key := eq_sin_cos_of_rotation (u := fun y => Airy.Ai y / airyM y)
    (v := fun y => Airy.Bi y / airyM y) (θ' := fun y => -1 / (π * airyM y ^ 2))
    (fun y => by
      have h := (Airy.hasDerivAt_Ai y).div (hasDerivAt_airyM y) (airyM_pos y).ne'
      convert h using 1
      have hW := Airy.wronskian_Ai_Bi y
      have hM := airyM_sq y
      have := (airyM_pos y).ne'
      have := Real.pi_pos.ne'
      field_simp
      rw [hM] at *
      field_simp at hW
      linear_combination (Airy.Bi y) * hW)
    (fun y => by
      have h := (Airy.hasDerivAt_Bi y).div (hasDerivAt_airyM y) (airyM_pos y).ne'
      convert h using 1
      have hW := Airy.wronskian_Ai_Bi y
      have hM := airyM_sq y
      have := (airyM_pos y).ne'
      have := Real.pi_pos.ne'
      field_simp
      rw [hM] at *
      field_simp at hW
      linear_combination (-(Airy.Ai y)) * hW)
    hasDerivAt_airyTheta
    (by
      rw [airyTheta_zero, airyM_zero, Real.sin_pi_div_six, Real.cos_pi_div_six,
        Airy.Ai_zero,
        Airy.Bi_zero]
      have := Airy.c₁_pos.ne'
      constructor <;> field_simp)
    x
  have hM := (airyM_pos x).ne'
  constructor
  · rw [← key.1]; field_simp
  · rw [← key.2]; field_simp

/-- **DLMF 9.8.5**, **9.8.6**: `Ai′(x) = N(x) sin ϕ(x)`, `Bi′(x) = N(x) cos ϕ(x)`. -/
theorem dlmf_9_8_5_6 (x : ℝ) :
    Airy.AiD x = airyN x * Real.sin (airyPhi x) ∧
      Airy.BiD x = airyN x * Real.cos (airyPhi x) := by
  have key := eq_sin_cos_of_rotation (u := fun y => Airy.AiD y / airyN y)
    (v := fun y => Airy.BiD y / airyN y) (θ' := fun y => y / (π * airyN y ^ 2))
    (fun y => by
      have h := (Airy.hasDerivAt_AiD y).div (hasDerivAt_airyN y) (airyN_pos y).ne'
      convert h using 1
      have hW := Airy.wronskian_Ai_Bi y
      have hN := airyN_sq y
      have := (airyN_pos y).ne'
      have := Real.pi_pos.ne'
      field_simp
      rw [hN] at *
      field_simp at hW
      linear_combination (-(y * Airy.BiD y)) * hW)
    (fun y => by
      have h := (Airy.hasDerivAt_BiD y).div (hasDerivAt_airyN y) (airyN_pos y).ne'
      convert h using 1
      have hW := Airy.wronskian_Ai_Bi y
      have hN := airyN_sq y
      have := (airyN_pos y).ne'
      have := Real.pi_pos.ne'
      field_simp
      rw [hN] at *
      field_simp at hW
      linear_combination (y * Airy.AiD y) * hW)
    hasDerivAt_airyPhi
    (by
      rw [airyPhi_zero, airyN_zero, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_six,
        Real.cos_pi_div_six,
        Airy.AiD_zero,
        Airy.BiD_zero]
      have := Airy.c₂_pos.ne'
      constructor <;> field_simp)
    x
  have hN := (airyN_pos x).ne'
  constructor
  · rw [← key.1]; field_simp
  · rw [← key.2]; field_simp

theorem dlmf_9_8_1 (x : ℝ) : Airy.Ai x = airyM x * Real.sin (airyTheta x) := (dlmf_9_8_1_2 x).1

theorem dlmf_9_8_2 (x : ℝ) : Airy.Bi x = airyM x * Real.cos (airyTheta x) := (dlmf_9_8_1_2 x).2

theorem dlmf_9_8_5 (x : ℝ) : Airy.AiD x = airyN x * Real.sin (airyPhi x) := (dlmf_9_8_5_6 x).1

theorem dlmf_9_8_6 (x : ℝ) : Airy.BiD x = airyN x * Real.cos (airyPhi x) := (dlmf_9_8_5_6 x).2

/-- **DLMF 9.8.3**: `M(x) = (Ai²(x) + Bi²(x))^{1/2}` (the definition of `airyM`). -/
theorem dlmf_9_8_3 (x : ℝ) : airyM x = Real.sqrt (Airy.Ai x ^ 2 + Airy.Bi x ^ 2) := rfl

/-- **DLMF 9.8.7**: `N(x) = (Ai′²(x) + Bi′²(x))^{1/2}` (the definition of `airyN`). -/
theorem dlmf_9_8_7 (x : ℝ) : airyN x = Real.sqrt (Airy.AiD x ^ 2 + Airy.BiD x ^ 2) := rfl

/-- **DLMF 9.8.4**: `tan θ(x) = Ai(x)/Bi(x)`, `θ` continuous, `θ(0) = π/6`. -/
theorem dlmf_9_8_4 :
    (∀ x, Real.tan (airyTheta x) = Airy.Ai x / Airy.Bi x) ∧ Continuous airyTheta ∧
      airyTheta 0 = π / 6 := by
  refine ⟨fun x => ?_, continuous_airyTheta, airyTheta_zero⟩
  rw [Real.tan_eq_sin_div_cos, dlmf_9_8_1, dlmf_9_8_2,
    mul_div_mul_left _ _ (airyM_pos x).ne']

/-- **DLMF 9.8.8**: `tan ϕ(x) = Ai′(x)/Bi′(x)`, `ϕ` continuous, `ϕ(0) = −π/6`. -/
theorem dlmf_9_8_8 :
    (∀ x, Real.tan (airyPhi x) = Airy.AiD x / Airy.BiD x) ∧ Continuous airyPhi ∧
      airyPhi 0 = -(π / 6) := by
  refine ⟨fun x => ?_, continuous_airyPhi, airyPhi_zero⟩
  rw [Real.tan_eq_sin_div_cos, dlmf_9_8_5, dlmf_9_8_6,
    mul_div_mul_left _ _ (airyN_pos x).ne']

/-- Two continuous angles on `x ≤ 0` with the same sine and cosine everywhere that agree at `0`
agree everywhere. -/
theorem eq_of_sin_cos_eq_Iic {α β : ℝ → ℝ} (hα : ContinuousOn α (Iic 0))
    (hβ : ContinuousOn β (Iic 0))
    (hs : ∀ x ≤ 0, Real.sin (α x) = Real.sin (β x)) (hc : ∀ x ≤ 0, Real.cos (α x) = Real.cos (β x))
    (h0 : α 0 = β 0) {x : ℝ} (hx : x ≤ 0) : α x = β x := by
  -- `cos (α − β) = 1` everywhere, so `α − β` never takes the value `±π`
  have hcos : ∀ y ≤ 0, Real.cos (α y - β y) = 1 := fun y hy => by
    rw [Real.cos_sub, hs y hy, hc y hy]
    nlinarith [Real.sin_sq_add_cos_sq (β y)]
  by_contra hne
  have hd : ContinuousOn (fun y => α y - β y) (Icc x 0) :=
    (hα.mono Icc_subset_Iic_self).sub (hβ.mono Icc_subset_Iic_self)
  -- `α x − β x ∈ 2πℤ \ {0}`, so `|α x − β x| ≥ 2π`
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (α x - β x)).1 (hcos x hx)
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne; linarith [show (0 : ℝ) = α x - β x by simpa using hk]
  have hxy : x ≤ 0 := hx
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · -- the difference goes from `2πk ≤ −2π` to `0`, so it passes `−π`
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hmem : -π ∈ Icc (α x - β x) (α 0 - β 0) := by
      rw [h0, sub_self, ← hk]; constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hxy hd hmem
    have := hcos y hy.2
    simp only at hyv
    rw [hyv, Real.cos_neg, Real.cos_pi] at this
    norm_num at this
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    have hmem : π ∈ Icc (α 0 - β 0) (α x - β x) := by
      rw [h0, sub_self, ← hk]; constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc' hxy hd hmem
    have := hcos y hy.2
    simp only at hyv
    rw [hyv, Real.cos_pi] at this
    norm_num at this

/-- The branch of 9.8.4 is unique: a continuous `ψ` on `x ≤ 0` with `Ai = M sin ψ`,
`Bi = M cos ψ` and `ψ(0) = π/6` is `θ`. -/
theorem airyTheta_unique {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Iic 0))
    (hA : ∀ x ≤ 0, Airy.Ai x = airyM x * Real.sin (ψ x))
    (hB : ∀ x ≤ 0, Airy.Bi x = airyM x * Real.cos (ψ x)) (h0 : ψ 0 = π / 6) {x : ℝ}
    (hx : x ≤ 0) : ψ x = airyTheta x :=
  eq_of_sin_cos_eq_Iic hψ continuous_airyTheta.continuousOn
    (fun y hy => mul_left_cancel₀ (airyM_pos y).ne' (by rw [← hA y hy, dlmf_9_8_1]))
    (fun y hy => mul_left_cancel₀ (airyM_pos y).ne' (by rw [← hB y hy, dlmf_9_8_2]))
    (by rw [h0, airyTheta_zero]) hx

/-- The branch of 9.8.8 is unique: a continuous `ψ` on `x ≤ 0` with `Ai′ = N sin ψ`,
`Bi′ = N cos ψ` and `ψ(0) = −π/6` is `ϕ`. -/
theorem airyPhi_unique {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Iic 0))
    (hA : ∀ x ≤ 0, Airy.AiD x = airyN x * Real.sin (ψ x))
    (hB : ∀ x ≤ 0, Airy.BiD x = airyN x * Real.cos (ψ x)) (h0 : ψ 0 = -(π / 6)) {x : ℝ}
    (hx : x ≤ 0) : ψ x = airyPhi x :=
  eq_of_sin_cos_eq_Iic hψ continuous_airyPhi.continuousOn
    (fun y hy => mul_left_cancel₀ (airyN_pos y).ne' (by rw [← hA y hy, dlmf_9_8_5]))
    (fun y hy => mul_left_cancel₀ (airyN_pos y).ne' (by rw [← hB y hy, dlmf_9_8_6]))
    (by rw [h0, airyPhi_zero]) hx

/-! ### 9.8.13–9.8.19 -/

/-- `P = Ai Ai′ + Bi Bi′ = MM′`. -/
noncomputable def airyP (x : ℝ) : ℝ := Airy.Ai x * Airy.AiD x + Airy.Bi x * Airy.BiD x

/-- `N² = (P² + π⁻²)/M²` (Lagrange's identity). -/
theorem airyN_sq_eq (x : ℝ) : airyN x ^ 2 = (airyP x ^ 2 + 1 / π ^ 2) / airyM x ^ 2 := by
  have := (airyM_pos x).ne'
  rw [eq_div_iff (by positivity), mul_comm, airy_lagrange, airyP]

/-- `M² = (P² + π⁻²)/N²` (Lagrange's identity). -/
theorem airyM_sq_eq (x : ℝ) : airyM x ^ 2 = (airyP x ^ 2 + 1 / π ^ 2) / airyN x ^ 2 := by
  have := (airyN_pos x).ne'
  rw [eq_div_iff (by positivity), airy_lagrange, airyP]

/-- **DLMF 9.8.13**: `M(x) N(x) sin(θ(x) − ϕ(x)) = π⁻¹`. -/
theorem dlmf_9_8_13 (x : ℝ) :
    airyM x * airyN x * Real.sin (airyTheta x - airyPhi x) = π⁻¹ := by
  rw [Real.sin_sub, ← one_div, ← Airy.wronskian_Ai_Bi x, dlmf_9_8_1, dlmf_9_8_2, dlmf_9_8_5,
    dlmf_9_8_6]
  ring

theorem deriv_airyTheta (x : ℝ) : deriv airyTheta x = -1 / (π * airyM x ^ 2) :=
  (hasDerivAt_airyTheta x).deriv

theorem deriv_airyPhi (x : ℝ) : deriv airyPhi x = x / (π * airyN x ^ 2) :=
  (hasDerivAt_airyPhi x).deriv

theorem deriv_airyM (x : ℝ) : deriv airyM x = airyP x / airyM x :=
  (hasDerivAt_airyM x).deriv

theorem deriv_airyN (x : ℝ) : deriv airyN x = x * airyP x / airyN x :=
  (hasDerivAt_airyN x).deriv

/-- **DLMF 9.8.14**: `M²θ′ = −π⁻¹`, `N²ϕ′ = π⁻¹x`, `NN′ = xMM′`. -/
theorem dlmf_9_8_14 (x : ℝ) :
    airyM x ^ 2 * deriv airyTheta x = -π⁻¹ ∧ airyN x ^ 2 * deriv airyPhi x = π⁻¹ * x ∧
      airyN x * deriv airyN x = x * airyM x * deriv airyM x := by
  have hM := (airyM_pos x).ne'
  have hN := (airyN_pos x).ne'
  have := Real.pi_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_airyTheta]; field_simp
  · rw [deriv_airyPhi]; field_simp
  · rw [deriv_airyN, deriv_airyM]; field_simp

/-- **DLMF 9.8.15**: `N² = M′² + M²θ′² = M′² + π⁻²M⁻²`. -/
theorem dlmf_9_8_15 (x : ℝ) :
    airyN x ^ 2 = deriv airyM x ^ 2 + airyM x ^ 2 * deriv airyTheta x ^ 2 ∧
      airyN x ^ 2 = deriv airyM x ^ 2 + π⁻¹ ^ 2 * (airyM x ^ 2)⁻¹ := by
  have hM := (airyM_pos x).ne'
  have := Real.pi_pos.ne'
  rw [deriv_airyTheta, deriv_airyM, airyN_sq_eq]
  constructor <;> field_simp

/-- **DLMF 9.8.16**: `x²M² = N′² + N²ϕ′² = N′² + π⁻²x²N⁻²`. -/
theorem dlmf_9_8_16 (x : ℝ) :
    x ^ 2 * airyM x ^ 2 = deriv airyN x ^ 2 + airyN x ^ 2 * deriv airyPhi x ^ 2 ∧
      x ^ 2 * airyM x ^ 2 = deriv airyN x ^ 2 + π⁻¹ ^ 2 * x ^ 2 * (airyN x ^ 2)⁻¹ := by
  have hN := (airyN_pos x).ne'
  have := Real.pi_pos.ne'
  rw [deriv_airyPhi, deriv_airyN, airyM_sq_eq]
  constructor <;> field_simp

/-- `cos(θ − ϕ) = M′/N`. -/
theorem cos_airyTheta_sub_airyPhi (x : ℝ) :
    Real.cos (airyTheta x - airyPhi x) = deriv airyM x / airyN x := by
  have hM := (airyM_pos x).ne'
  have hN := (airyN_pos x).ne'
  have h1 := dlmf_9_8_1_2 x
  have h2 := dlmf_9_8_5_6 x
  rw [deriv_airyM, airyP, h1.1, h1.2, h2.1, h2.2, Real.cos_sub]
  field_simp
  ring

/-- `sin(θ − ϕ) = 1/(πMN)`. -/
theorem sin_airyTheta_sub_airyPhi (x : ℝ) :
    Real.sin (airyTheta x - airyPhi x) = 1 / (π * airyM x * airyN x) := by
  have hM := (airyM_pos x).ne'
  have hN := (airyN_pos x).ne'
  have := Real.pi_pos.ne'
  have h := dlmf_9_8_13 x
  rw [eq_div_iff (by positivity), show Real.sin (airyTheta x - airyPhi x) * (π * airyM x * airyN x)
    = π * (airyM x * airyN x * Real.sin (airyTheta x - airyPhi x)) by ring, h]
  field_simp

/-- **DLMF 9.8.17**: `tan(θ − ϕ) = 1/(πMM′) = −Mθ′/M′`. -/
theorem dlmf_9_8_17 (x : ℝ) :
    Real.tan (airyTheta x - airyPhi x) = 1 / (π * airyM x * deriv airyM x) ∧
      Real.tan (airyTheta x - airyPhi x) = -(airyM x * deriv airyTheta x) / deriv airyM x := by
  have hM := (airyM_pos x).ne'
  have hN := (airyN_pos x).ne'
  have := Real.pi_pos.ne'
  rw [Real.tan_eq_sin_div_cos, sin_airyTheta_sub_airyPhi, cos_airyTheta_sub_airyPhi,
    deriv_airyTheta]
  by_cases hd : deriv airyM x = 0
  · simp [hd]
  constructor <;> field_simp

/-! ### Second and third derivatives -/

theorem hasDerivAt_airyP (x : ℝ) :
    HasDerivAt airyP (airyN x ^ 2 + x * airyM x ^ 2) x := by
  have h := ((Airy.hasDerivAt_Ai x).mul (Airy.hasDerivAt_AiD x)).add
    ((Airy.hasDerivAt_Bi x).mul (Airy.hasDerivAt_BiD x))
  rw [show airyP = fun y => Airy.Ai y * Airy.AiD y + Airy.Bi y * Airy.BiD y from rfl]
  convert h using 1
  rw [airyN_sq, airyM_sq]; ring

theorem hasDerivAt_airyM_sq (x : ℝ) : HasDerivAt (fun y => airyM y ^ 2) (2 * airyP x) x := by
  have h := ((Airy.hasDerivAt_Ai x).pow 2).add ((Airy.hasDerivAt_Bi x).pow 2)
  have he : (fun y => airyM y ^ 2) = fun y => Airy.Ai y ^ 2 + Airy.Bi y ^ 2 :=
    funext airyM_sq
  rw [he]
  convert h using 1
  simp [airyP]; ring

theorem hasDerivAt_airyN_sq (x : ℝ) :
    HasDerivAt (fun y => airyN y ^ 2) (2 * x * airyP x) x := by
  have h := ((Airy.hasDerivAt_AiD x).pow 2).add ((Airy.hasDerivAt_BiD x).pow 2)
  have he : (fun y => airyN y ^ 2) = fun y => Airy.AiD y ^ 2 + Airy.BiD y ^ 2 :=
    funext airyN_sq
  rw [he]
  convert h using 1
  simp [airyP]; ring

theorem deriv_airyM_eq : deriv airyM = fun x => airyP x / airyM x :=
  funext deriv_airyM

/-- `M″ = ((N² + xM²)M² − P²)/M³`. -/
theorem hasDerivAt_deriv_airyM (x : ℝ) :
    HasDerivAt (fun y => airyP y / airyM y)
      (((airyN x ^ 2 + x * airyM x ^ 2) * airyM x - airyP x * (airyP x / airyM x)) /
        airyM x ^ 2) x :=
  (hasDerivAt_airyP x).div (hasDerivAt_airyM x) (airyM_pos x).ne'

/-- **DLMF 9.8.18**: `M″ = xM + π⁻²M⁻³` and `(M²)‴ − 4x(M²)′ − 2M² = 0`. -/
theorem dlmf_9_8_18 (x : ℝ) :
    deriv (deriv airyM) x = x * airyM x + π⁻¹ ^ 2 * (airyM x ^ 3)⁻¹ ∧
      deriv (deriv (deriv fun y => airyM y ^ 2)) x - 4 * x * deriv (fun y => airyM y ^ 2) x -
        2 * airyM x ^ 2 = 0 := by
  constructor
  · rw [deriv_airyM_eq, (hasDerivAt_deriv_airyM x).deriv, airyN_sq_eq]
    have hM := (airyM_pos x).ne'
    have := Real.pi_pos.ne'
    field_simp
    ring
  · have d1 : deriv (fun y => airyM y ^ 2) = fun y => 2 * airyP y :=
      funext fun y => (hasDerivAt_airyM_sq y).deriv
    have d2 : deriv (fun y => 2 * airyP y) = fun y => 2 * (airyN y ^ 2 + y * airyM y ^ 2) :=
      funext fun y => ((hasDerivAt_airyP y).const_mul 2).deriv
    have h3 : HasDerivAt (fun y => 2 * (airyN y ^ 2 + y * airyM y ^ 2))
        (2 * (2 * x * airyP x + (1 * airyM x ^ 2 + x * (2 * airyP x)))) x :=
      ((hasDerivAt_airyN_sq x).add ((hasDerivAt_id x).mul (hasDerivAt_airyM_sq x))).const_mul 2
    rw [d1, d2, h3.deriv]
    ring

/-- **DLMF 9.8.19**: `θ′² + ½ θ‴/θ′ − ¾ (θ″/θ′)² = −x`. -/
theorem dlmf_9_8_19 (x : ℝ) :
    deriv airyTheta x ^ 2 + 1 / 2 * (deriv (deriv (deriv airyTheta)) x / deriv airyTheta x) -
      3 / 4 * (deriv (deriv airyTheta) x / deriv airyTheta x) ^ 2 = -x := by
  have hpos : ∀ y, airyM y ^ 2 ≠ 0 := fun y => (pow_pos (airyM_pos y) 2).ne'
  have hp := Real.pi_pos.ne'
  have d1 : deriv airyTheta = fun y => -1 / (π * airyM y ^ 2) := funext deriv_airyTheta
  -- `θ″ = 2P/(πM⁴)`
  have h2 : ∀ y, HasDerivAt (fun y => -1 / (π * airyM y ^ 2))
      (2 * airyP y / (π * (airyM y ^ 2) ^ 2)) y := fun y => by
    have h := ((hasDerivAt_airyM_sq y).const_mul π).inv (mul_ne_zero hp (hpos y))
    have h' := h.const_mul (-1)
    convert h' using 1
    · funext z; simp [div_eq_mul_inv]
    · field_simp
  have d2 : deriv (deriv airyTheta) = fun y => 2 * airyP y / (π * (airyM y ^ 2) ^ 2) := by
    rw [d1]; exact funext fun y => (h2 y).deriv
  have hd : HasDerivAt (fun y => π * (airyM y ^ 2) ^ 2)
      (π * (2 * airyM x ^ 2 * (2 * airyP x))) x := by
    have := ((hasDerivAt_airyM_sq x).pow 2).const_mul π
    convert this using 1
    push_cast; ring
  have h3 := ((hasDerivAt_airyP x).const_mul 2).div hd
    (mul_ne_zero hp (pow_ne_zero 2 (hpos x)))
  rw [d2, show (fun y => 2 * airyP y / (π * (airyM y ^ 2) ^ 2)) =
    (fun y => 2 * airyP y) / (fun y => π * (airyM y ^ 2) ^ 2) from rfl, h3.deriv, d1]
  simp only [Pi.div_apply]
  rw [airyN_sq_eq]
  have hM := (airyM_pos x).ne'
  field_simp
  ring

end Azurite.DLMF
