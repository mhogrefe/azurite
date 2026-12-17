/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Scorer
public import Azurite.Texts.DLMF.Chapter9.Section2Values
public import Azurite.Texts.DLMF.Chapter9.Section2Connection

@[expose] public section

/-!
# DLMF §9.12(i), (iii), (v): Scorer functions — differential equation, initial values, connections

`Gi`, `Hi` are `scorerGi`, `scorerHi` (defined by 9.12.4, 9.12.5 in `Section10Scorer`), with
derivatives `scorerGiD`, `scorerHiD`. They satisfy `Gi″ = zGi − 1/π`, `Hi″ = zHi + 1/π`
(`hasDerivAt_scorerGiD`, `hasDerivAt_scorerHiD`). Solutions of `w″ − zw = κ` are determined by
`w(0)`, `w′(0)` (`airy_inhom_eq`), which gives the connection formulas 9.12.11–9.12.14 from the
initial values 9.12.6, 9.12.7; the constants are computed with `ζ = e^{πi/6}` as in §9.2.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The differential equation -/

theorem hasDerivAt_scorerGiD (z : ℂ) : HasDerivAt scorerGiD (z * scorerGi z - 1 / π) z := by
  have hT : HasDerivAt airyAiTail (-airyAi z) z := (hasDerivAt_airyAiPrim z).const_sub _
  have := ((hasDerivAt_airyBiD z).mul hT).add ((hasDerivAt_airyAiD z).mul (hasDerivAt_airyBiPrim z))
  refine this.congr_deriv ?_
  have hW := dlmf_9_2_7 z
  simp only [scorerGi]
  linear_combination -hW

theorem hasDerivAt_scorerHiD (z : ℂ) : HasDerivAt scorerHiD (z * scorerHi z + 1 / π) z := by
  have hT : HasDerivAt airyAiHead (airyAi z) z := (hasDerivAt_airyAiPrim z).const_add _
  have := ((hasDerivAt_airyBiD z).mul hT).sub ((hasDerivAt_airyAiD z).mul (hasDerivAt_airyBiPrim z))
  refine this.congr_deriv ?_
  have hW := dlmf_9_2_7 z
  simp only [scorerHi]
  linear_combination hW

/-- **DLMF 9.12.1**: `w″ − zw = 1/π` for `w = Hi` and `w = −Gi`. -/
theorem dlmf_9_12_1 (z : ℂ) :
    deriv (deriv scorerHi) z - z * scorerHi z = 1 / π ∧
      deriv (deriv fun z => -scorerGi z) z - z * (-scorerGi z) = 1 / π := by
  have e1 : deriv scorerHi = scorerHiD := funext deriv_scorerHi
  have e2 : deriv (fun z => -scorerGi z) = fun z => -scorerGiD z :=
    funext fun z => ((hasDerivAt_scorerGi z).neg).deriv
  rw [e1, e2, (hasDerivAt_scorerHiD z).deriv,
    (show HasDerivAt (fun z => -scorerGiD z) (-(z * scorerGi z - 1 / π)) z from
      (hasDerivAt_scorerGiD z).neg).deriv]
  constructor <;> ring

/-- Solutions of `w″ = zw + κ` are determined by `w(0)`, `w′(0)`. -/
theorem airy_inhom_eq {κ : ℂ} {w w' v v' : ℂ → ℂ} (hw : ∀ z, HasDerivAt w (w' z) z)
    (hw' : ∀ z, HasDerivAt w' (z * w z + κ) z) (hv : ∀ z, HasDerivAt v (v' z) z)
    (hv' : ∀ z, HasDerivAt v' (z * v z + κ) z) (h0 : w 0 = v 0) (h0' : w' 0 = v' 0) (z : ℂ) :
    w z = v z := by
  have h := airy_solution_eq_of_entire (w := fun z => w z - v z) (w' := fun z => w' z - v' z)
    (fun z => (hw z).sub (hv z)) (fun z => ((hw' z).sub (hv' z)).congr_deriv (by ring)) z
  simp only [h0, h0', sub_self, zero_mul, add_zero] at h
  exact sub_eq_zero.1 h

/-- **DLMF 9.12.2**: every solution of 9.12.1 is `Aw₁ + Bw₂ + p` (`w₁`, `w₂` independent solutions of
9.2.1, `p` a particular solution of 9.12.1). -/
theorem dlmf_9_12_2 {w₁ w₁' w₂ w₂' p p' w w' : ℂ → ℂ}
    (h₁ : ∀ z, HasDerivAt w₁ (w₁' z) z) (h₁' : ∀ z, HasDerivAt w₁' (z * w₁ z) z)
    (h₂ : ∀ z, HasDerivAt w₂ (w₂' z) z) (h₂' : ∀ z, HasDerivAt w₂' (z * w₂ z) z)
    (hW : w₁ 0 * w₂' 0 - w₂ 0 * w₁' 0 ≠ 0)
    (hp : ∀ z, HasDerivAt p (p' z) z) (hp' : ∀ z, HasDerivAt p' (z * p z + 1 / π) z)
    (hw : ∀ z, HasDerivAt w (w' z) z) (hw' : ∀ z, HasDerivAt w' (z * w z + 1 / π) z) :
    ∃ A B : ℂ, ∀ z, w z = A * w₁ z + B * w₂ z + p z := by
  set u0 := w 0 - p 0
  set u1 := w' 0 - p' 0
  set W := w₁ 0 * w₂' 0 - w₂ 0 * w₁' 0
  refine ⟨(u0 * w₂' 0 - u1 * w₂ 0) / W, (u1 * w₁ 0 - u0 * w₁' 0) / W, fun z => ?_⟩
  have := airy_inhom_eq (κ := 1 / π) hw hw'
    (v := fun z => (u0 * w₂' 0 - u1 * w₂ 0) / W * w₁ z + (u1 * w₁ 0 - u0 * w₁' 0) / W * w₂ z + p z)
    (v' := fun z => (u0 * w₂' 0 - u1 * w₂ 0) / W * w₁' z + (u1 * w₁ 0 - u0 * w₁' 0) / W * w₂' z +
      p' z)
    (fun z => (((h₁ z).const_mul _).add ((h₂ z).const_mul _)).add (hp z))
    (fun z => ((((h₁' z).const_mul _).add ((h₂' z).const_mul _)).add (hp' z)).congr_deriv
      (by ring))
    (by
      have hW2 : w₂' 0 * w₁ 0 - w₂ 0 * w₁' 0 ≠ 0 := by
        rw [mul_comm (w₂' 0)]; exact hW
      simp only [u0, u1, W]; field_simp; ring)
    (by
      have hW2 : w₂' 0 * w₁ 0 - w₂ 0 * w₁' 0 ≠ 0 := by
        rw [mul_comm (w₂' 0)]; exact hW
      simp only [u0, u1, W]; field_simp; ring) z
  exact this

/-- The converse of 9.12.2: every `Aw₁ + Bw₂ + p` solves 9.12.1. -/
theorem dlmf_9_12_2_converse {w₁ w₁' w₂ w₂' p p' : ℂ → ℂ}
    (h₁ : ∀ z, HasDerivAt w₁ (w₁' z) z) (h₁' : ∀ z, HasDerivAt w₁' (z * w₁ z) z)
    (h₂ : ∀ z, HasDerivAt w₂ (w₂' z) z) (h₂' : ∀ z, HasDerivAt w₂' (z * w₂ z) z)
    (hp : ∀ z, HasDerivAt p (p' z) z) (hp' : ∀ z, HasDerivAt p' (z * p z + 1 / π) z) (A B z : ℂ) :
    HasDerivAt (fun z => A * w₁ z + B * w₂ z + p z) (A * w₁' z + B * w₂' z + p' z) z ∧
      HasDerivAt (fun z => A * w₁' z + B * w₂' z + p' z)
        (z * (A * w₁ z + B * w₂ z + p z) + 1 / π) z :=
  ⟨(((h₁ z).const_mul A).add ((h₂ z).const_mul B)).add (hp z),
    ((((h₁' z).const_mul A).add ((h₂' z).const_mul B)).add (hp' z)).congr_deriv (by ring)⟩

/-! ### Rotations -/

theorem hasDerivAt_scorerHi_rot (a c z : ℂ) :
    HasDerivAt (fun z => a * scorerHi (c * z)) (a * c * scorerHiD (c * z)) z := by
  have := ((hasDerivAt_scorerHi (c * z)).comp z ((hasDerivAt_id z).const_mul c)).const_mul a
  exact this.congr_deriv (by simp; ring)

theorem hasDerivAt_scorerHiD_rot {a c : ℂ} (hc : c ^ 3 = 1) (z : ℂ) :
    HasDerivAt (fun z => a * c * scorerHiD (c * z))
      (z * (a * scorerHi (c * z)) + a * c ^ 2 * (1 / π)) z := by
  have := ((hasDerivAt_scorerHiD (c * z)).comp z ((hasDerivAt_id z).const_mul c)).const_mul (a * c)
  refine this.congr_deriv ?_
  simp only [mul_one]
  linear_combination (a * z * scorerHi (c * z)) * hc

theorem hasDerivAt_airyAi_rot (a c z : ℂ) :
    HasDerivAt (fun z => a * airyAi (c * z)) (a * c * airyAiD (c * z)) z := by
  have := ((hasDerivAt_airyAi (c * z)).comp z ((hasDerivAt_id z).const_mul c)).const_mul a
  exact this.congr_deriv (by simp; ring)

theorem hasDerivAt_airyAiD_rot {a c : ℂ} (hc : c ^ 3 = 1) (z : ℂ) :
    HasDerivAt (fun z => a * c * airyAiD (c * z)) (z * (a * airyAi (c * z))) z := by
  have := ((hasDerivAt_airyAiD (c * z)).comp z ((hasDerivAt_id z).const_mul c)).const_mul (a * c)
  refine this.congr_deriv ?_
  simp only [mul_one]
  linear_combination (a * z * airyAi (c * z)) * hc

theorem zeta12_four_cube : (zeta12 ^ 4) ^ 3 = 1 := by
  rw [← pow_mul]; exact zeta12_pow_twelve

theorem zeta12_eight_cube : (zeta12 ^ 8) ^ 3 = 1 := by
  rw [← pow_mul, show 8 * 3 = 12 * 2 by rfl, pow_mul, zeta12_pow_twelve, one_pow]

/-- **DLMF 9.12.3**: `−Gi(z)`, `Hi(z)`, `e^{∓2πi/3}Hi(ze^{∓2πi/3})` are particular solutions of 9.12.1. -/
theorem dlmf_9_12_3 (z : ℂ) :
    (HasDerivAt (fun z => -scorerGi z) (-scorerGiD z) z ∧
      HasDerivAt (fun z => -scorerGiD z) (z * (-scorerGi z) + 1 / π) z) ∧
    (HasDerivAt scorerHi (scorerHiD z) z ∧ HasDerivAt scorerHiD (z * scorerHi z + 1 / π) z) ∧
    (∀ c : ℂ, c = cexp (-(2 * π * I / 3)) ∨ c = cexp (2 * π * I / 3) →
      HasDerivAt (fun z => c * scorerHi (z * c)) (c * c * scorerHiD (z * c)) z ∧
      HasDerivAt (fun z => c * c * scorerHiD (z * c)) (z * (c * scorerHi (z * c)) + 1 / π) z) := by
  refine ⟨⟨(hasDerivAt_scorerGi z).neg, ((hasDerivAt_scorerGiD z).neg).congr_deriv (by ring)⟩,
    ⟨hasDerivAt_scorerHi z, hasDerivAt_scorerHiD z⟩, fun c hc => ?_⟩
  obtain ⟨-, -, e4, e8, -, -⟩ := cexp_eq_zeta12_pow
  have hc3 : c ^ 3 = 1 := by
    rcases hc with rfl | rfl
    · rw [e8]; exact zeta12_eight_cube
    · rw [e4]; exact zeta12_four_cube
  simp_rw [mul_comm _ c]
  refine ⟨hasDerivAt_scorerHi_rot c c z, (hasDerivAt_scorerHiD_rot hc3 z).congr_deriv ?_⟩
  linear_combination (1 / π : ℂ) * hc3

/-! ### Definitions and initial values -/

/-- **DLMF 9.12.4** for real `x`: `Gi(x) = Bi(x) ∫_x^∞ Ai + Ai(x) ∫_0^x Bi`. -/
theorem dlmf_9_12_4 (x : ℝ) :
    scorerGi x = ((Airy.Bi x * (∫ t in Ioi x, Airy.Ai t) +
      Airy.Ai x * ∫ t in (0 : ℝ)..x, Airy.Bi t : ℝ) : ℂ) := by
  rw [scorerGi, airyAiTail_ofReal, airyBiPrim_ofReal, airyBi_ofReal, airyAi_ofReal]
  push_cast; ring

/-- **DLMF 9.12.5** for real `x`: `Hi(x) = Bi(x) ∫_{−∞}^x Ai − Ai(x) ∫_{−∞}^x Bi` (improper). -/
theorem dlmf_9_12_5 (x : ℝ) :
    Tendsto (fun R : ℝ => ((Airy.Bi x * (∫ t in (-R)..x, Airy.Ai t) -
      Airy.Ai x * ∫ t in (-R)..x, Airy.Bi t : ℝ) : ℂ)) atTop (𝓝 (scorerHi x)) := by
  have h := ((tendsto_airyAiHead_ofReal x).const_mul (Airy.Bi x : ℂ)).sub
    ((tendsto_airyBiPrim_ofReal x).const_mul (Airy.Ai x : ℂ))
  rw [scorerHi, airyBi_ofReal, airyAi_ofReal]
  refine h.congr fun R => ?_
  push_cast; ring

/-- **"`Gi` and `Hi` are entire functions"**. -/
theorem scorer_differentiable : Differentiable ℂ scorerGi ∧ Differentiable ℂ scorerHi :=
  ⟨fun z => (hasDerivAt_scorerGi z).differentiableAt,
    fun z => (hasDerivAt_scorerHi z).differentiableAt⟩

theorem airyAiPrim_zero' : airyAiPrim 0 = 0 := airyAiPrim_zero

theorem scorerGi_zero : scorerGi 0 = airyBi 0 / 3 := by
  simp [scorerGi, airyAiTail, airyBiPrim_zero, airyAiPrim_zero]; ring

theorem scorerHi_zero : scorerHi 0 = 2 * airyBi 0 / 3 := by
  simp [scorerHi, airyAiHead, airyBiPrim_zero, airyAiPrim_zero]; ring

theorem scorerGiD_zero : scorerGiD 0 = airyBiD 0 / 3 := by
  simp [scorerGiD, airyAiTail, airyBiPrim_zero, airyAiPrim_zero]; ring

theorem scorerHiD_zero : scorerHiD 0 = 2 * airyBiD 0 / 3 := by
  simp [scorerHiD, airyAiHead, airyBiPrim_zero, airyAiPrim_zero]; ring

/-- **DLMF 9.12.6**: `Gi(0) = ½Hi(0) = ⅓Bi(0) = 1/(3^{7/6}Γ(2/3)) = 0.20497 55424…`. -/
theorem dlmf_9_12_6 :
    scorerGi 0 = scorerHi 0 / 2 ∧ scorerGi 0 = airyBi 0 / 3 ∧
      scorerGi 0 = ((1 / ((3 : ℝ) ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3)) : ℝ) : ℂ) ∧
      scorerGi 0 = ((Real.sqrt 3 * Airy.c₁ / 3 : ℝ) : ℂ) ∧
      0.2049755424 < Real.sqrt 3 * Airy.c₁ / 3 ∧ Real.sqrt 3 * Airy.c₁ / 3 < 0.2049755425 := by
  obtain ⟨h1, l, u⟩ := dlmf_9_2_5_decimals
  refine ⟨by rw [scorerGi_zero, scorerHi_zero]; ring, scorerGi_zero, ?_, ?_, by linarith, by linarith⟩
  · rw [scorerGi_zero, dlmf_9_2_5]
    have h7 : (3 : ℝ) ^ (7 / 6 : ℝ) = 3 * (3 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h7]
    push_cast
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / 6)
    field_simp
  · rw [scorerGi_zero, h1]; push_cast; ring

/-- **DLMF 9.12.7**: `Gi′(0) = ½Hi′(0) = ⅓Bi′(0) = 1/(3^{5/6}Γ(1/3)) = 0.14942 94524…`. -/
theorem dlmf_9_12_7 :
    scorerGiD 0 = scorerHiD 0 / 2 ∧ scorerGiD 0 = airyBiD 0 / 3 ∧
      scorerGiD 0 = ((1 / ((3 : ℝ) ^ (5 / 6 : ℝ) * Real.Gamma (1 / 3)) : ℝ) : ℂ) ∧
      scorerGiD 0 = ((Real.sqrt 3 * Airy.c₂ / 3 : ℝ) : ℂ) ∧
      0.1494294524 < Real.sqrt 3 * Airy.c₂ / 3 ∧ Real.sqrt 3 * Airy.c₂ / 3 < 0.1494294525 := by
  obtain ⟨h1, l, u⟩ := dlmf_9_2_6_decimals
  refine ⟨by rw [scorerGiD_zero, scorerHiD_zero]; ring, scorerGiD_zero, ?_, ?_, by linarith,
    by linarith⟩
  · rw [scorerGiD_zero, dlmf_9_2_6]
    have h5 : (3 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (5 / 6 : ℝ) = 3 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    push_cast
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (5 / 6)
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / 6)
    field_simp
    rw [← ofReal_mul, h5]; push_cast; ring
  · rw [scorerGiD_zero, h1]; push_cast; ring

/-! ### Connection formulas -/

/-- **DLMF 9.12.11**: `Gi(z) + Hi(z) = Bi(z)`. -/
theorem dlmf_9_12_11 (z : ℂ) : scorerGi z + scorerHi z = airyBi z := by
  simp only [scorerGi, scorerHi, airyAiTail, airyAiHead]; ring

theorem dlmf_9_12_11_D (z : ℂ) : scorerGiD z + scorerHiD z = airyBiD z := by
  simp only [scorerGiD, scorerHiD, airyAiTail, airyAiHead]; ring

/-- `a Hi(cz) + b Ai(dz)` solves `w″ = zw + ac²/π` when `c³ = d³ = 1`. -/
theorem hasDerivAt_HiAi_combo {a c b d : ℂ} (hc : c ^ 3 = 1) (hd : d ^ 3 = 1) (z : ℂ) :
    HasDerivAt (fun z => a * scorerHi (c * z) + b * airyAi (d * z))
      (a * c * scorerHiD (c * z) + b * d * airyAiD (d * z)) z ∧
    HasDerivAt (fun z => a * c * scorerHiD (c * z) + b * d * airyAiD (d * z))
      (z * (a * scorerHi (c * z) + b * airyAi (d * z)) + a * c ^ 2 / π) z :=
  ⟨(hasDerivAt_scorerHi_rot a c z).add (hasDerivAt_airyAi_rot b d z),
    ((hasDerivAt_scorerHiD_rot hc z).add (hasDerivAt_airyAiD_rot hd z)).congr_deriv (by ring)⟩

/-- `a Hi(cz) + b Hi(dz)` solves `w″ = zw + (ac² + bd²)/π`. -/
theorem hasDerivAt_HiHi_combo {a c b d : ℂ} (hc : c ^ 3 = 1) (hd : d ^ 3 = 1) (z : ℂ) :
    HasDerivAt (fun z => a * scorerHi (c * z) + b * scorerHi (d * z))
      (a * c * scorerHiD (c * z) + b * d * scorerHiD (d * z)) z ∧
    HasDerivAt (fun z => a * c * scorerHiD (c * z) + b * d * scorerHiD (d * z))
      (z * (a * scorerHi (c * z) + b * scorerHi (d * z)) + (a * c ^ 2 + b * d ^ 2) / π) z :=
  ⟨(hasDerivAt_scorerHi_rot a c z).add (hasDerivAt_scorerHi_rot b d z),
    ((hasDerivAt_scorerHiD_rot hc z).add (hasDerivAt_scorerHiD_rot hd z)).congr_deriv (by ring)⟩

theorem airy_zero_values :
    airyAi 0 = (Airy.c₁ : ℂ) ∧ airyAiD 0 = -(Airy.c₂ : ℂ) ∧
      airyBi 0 = (2 * zeta12 - zeta12 ^ 3) * Airy.c₁ ∧
      airyBiD 0 = (2 * zeta12 - zeta12 ^ 3) * Airy.c₂ := by
  refine ⟨by simpa using airyAi_ofReal 0, by simpa using airyAiD_ofReal 0, ?_, ?_⟩
  · rw [dlmf_9_2_5_decimals.1]; push_cast; rw [sqrt_three_eq_zeta12]
  · rw [dlmf_9_2_6_decimals.1]; push_cast; rw [sqrt_three_eq_zeta12]

theorem scorerGi_ode (z : ℂ) : HasDerivAt scorerGiD (z * scorerGi z + -1 / π) z :=
  (hasDerivAt_scorerGiD z).congr_deriv (by ring)

/-- **DLMF 9.12.12**: `Gi(z) = ½e^{πi/3}Hi(ze^{−2πi/3}) + ½e^{−πi/3}Hi(ze^{2πi/3})`. -/
theorem dlmf_9_12_12 (z : ℂ) :
    scorerGi z = 1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) := by
  obtain ⟨-, e2, e4, e8, e10, -⟩ := cexp_eq_zeta12_pow
  rw [e2, e4, e8, e10, mul_comm z, mul_comm z]
  have h := hasDerivAt_HiHi_combo (a := 1 / 2 * zeta12 ^ 2) (b := 1 / 2 * zeta12 ^ 10)
    zeta12_eight_cube zeta12_four_cube
  obtain ⟨ha, hb, -, -⟩ := airy_zero_values
  have hΦ := zeta12_cyclotomic
  refine airy_inhom_eq (κ := -1 / π) (hasDerivAt_scorerGi) scorerGi_ode (fun z => (h z).1)
    (fun z => (h z).2.congr_deriv ?_) ?_ ?_ z
  · linear_combination (1 / π * (zeta12 ^ 14 + zeta12 ^ 12 - zeta12 ^ 8 - zeta12 ^ 6 +
      zeta12 ^ 2 + 1)) * hΦ
  · simp only [mul_zero, scorerGi_zero, scorerHi_zero]
    linear_combination (-(airyBi 0) / 3 * (zeta12 ^ 6 + zeta12 ^ 4 - 1)) * hΦ
  · simp only [mul_zero, scorerGiD_zero, scorerHiD_zero]
    linear_combination (-(airyBiD 0) / 3 * (zeta12 ^ 10 + zeta12 ^ 8 - zeta12 ^ 4 - zeta12 ^ 2 +
      (zeta12 ^ 6 + zeta12 ^ 4 - 1))) * hΦ

/-- **DLMF 9.12.13**, upper signs: `Gi(z) = e^{−πi/3}Hi(ze^{2πi/3}) + iAi(z)`. -/
theorem dlmf_9_12_13_upper (z : ℂ) :
    scorerGi z = cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) + I * airyAi z := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  have e1 : cexp (π * I / 6) = zeta12 := rfl
  rw [e10, e4, I_eq_zeta12_pow]
  have h := hasDerivAt_HiAi_combo (a := zeta12 ^ 10) (c := zeta12 ^ 4) (b := zeta12 ^ 3) (d := 1) zeta12_four_cube (one_pow 3)
  obtain ⟨hA, hA', hB, hB'⟩ := airy_zero_values
  have hΦ := zeta12_cyclotomic
  have := airy_inhom_eq (κ := -1 / π) hasDerivAt_scorerGi scorerGi_ode (fun z => (h z).1)
    (fun z => (h z).2.congr_deriv (by linear_combination (1 / π * (zeta12 ^ 14 + zeta12 ^ 12 - zeta12 ^ 8 - zeta12 ^ 6 + zeta12 ^ 2 + 1)) * hΦ)) (by
      simp only [mul_zero, scorerGi_zero, scorerHi_zero, hA, hB]
      linear_combination (-(Airy.c₁ : ℂ) / 3 * (-2 * zeta12 ^ 9 + 2 * zeta12 ^ 7 + 4 * zeta12 ^ 5 + 2 * zeta12 ^ 3 - 2 * zeta12)) * hΦ) (by
      simp only [mul_zero, scorerGiD_zero, scorerHiD_zero, hA', hB']
      linear_combination (-(Airy.c₂ : ℂ) / 3 * (-2 * zeta12 ^ 13 + 2 * zeta12 ^ 11 + 4 * zeta12 ^ 9 + 2 * zeta12 ^ 7 - 2 * zeta12 ^ 5 - 4 * zeta12 ^ 3 - 2 * zeta12)) * hΦ) z
  simpa only [one_mul, mul_comm z] using this

/-- **DLMF 9.12.13**, lower signs: `Gi(z) = e^{πi/3}Hi(ze^{−2πi/3}) − iAi(z)`. -/
theorem dlmf_9_12_13_lower (z : ℂ) :
    scorerGi z = cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) - I * airyAi z := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  have e1 : cexp (π * I / 6) = zeta12 := rfl
  rw [e2, e8, I_eq_zeta12_pow, sub_eq_add_neg, ← neg_mul]
  have h := hasDerivAt_HiAi_combo (a := zeta12 ^ 2) (c := zeta12 ^ 8) (b := -zeta12 ^ 3) (d := 1) zeta12_eight_cube (one_pow 3)
  obtain ⟨hA, hA', hB, hB'⟩ := airy_zero_values
  have hΦ := zeta12_cyclotomic
  have := airy_inhom_eq (κ := -1 / π) hasDerivAt_scorerGi scorerGi_ode (fun z => (h z).1)
    (fun z => (h z).2.congr_deriv (by linear_combination (1 / π * (zeta12 ^ 14 + zeta12 ^ 12 - zeta12 ^ 8 - zeta12 ^ 6 + zeta12 ^ 2 + 1)) * hΦ)) (by
      simp only [mul_zero, scorerGi_zero, scorerHi_zero, hA, hB]
      linear_combination (-(Airy.c₁ : ℂ) / 3 * (-2 * zeta12)) * hΦ) (by
      simp only [mul_zero, scorerGiD_zero, scorerHiD_zero, hA', hB']
      linear_combination (-(Airy.c₂ : ℂ) / 3 * (-2 * zeta12 ^ 9 + 2 * zeta12 ^ 7 + 4 * zeta12 ^ 5 + 2 * zeta12 ^ 3 - 2 * zeta12)) * hΦ) z
  simpa only [one_mul, mul_comm z] using this

/-- **DLMF 9.12.14**, upper signs: `Hi(z) = e^{2πi/3}Hi(ze^{2πi/3}) + 2e^{−πi/6}Ai(ze^{−2πi/3})`. -/
theorem dlmf_9_12_14_upper (z : ℂ) :
    scorerHi z = cexp (2 * π * I / 3) * scorerHi (z * cexp (2 * π * I / 3)) +
      2 * cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  have e1 : cexp (π * I / 6) = zeta12 := rfl
  rw [e4, e11, e8]
  have h := hasDerivAt_HiAi_combo (a := zeta12 ^ 4) (c := zeta12 ^ 4) (b := 2 * zeta12 ^ 11) (d := zeta12 ^ 8) zeta12_four_cube zeta12_eight_cube
  obtain ⟨hA, hA', hB, hB'⟩ := airy_zero_values
  have hΦ := zeta12_cyclotomic
  have := airy_inhom_eq (κ := 1 / π) hasDerivAt_scorerHi hasDerivAt_scorerHiD (fun z => (h z).1)
    (fun z => (h z).2.congr_deriv (by linear_combination (1 / π * (zeta12 ^ 8 + zeta12 ^ 6 - zeta12 ^ 2 - 1)) * hΦ)) (by
      simp only [mul_zero, scorerHi_zero, hA, hB]
      linear_combination (-(Airy.c₁ : ℂ) / 3 * (6 * zeta12 ^ 7 + 6 * zeta12 ^ 5 - 2 * zeta12 ^ 3 - 4 * zeta12)) * hΦ) (by
      simp only [mul_zero, scorerHiD_zero, hA', hB']
      linear_combination (-(Airy.c₂ : ℂ) / 3 * (-6 * zeta12 ^ 15 - 6 * zeta12 ^ 13 + 6 * zeta12 ^ 9 + 4 * zeta12 ^ 7 + 2 * zeta12 ^ 5 - 2 * zeta12 ^ 3 - 4 * zeta12)) * hΦ) z
  simpa only [one_mul, mul_comm z] using this

/-- **DLMF 9.12.14**, lower signs: `Hi(z) = e^{−2πi/3}Hi(ze^{−2πi/3}) + 2e^{πi/6}Ai(ze^{2πi/3})`. -/
theorem dlmf_9_12_14_lower (z : ℂ) :
    scorerHi z = cexp (-(2 * π * I / 3)) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      2 * cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  have e1 : cexp (π * I / 6) = zeta12 := rfl
  rw [e8, e1, e4]
  have h := hasDerivAt_HiAi_combo (a := zeta12 ^ 8) (c := zeta12 ^ 8) (b := 2 * zeta12) (d := zeta12 ^ 4) zeta12_eight_cube zeta12_four_cube
  obtain ⟨hA, hA', hB, hB'⟩ := airy_zero_values
  have hΦ := zeta12_cyclotomic
  have := airy_inhom_eq (κ := 1 / π) hasDerivAt_scorerHi hasDerivAt_scorerHiD (fun z => (h z).1)
    (fun z => (h z).2.congr_deriv (by linear_combination (1 / π * (zeta12 ^ 20 + zeta12 ^ 18 - zeta12 ^ 14 - zeta12 ^ 12 + zeta12 ^ 8 + zeta12 ^ 6 - zeta12 ^ 2 - 1)) * hΦ)) (by
      simp only [mul_zero, scorerHi_zero, hA, hB]
      linear_combination (-(Airy.c₁ : ℂ) / 3 * (-2 * zeta12 ^ 7 + 2 * zeta12 ^ 5 + 4 * zeta12 ^ 3 + 2 * zeta12)) * hΦ) (by
      simp only [mul_zero, scorerHiD_zero, hA', hB']
      linear_combination (-(Airy.c₂ : ℂ) / 3 * (-2 * zeta12 ^ 15 + 2 * zeta12 ^ 13 + 4 * zeta12 ^ 11 + 2 * zeta12 ^ 9 - 2 * zeta12 ^ 7 - 4 * zeta12 ^ 5 - 2 * zeta12 ^ 3 - 4 * zeta12)) * hΦ) z
  simpa only [one_mul, mul_comm z] using this

end Azurite.DLMF
