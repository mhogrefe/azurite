/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2

@[expose] public section

/-!
# DLMF §9.2(iv)–(vi): Wronskians and connection formulas

With `ζ = e^{πi/6}` (`zeta12`, a primitive 12th root of unity: `ζ⁴ − ζ² + 1 = 0`), `i = ζ³`,
`√3 = 2ζ − ζ³` and `e^{kπi/6} = ζᵏ`. By the scaling rules of `Section2.lean`,
`f(ζ⁴z) = f(ζ⁸z) = f(z)`, `g(ζᵏz) = ζᵏ g(z)` for `k = 4, 8`, and `f(ζ²z) = f(ζ¹⁰z) = f(−z)`,
`g(ζᵏz) = −ζᵏ g(−z)` for `k = 2, 10`. Every formula of 9.2.8–9.2.15 then becomes a polynomial
identity in `ζ` that holds modulo `ζ⁴ − ζ² + 1` (and, for the Wronskians, `f g′ − f′ g = 1` and
`c₁c₂ = 1/(2√3π)`); the cofactors were computed with a computer algebra system.

* **9.2.8**, **9.2.9** (`dlmf_9_2_8`, `dlmf_9_2_9`): the Wronskian of `Ai(z)` and `Ai(uz)` is
  `Ai(z) · u Ai′(uz) − Ai′(z) · Ai(uz)`.
* **9.2.10**–**9.2.15** (`dlmf_9_2_10`–`dlmf_9_2_15`).

Table 9.2.1 (numerically satisfactory pairs) is qualitative and is not formalized; the linear
independence of each pair is the non-vanishing of its Wronskian (9.2.7–9.2.9).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The 12th root of unity `ζ = e^{πi/6}` -/

/-- `ζ = e^{πi/6}`. -/
noncomputable def zeta12 : ℂ := cexp (π * I / 6)

theorem zeta12_eq : zeta12 = (Real.sqrt 3 : ℂ) / 2 + I / 2 := by
  rw [zeta12, show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

theorem zeta12_sq : zeta12 ^ 2 = 1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [zeta12_eq]
  linear_combination (1 / 4 : ℂ) * sqrt_three_sq + (1 / 4 : ℂ) * I_sq

/-- `I = ζ³`. -/
theorem I_eq_zeta12_pow : I = zeta12 ^ 3 := by
  rw [pow_succ, zeta12_sq, zeta12_eq]
  linear_combination (-(I / 4)) * sqrt_three_sq - ((Real.sqrt 3 : ℂ) / 4) * I_sq

/-- `√3 = 2ζ − ζ³`. -/
theorem sqrt_three_eq_zeta12 : (Real.sqrt 3 : ℂ) = 2 * zeta12 - zeta12 ^ 3 := by
  rw [← I_eq_zeta12_pow, zeta12_eq]; ring

/-- `ζ⁴ − ζ² + 1 = 0`. -/
theorem zeta12_cyclotomic : zeta12 ^ 4 - zeta12 ^ 2 + 1 = 0 := by
  rw [show zeta12 ^ 4 = (zeta12 ^ 2) ^ 2 by ring, zeta12_sq]
  linear_combination (I ^ 2 / 4) * sqrt_three_sq + (3 / 4 : ℂ) * I_sq

theorem zeta12_pow_six : zeta12 ^ 6 = -1 := by
  linear_combination (zeta12 ^ 2 + 1) * zeta12_cyclotomic

theorem zeta12_pow_twelve : zeta12 ^ 12 = 1 := by
  linear_combination (zeta12 ^ 6 - 1) * zeta12_pow_six

theorem zeta12_ne_zero : zeta12 ≠ 0 := Complex.exp_ne_zero _

theorem cexp_eq_zeta12_pow :
    cexp (π * I / 6) = zeta12 ∧ cexp (π * I / 3) = zeta12 ^ 2 ∧
      cexp (2 * π * I / 3) = zeta12 ^ 4 ∧ cexp (-(2 * π * I / 3)) = zeta12 ^ 8 ∧
      cexp (-(π * I / 3)) = zeta12 ^ 10 ∧ cexp (-(π * I / 6)) = zeta12 ^ 11 := by
  have hp : ∀ (k : ℕ) (x : ℂ), x + 2 * π * I = k * (π * I / 6) → cexp x = zeta12 ^ k := by
    intro k x h
    rw [zeta12, ← Complex.exp_natCast_mul, ← h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hq : ∀ (k : ℕ) (x : ℂ), x = k * (π * I / 6) → cexp x = zeta12 ^ k := by
    intro k x h
    rw [zeta12, ← Complex.exp_natCast_mul, ← h]
  exact ⟨rfl, hq 2 _ (by push_cast; ring), hq 4 _ (by push_cast; ring),
    hp 8 _ (by push_cast; ring), hp 10 _ (by push_cast; ring), hp 11 _ (by push_cast; ring)⟩

/-! ### Rotations of `f`, `g` -/

theorem pow_three_eq_one_of_zeta12 :
    (zeta12 ^ 4) ^ 3 = (1 : ℂ) ^ 3 ∧ (zeta12 ^ 8) ^ 3 = (1 : ℂ) ^ 3 ∧
      (zeta12 ^ 2) ^ 3 = (-1 : ℂ) ^ 3 ∧ (zeta12 ^ 10) ^ 3 = (-1 : ℂ) ^ 3 := by
  have h6 := zeta12_pow_six
  have h12 := zeta12_pow_twelve
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h12
  · linear_combination (zeta12 ^ 12 + 1) * h12
  · linear_combination h6
  · linear_combination (zeta12 ^ 24 - zeta12 ^ 18 + zeta12 ^ 12 - zeta12 ^ 6 + 1) * h6

theorem airyF_rot (z : ℂ) :
    airyF (zeta12 ^ 4 * z) = airyF z ∧ airyF (zeta12 ^ 8 * z) = airyF z ∧
      airyF (zeta12 ^ 2 * z) = airyF (-z) ∧ airyF (zeta12 ^ 10 * z) = airyF (-z) := by
  obtain ⟨h4, h8, h2, h10⟩ := pow_three_eq_one_of_zeta12
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using airyF_mul_of_pow_eq h4 z
  · simpa using airyF_mul_of_pow_eq h8 z
  · simpa using airyF_mul_of_pow_eq h2 z
  · simpa using airyF_mul_of_pow_eq h10 z

theorem airyG_rot (z : ℂ) :
    airyG (zeta12 ^ 4 * z) = zeta12 ^ 4 * airyG z ∧
      airyG (zeta12 ^ 8 * z) = zeta12 ^ 8 * airyG z ∧
      airyG (zeta12 ^ 2 * z) = -(zeta12 ^ 2 * airyG (-z)) ∧
      airyG (zeta12 ^ 10 * z) = -(zeta12 ^ 10 * airyG (-z)) := by
  obtain ⟨h4, h8, h2, h10⟩ := pow_three_eq_one_of_zeta12
  have e4 := airyG_mul_of_pow_eq h4 z
  have e8 := airyG_mul_of_pow_eq h8 z
  have e2 := airyG_mul_of_pow_eq h2 z
  have e10 := airyG_mul_of_pow_eq h10 z
  simp only [one_mul, neg_one_mul] at e4 e8 e2 e10
  exact ⟨e4, e8, by linear_combination -e2, by linear_combination -e10⟩

theorem airyFD_rot (z : ℂ) :
    airyFD (zeta12 ^ 4 * z) = zeta12 ^ 8 * airyFD z ∧
      airyFD (zeta12 ^ 8 * z) = zeta12 ^ 4 * airyFD z := by
  obtain ⟨h4, h8, -, -⟩ := pow_three_eq_one_of_zeta12
  have e4 := airyFD_mul_of_pow_eq h4 z
  have e8 := airyFD_mul_of_pow_eq h8 z
  simp only [one_mul] at e4 e8
  have h12 := zeta12_pow_twelve
  constructor
  · linear_combination zeta12 ^ 8 * e4 - airyFD (zeta12 ^ 4 * z) * h12
  · linear_combination zeta12 ^ 4 * e8 - airyFD (zeta12 ^ 8 * z) * h12

theorem airyGD_rot (z : ℂ) :
    airyGD (zeta12 ^ 4 * z) = airyGD z ∧ airyGD (zeta12 ^ 8 * z) = airyGD z := by
  obtain ⟨h4, h8, -, -⟩ := pow_three_eq_one_of_zeta12
  constructor
  · simpa using airyGD_mul_of_pow_eq h4 (pow_ne_zero _ zeta12_ne_zero) z
  · simpa using airyGD_mul_of_pow_eq h8 (pow_ne_zero _ zeta12_ne_zero) z

/-- `c₁c₂ · 2(2ζ − ζ³)π = 1`. -/
theorem c₁_mul_c₂_zeta12 :
    (Airy.c₁ : ℂ) * (Airy.c₂ : ℂ) * (2 * (2 * zeta12 - zeta12 ^ 3) * π) = 1 := by
  rw [← sqrt_three_eq_zeta12]; exact c₁_mul_c₂_complex

/-! ### Connection formulas -/

/-- **DLMF 9.2.10**: `Bi(z) = e^{−πi/6} Ai(ze^{−2πi/3}) + e^{πi/6} Ai(ze^{2πi/3})`. -/
theorem dlmf_9_2_10 (z : ℂ) :
    airyBi z = cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e11, e8, e4, show cexp (π * I / 6) = zeta12 from rfl, mul_comm z, mul_comm z, airyBi, airyAi,
    airyAi, f8, g8, f4, g4, sqrt_three_eq_zeta12]
  linear_combination
    (-zeta12*((airyF z)*zeta12^6*(Airy.c₁ : ℂ) + (airyF z)*zeta12^4*(Airy.c₁ : ℂ) - (airyF
    z)*(Airy.c₁ : ℂ) - (airyG z)*zeta12^14*(Airy.c₂ : ℂ) - (airyG z)*zeta12^12*(Airy.c₂ : ℂ) +
    (airyG z)*zeta12^8*(Airy.c₂ : ℂ) + (airyG z)*zeta12^6*(Airy.c₂ : ℂ) - (airyG
    z)*zeta12^2*(Airy.c₂ : ℂ) - 2*(airyG z)*(Airy.c₂ : ℂ))) * zeta12_cyclotomic

/-- **DLMF 9.2.11**, upper sign: `Ai(ze^{−2πi/3}) = ½e^{−πi/3}(Ai(z) + i Bi(z))`. -/
theorem dlmf_9_2_11_upper (z : ℂ) :
    2 * airyAi (z * cexp (-(2 * π * I / 3))) = cexp (-(π * I / 3)) * (airyAi z + I * airyBi z) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e10, e8, mul_comm z, airyBi, airyAi, airyAi, f8, g8, sqrt_three_eq_zeta12, I_eq_zeta12_pow]
  linear_combination
    ((airyF z)*zeta12^12*(Airy.c₁ : ℂ) - (airyF z)*zeta12^10*(Airy.c₁ : ℂ) - 2*(airyF
    z)*zeta12^8*(Airy.c₁ : ℂ) - 2*(airyF z)*zeta12^6*(Airy.c₁ : ℂ) + 2*(airyF z)*zeta12^2*(Airy.c₁
    : ℂ) + 2*(airyF z)*(Airy.c₁ : ℂ) + (airyG z)*zeta12^12*(Airy.c₂ : ℂ) - (airyG
    z)*zeta12^10*(Airy.c₂ : ℂ) - 2*(airyG z)*zeta12^8*(Airy.c₂ : ℂ)) * zeta12_cyclotomic

/-- **DLMF 9.2.11**, lower sign: `Ai(ze^{2πi/3}) = ½e^{πi/3}(Ai(z) − i Bi(z))`. -/
theorem dlmf_9_2_11_lower (z : ℂ) :
    2 * airyAi (z * cexp (2 * π * I / 3)) = cexp (π * I / 3) * (airyAi z - I * airyBi z) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e2, e4, mul_comm z, airyBi, airyAi, airyAi, f4, g4, sqrt_three_eq_zeta12, I_eq_zeta12_pow]
  linear_combination
    (-(airyF z)*zeta12^4*(Airy.c₁ : ℂ) + (airyF z)*zeta12^2*(Airy.c₁ : ℂ) + 2*(airyF z)*(Airy.c₁ :
    ℂ) - (airyG z)*zeta12^4*(Airy.c₂ : ℂ) + (airyG z)*zeta12^2*(Airy.c₂ : ℂ)) * zeta12_cyclotomic

/-- **DLMF 9.2.12**: `Ai(z) + e^{−2πi/3} Ai(ze^{−2πi/3}) + e^{2πi/3} Ai(ze^{2πi/3}) = 0`. -/
theorem dlmf_9_2_12 (z : ℂ) :
    airyAi z + cexp (-(2 * π * I / 3)) * airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) * airyAi (z * cexp (2 * π * I / 3)) = 0 := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e8, e4, mul_comm z, mul_comm z, airyAi, airyAi, airyAi, f8, g8, f4, g4]
  linear_combination
    ((zeta12^2 - zeta12 + 1)*(zeta12^2 + zeta12 + 1)*((airyF z)*(Airy.c₁ : ℂ) - (airyG
    z)*zeta12^8*(Airy.c₂ : ℂ) + (airyG z)*zeta12^4*(Airy.c₂ : ℂ) - (airyG z)*(Airy.c₂ : ℂ))) *
    zeta12_cyclotomic

/-- **DLMF 9.2.13**: `Bi(z) + e^{−2πi/3} Bi(ze^{−2πi/3}) + e^{2πi/3} Bi(ze^{2πi/3}) = 0`. -/
theorem dlmf_9_2_13 (z : ℂ) :
    airyBi z + cexp (-(2 * π * I / 3)) * airyBi (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) * airyBi (z * cexp (2 * π * I / 3)) = 0 := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e8, e4, mul_comm z, mul_comm z, airyBi, airyBi, airyBi, f8, g8, f4, g4, sqrt_three_eq_zeta12]
  linear_combination
    (-zeta12*(zeta12^2 - 2)*(zeta12^2 - zeta12 + 1)*(zeta12^2 + zeta12 + 1)*((airyF z)*(Airy.c₁ :
    ℂ) + (airyG z)*zeta12^8*(Airy.c₂ : ℂ) - (airyG z)*zeta12^4*(Airy.c₂ : ℂ) + (airyG z)*(Airy.c₂
    : ℂ))) * zeta12_cyclotomic

/-- **DLMF 9.2.14**: `Ai(−z) = e^{πi/3} Ai(ze^{πi/3}) + e^{−πi/3} Ai(ze^{−πi/3})`. -/
theorem dlmf_9_2_14 (z : ℂ) :
    airyAi (-z) = cexp (π * I / 3) * airyAi (z * cexp (π * I / 3)) +
      cexp (-(π * I / 3)) * airyAi (z * cexp (-(π * I / 3))) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e2, e10, mul_comm z, mul_comm z, airyAi, airyAi, airyAi, f2, g2, f10, g10]
  linear_combination
    (-(airyF (-z))*zeta12^6*(Airy.c₁ : ℂ) - (airyF (-z))*zeta12^4*(Airy.c₁ : ℂ) + (airyF
    (-z))*(Airy.c₁ : ℂ) - (airyG (-z))*zeta12^16*(Airy.c₂ : ℂ) - (airyG (-z))*zeta12^14*(Airy.c₂ :
    ℂ) + (airyG (-z))*zeta12^10*(Airy.c₂ : ℂ) + (airyG (-z))*zeta12^8*(Airy.c₂ : ℂ) - (airyG
    (-z))*zeta12^4*(Airy.c₂ : ℂ) - (airyG (-z))*zeta12^2*(Airy.c₂ : ℂ) - (airyG (-z))*(Airy.c₂ :
    ℂ)) * zeta12_cyclotomic

/-- **DLMF 9.2.15**: `Bi(−z) = e^{−πi/6} Ai(ze^{πi/3}) + e^{πi/6} Ai(ze^{−πi/3})`. -/
theorem dlmf_9_2_15 (z : ℂ) :
    airyBi (-z) = cexp (-(π * I / 6)) * airyAi (z * cexp (π * I / 3)) +
      cexp (π * I / 6) * airyAi (z * cexp (-(π * I / 3))) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  rw [e11, e2, e10, show cexp (π * I / 6) = zeta12 from rfl, mul_comm z, mul_comm z, airyBi,
    airyAi, airyAi, f2, g2, f10, g10, sqrt_three_eq_zeta12]
  linear_combination
    (-zeta12*((airyF (-z))*zeta12^6*(Airy.c₁ : ℂ) + (airyF (-z))*zeta12^4*(Airy.c₁ : ℂ) - (airyF
    (-z))*(Airy.c₁ : ℂ) + (airyG (-z))*zeta12^8*(Airy.c₂ : ℂ) + 2*(airyG (-z))*zeta12^6*(Airy.c₂ :
    ℂ) + (airyG (-z))*zeta12^4*(Airy.c₂ : ℂ) - (airyG (-z))*zeta12^2*(Airy.c₂ : ℂ) - 2*(airyG
    (-z))*(Airy.c₂ : ℂ))) * zeta12_cyclotomic

/-- **DLMF 9.2.8**, upper sign: `𝒲{Ai(z), Ai(ze^{−2πi/3})} = e^{πi/6}/(2π)`. -/
theorem dlmf_9_2_8_upper (z : ℂ) :
    airyAi z * (cexp (-(2 * π * I / 3)) * airyAiD (z * cexp (-(2 * π * I / 3)))) -
      airyAiD z * airyAi (z * cexp (-(2 * π * I / 3))) = cexp (π * I / 6) / (2 * π) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  obtain ⟨d4, d8⟩ := airyFD_rot z
  obtain ⟨k4, k8⟩ := airyGD_rot z
  have hW := airy_wronskian_FG z
  have hc := c₁_mul_c₂_zeta12
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff (mul_ne_zero two_ne_zero hπ), e8, show cexp (π * I / 6) = zeta12 from rfl,
    mul_comm z, airyAi, airyAi, airyAiD, airyAiD, f8, g8, d8, k8]
  linear_combination
    (2*(π : ℂ)*(Airy.c₁ : ℂ)*(Airy.c₂ : ℂ)*(1 - zeta12^8)) * hW + (zeta12) * hc + (2*(π :
    ℂ)*(Airy.c₁ : ℂ)*((airyF z)*(airyFD z)*zeta12^8*(Airy.c₁ : ℂ) + (airyF z)*(airyFD
    z)*zeta12^6*(Airy.c₁ : ℂ) - (airyF z)*(airyFD z)*zeta12^2*(Airy.c₁ : ℂ) - (airyF z)*(airyFD
    z)*(Airy.c₁ : ℂ) - (airyFD z)*(airyG z)*zeta12^8*(Airy.c₂ : ℂ) - (airyFD z)*(airyG
    z)*zeta12^6*(Airy.c₂ : ℂ) + (airyFD z)*(airyG z)*zeta12^2*(Airy.c₂ : ℂ) + (airyFD z)*(airyG
    z)*(Airy.c₂ : ℂ) - zeta12^4*(Airy.c₂ : ℂ) - zeta12^2*(Airy.c₂ : ℂ) + (Airy.c₂ : ℂ))) *
    zeta12_cyclotomic

/-- **DLMF 9.2.8**, lower sign: `𝒲{Ai(z), Ai(ze^{2πi/3})} = e^{−πi/6}/(2π)`. -/
theorem dlmf_9_2_8_lower (z : ℂ) :
    airyAi z * (cexp (2 * π * I / 3) * airyAiD (z * cexp (2 * π * I / 3))) -
      airyAiD z * airyAi (z * cexp (2 * π * I / 3)) = cexp (-(π * I / 6)) / (2 * π) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  obtain ⟨d4, d8⟩ := airyFD_rot z
  obtain ⟨k4, k8⟩ := airyGD_rot z
  have hW := airy_wronskian_FG z
  have hc := c₁_mul_c₂_zeta12
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff (mul_ne_zero two_ne_zero hπ), e4, e11, mul_comm z, airyAi, airyAi, airyAiD,
    airyAiD, f4, g4, d4, k4]
  linear_combination
    (2*(π : ℂ)*(Airy.c₁ : ℂ)*(Airy.c₂ : ℂ)*(1 - zeta12^4)) * hW + (zeta12^11) * hc + (2*(π :
    ℂ)*(Airy.c₁ : ℂ)*((airyF z)*(airyFD z)*zeta12^8*(Airy.c₁ : ℂ) + (airyF z)*(airyFD
    z)*zeta12^6*(Airy.c₁ : ℂ) - (airyF z)*(airyFD z)*zeta12^2*(Airy.c₁ : ℂ) - (airyF z)*(airyFD
    z)*(Airy.c₁ : ℂ) - (airyFD z)*(airyG z)*zeta12^8*(Airy.c₂ : ℂ) - (airyFD z)*(airyG
    z)*zeta12^6*(Airy.c₂ : ℂ) + (airyFD z)*(airyG z)*zeta12^2*(Airy.c₂ : ℂ) + (airyFD z)*(airyG
    z)*(Airy.c₂ : ℂ) + zeta12^10*(Airy.c₂ : ℂ) - zeta12^8*(Airy.c₂ : ℂ) - 2*zeta12^6*(Airy.c₂ : ℂ)
    - zeta12^4*(Airy.c₂ : ℂ) + zeta12^2*(Airy.c₂ : ℂ) + (Airy.c₂ : ℂ))) * zeta12_cyclotomic

/-- **DLMF 9.2.9**: `𝒲{Ai(ze^{−2πi/3}), Ai(ze^{2πi/3})} = 1/(2πi)`. -/
theorem dlmf_9_2_9 (z : ℂ) :
    airyAi (z * cexp (-(2 * π * I / 3))) *
        (cexp (2 * π * I / 3) * airyAiD (z * cexp (2 * π * I / 3))) -
      cexp (-(2 * π * I / 3)) * airyAiD (z * cexp (-(2 * π * I / 3))) *
        airyAi (z * cexp (2 * π * I / 3)) = 1 / (2 * π * I) := by
  obtain ⟨-, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  obtain ⟨f4, f8, f2, f10⟩ := airyF_rot z
  obtain ⟨g4, g8, g2, g10⟩ := airyG_rot z
  obtain ⟨d4, d8⟩ := airyFD_rot z
  obtain ⟨k4, k8⟩ := airyGD_rot z
  have hW := airy_wronskian_FG z
  have hc := c₁_mul_c₂_zeta12
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero), e8, e4, mul_comm z,
    mul_comm z, airyAi, airyAi, airyAiD, airyAiD, f8, g8, d8, k8, f4, g4, d4, k4,
    I_eq_zeta12_pow]
  linear_combination
    (2*(π : ℂ)*zeta12^3*(Airy.c₁ : ℂ)*(Airy.c₂ : ℂ)*(zeta12^8 - zeta12^4)) * hW + (1) * hc +
    (-2*(π : ℂ)*zeta12*(Airy.c₁ : ℂ)*(Airy.c₂ : ℂ)*((airyFD z)*(airyG z)*zeta12^18 + (airyFD
    z)*(airyG z)*zeta12^16 - (airyFD z)*(airyG z)*zeta12^14 - 2*(airyFD z)*(airyG z)*zeta12^12 -
    (airyFD z)*(airyG z)*zeta12^10 + (airyFD z)*(airyG z)*zeta12^8 + (airyFD z)*(airyG z)*zeta12^6
    - zeta12^6 - zeta12^4 + zeta12^2 + 2)) * zeta12_cyclotomic

end Azurite.DLMF
