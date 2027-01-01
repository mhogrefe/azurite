/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20YConst
public import Azurite.Texts.DLMF.Chapter9.Section8NemesQD

@[expose] public section

/-!
# `H^{(1)}_ν(νz)`, `H^{(2)}_ν(νz)`: DLMF 10.20.6

`H^{(1)} = J + iY` with 10.20.4–10.20.5 and the connection formulas 9.2.11
`Ai(x) − iBi(x) = 2e^{−πi/3}Ai(xe^{2πi/3})`, `Ai′(x) − iBi′(x) = 2e^{−πi/3}e^{2πi/3}Ai′(xe^{2πi/3})`.
The real error terms combine into complex ones relative to `|Ai(xe^{2πi/3})| = M(x)/2` and
`|Ai′(xe^{2πi/3})| = N(x)/2`. `H^{(2)}` is the complex conjugate.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem norm_ofReal_sub_I_mul (a b : ℝ) : ‖(a : ℂ) - I * b‖ = √(a ^ 2 + b ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp

theorem norm_mul_sub_I_mul_le (a b η η' : ℝ) :
    ‖(a : ℂ) * η - I * ((b : ℂ) * η')‖ ≤ √(a ^ 2 + b ^ 2) * (|η| + |η'|) := by
  have ha : |a| ≤ √(a ^ 2 + b ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  have hb : |b| ≤ √(b ^ 2 + a ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
  rw [add_comm (b ^ 2)] at hb
  calc ‖(a : ℂ) * η - I * ((b : ℂ) * η')‖ ≤ ‖(a : ℂ) * η‖ + ‖I * ((b : ℂ) * η')‖ := norm_sub_le _ _
    _ = |a| * |η| + |b| * |η'| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
    _ ≤ √(a ^ 2 + b ^ 2) * |η| + √(a ^ 2 + b ^ 2) * |η'| := by gcongr
    _ = _ := by ring

/-- The rotation `ω = e^{2πi/3}`. -/
noncomputable def hω : ℂ := cexp (2 * π * I / 3)

theorem airy_lower (x : ℝ) :
    (Airy.Ai x : ℂ) - I * Airy.Bi x = 2 * cexp (-(π * I / 3)) * airyAi (x * hω) := by
  have h := dlmf_9_2_11_lower (x : ℂ)
  rw [airyAi_ofReal, airyBi_ofReal] at h
  have e : cexp (-(π * I / 3)) * cexp (π * I / 3) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hω, mul_assoc, mul_left_comm, h, ← mul_assoc, e, one_mul]

theorem airy_lower_deriv (x : ℝ) :
    (Airy.AiD x : ℂ) - I * Airy.BiD x = 2 * cexp (-(π * I / 3)) * (hω * airyAiD (x * hω)) := by
  have h := dlmf_9_2_11_lower_deriv (x : ℂ)
  rw [airyAiD_ofReal, airyBiD_ofReal] at h
  have e : cexp (-(π * I / 3)) * cexp (π * I / 3) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hω, show 2 * cexp (-(π * I / 3)) * (cexp (2 * π * I / 3) * airyAiD (↑x * cexp (2 * π * I / 3))) =
    cexp (-(π * I / 3)) * (2 * cexp (2 * π * I / 3) * airyAiD (↑x * cexp (2 * π * I / 3))) by ring, h,
    ← mul_assoc, e, one_mul]

/-- Combining real errors: `aη₁ − ibη₃ = (a − ib)θ` with `|θ| ≤ |η₁| + |η₃|`. -/
theorem exists_complex_err {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) (η η' : ℝ) :
    ∃ θ : ℂ, (a : ℂ) * η - I * ((b : ℂ) * η') = ((a : ℂ) - I * b) * θ ∧ ‖θ‖ ≤ |η| + |η'| := by
  have hne : (a : ℂ) - I * b ≠ 0 := by
    intro h
    have := norm_ofReal_sub_I_mul a b
    rw [h, norm_zero] at this
    exact (Real.sqrt_pos.2 hab).ne' this.symm
  refine ⟨((a : ℂ) * η - I * ((b : ℂ) * η')) / ((a : ℂ) - I * b), by field_simp, ?_⟩
  rw [norm_div, norm_ofReal_sub_I_mul, div_le_iff₀ (Real.sqrt_pos.2 hab)]
  exact (norm_mul_sub_I_mul_le a b η η').trans_eq (mul_comm _ _)

/-- **DLMF 10.20.6, `H^{(1)}`**, in the form 2.8.15 with complex remainders:
`H^{(1)}_ν(νz) = 2e^{−πi/3}·√2q^{1/2}ν^{−1/3}[Ai(e^{2πi/3}ν^{2/3}ζ)(∑A_kν^{−2k} + θ₁) +
e^{2πi/3}Ai′(e^{2πi/3}ν^{2/3}ζ)(∑B_kν^{−2k−4/3} + θ₂)]`, `|θ_i| ≤ Cν^{1−2n}`. -/
theorem dlmf_10_20_6_H1_q {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    ∃ θ₁ θ₂ : ℂ, hankelH1 ν ((ν * z : ℝ) : ℂ) = 2 * cexp (-(π * I / 3)) *
      ((√2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyAi (hω * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) * (sumA unifAc ν n (unifZeta z) + θ₁) +
          hω * airyAiD (hω * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
            (sumB unifBc ν n (unifZeta z) + θ₂)) ∧
      ‖θ₁‖ ≤ C / ν ^ (2 * n - 1) ∧ ‖θ₂‖ ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C₁, ν₀, hν₀, hJ⟩ := dlmf_10_20_4_q hn
  obtain ⟨C₂, hY⟩ := dlmf_10_20_5_q hn
  refine ⟨C₁ + C₂, ν₀, hν₀, fun ν hν z hz => ?_⟩
  have hν1 : 1 ≤ ν := hν₀.trans hν
  obtain ⟨η₁, η₂, eJ, h₁, h₂⟩ := hJ ν hν z hz
  obtain ⟨η₃, η₄, eY, h₃, h₄⟩ := hY ν hν1 z hz
  set x := ν ^ (2 / 3 : ℝ) * unifZeta z
  set P := √2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 3 : ℝ))
  set SA := sumA unifAc ν n (unifZeta z)
  set SB := sumB unifBc ν n (unifZeta z)
  obtain ⟨θ₁, e₁, hθ₁⟩ := exists_complex_err (airyM_pos x |> fun h => by
    have := h; rw [airyM] at this; exact Real.sqrt_pos.1 this) η₁ η₃
  obtain ⟨θ₂, e₂, hθ₂⟩ := exists_complex_err (airyN_pos x |> fun h => by
    have := h; rw [airyN] at this; exact Real.sqrt_pos.1 this) η₂ η₄
  refine ⟨θ₁, θ₂, ?_, ?_, ?_⟩
  · have hpos : 0 < ν * z := mul_pos (by linarith) hz
    rw [hankelH1, ← besselJR_eq hpos, ← besselYr_eq ν hpos, eJ, eY, mul_comm hω, mul_comm hω]
    have L := airy_lower x
    have LD := airy_lower_deriv x
    set c := cexp (-(π * I / 3))
    have key : ((P * (Airy.Ai x * (SA + η₁) + Airy.AiD x * (SB + η₂)) : ℝ) : ℂ) +
        I * ((-(P * (Airy.Bi x * (SA + η₃) + Airy.BiD x * (SB + η₄))) : ℝ) : ℂ) =
        (P : ℂ) * ((((Airy.Ai x : ℂ) - I * Airy.Bi x)) * SA + ((Airy.AiD x : ℂ) - I * Airy.BiD x) * SB +
          ((Airy.Ai x : ℂ) * η₁ - I * ((Airy.Bi x : ℂ) * η₃)) +
          ((Airy.AiD x : ℂ) * η₂ - I * ((Airy.BiD x : ℂ) * η₄))) := by
      push_cast; ring
    rw [key, e₁, e₂, L, LD]
    ring
  · exact hθ₁.trans ((add_le_add h₁ h₃).trans_eq (by ring))
  · exact hθ₂.trans ((add_le_add h₂ h₄).trans_eq (by ring))

theorem conj_hω : conj hω = cexp (-(2 * π * I / 3)) := by
  rw [hω, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_ofNat]
  ring

theorem conj_cexp_neg_pi_third : conj (cexp (-(π * I / 3))) = cexp (π * I / 3) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_ofNat]
  ring

theorem hankelH2_eq_conj (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    hankelH2 ν (x : ℂ) = conj (hankelH1 ν (x : ℂ)) := by
  rw [hankelH2, hankelH1, ← besselJR_eq hx, ← besselYr_eq ν hx, map_add, map_mul, conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal]
  ring

/-- **DLMF 10.20.6, `H^{(2)}`**: the complex conjugate of `dlmf_10_20_6_H1_q`. -/
theorem dlmf_10_20_6_H2_q {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    ∃ θ₁ θ₂ : ℂ, hankelH2 ν ((ν * z : ℝ) : ℂ) = 2 * cexp (π * I / 3) *
      ((√2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyAi (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
            (sumA unifAc ν n (unifZeta z) + θ₁) +
          cexp (-(2 * π * I / 3)) * airyAiD (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
            (sumB unifBc ν n (unifZeta z) + θ₂)) ∧
      ‖θ₁‖ ≤ C / ν ^ (2 * n - 1) ∧ ‖θ₂‖ ≤ C / ν ^ (2 * n - 1) := by
  obtain ⟨C, ν₀, hν₀, h⟩ := dlmf_10_20_6_H1_q hn
  refine ⟨C, ν₀, hν₀, fun ν hν z hz => ?_⟩
  obtain ⟨θ₁, θ₂, e, h₁, h₂⟩ := h ν hν z hz
  refine ⟨conj θ₁, conj θ₂, ?_, by rwa [Complex.norm_conj], by rwa [Complex.norm_conj]⟩
  have hpos : 0 < ν * z := mul_pos (by linarith) hz
  rw [hankelH2_eq_conj ν hpos, e]
  simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, conj_cexp_neg_pi_third, conj_hω,
    ← airyAi_conj, ← airyAiD_conj]

/-- **DLMF 10.20.6** (`z ≠ 1`, DLMF's prefactor `(4ζ/(1 − z²))^{1/4}`):
`H^{(1),(2)}_ν(νz) ∼ 2e^{∓πi/3}(4ζ/(1 − z²))^{1/4}(Ai(e^{±2πi/3}ν^{2/3}ζ)/ν^{1/3} ∑ A_k/ν^{2k} +
e^{±2πi/3}Ai′(e^{±2πi/3}ν^{2/3}ζ)/ν^{5/3} ∑ B_k/ν^{2k})`. -/
theorem dlmf_10_20_6 {n : ℕ} (hn : 1 ≤ n) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    z ≠ 1 →
    (∃ θ₁ θ₂ : ℂ, hankelH1 ν ((ν * z : ℝ) : ℂ) = 2 * cexp (-(π * I / 3)) *
      (((4 * unifZeta z / (1 - z ^ 2)) ^ (1 / 4 : ℝ) * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyAi (hω * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) * (sumA unifAc ν n (unifZeta z) + θ₁) +
          hω * airyAiD (hω * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
            (sumB unifBc ν n (unifZeta z) + θ₂)) ∧
      ‖θ₁‖ ≤ C / ν ^ (2 * n - 1) ∧ ‖θ₂‖ ≤ C / ν ^ (2 * n - 1)) ∧
    (∃ θ₁ θ₂ : ℂ, hankelH2 ν ((ν * z : ℝ) : ℂ) = 2 * cexp (π * I / 3) *
      (((4 * unifZeta z / (1 - z ^ 2)) ^ (1 / 4 : ℝ) * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyAi (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
            (sumA unifAc ν n (unifZeta z) + θ₁) +
          cexp (-(2 * π * I / 3)) * airyAiD (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
            (sumB unifBc ν n (unifZeta z) + θ₂)) ∧
      ‖θ₁‖ ≤ C / ν ^ (2 * n - 1) ∧ ‖θ₂‖ ≤ C / ν ^ (2 * n - 1)) := by
  obtain ⟨C₁, ν₁, h₁, H1⟩ := dlmf_10_20_6_H1_q hn
  obtain ⟨C₂, ν₂, h₂, H2⟩ := dlmf_10_20_6_H2_q hn
  refine ⟨max C₁ C₂, max ν₁ ν₂, le_max_of_le_left h₁, fun ν hν z hz h1 => ?_⟩
  have hν1 : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hν2 : ν₂ ≤ ν := (le_max_right _ _).trans hν
  have hp : 0 < ν ^ (2 * n - 1) := pow_pos (by linarith) _
  rw [dlmf_10_20_4_pref hz h1, show √2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 3 : ℝ)) =
    √2 * unifQ (unifZeta z) ^ (1 / 2 : ℝ) * ν ^ (-(1 / 3 : ℝ)) from rfl]
  constructor
  · obtain ⟨θ₁, θ₂, e, a, b⟩ := H1 ν hν1 z hz
    exact ⟨θ₁, θ₂, e, a.trans (by gcongr; exact le_max_left _ _),
      b.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨θ₁, θ₂, e, a, b⟩ := H2 ν hν2 z hz
    exact ⟨θ₁, θ₂, e, a.trans (by gcongr; exact le_max_right _ _),
      b.trans (by gcongr; exact le_max_right _ _)⟩

end Azurite.DLMF
