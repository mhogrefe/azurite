/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20JD
public import Azurite.Texts.DLMF.Chapter10.Section20H

@[expose] public section

/-!
# DLMF 10.20.7–10.20.9 with DLMF's prefactors

`(2/z)((1 − z²)/(4ζ))^{1/4} = (√2/z)q^{−1/2}` for `z ≠ 1`; `H^{(1)′} = J′ + iY′` and 9.2.11 give
10.20.9 (`H^{(2)′}` by conjugation). Remainders as in 2.8.22: `O(ν^{−2n})` relative to
`(1/z)((1 − z²)/(4ζ))^{1/4}ν^{−2/3}` times the derivative envelopes.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem dlmf_10_20_7_pref {z : ℝ} (hz : 0 < z) (h1 : z ≠ 1) :
    2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) =
      √2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) := by
  have hq := unifQ_pos (unifZeta z)
  have hsq := unifQ_sq_mul (unifZeta z)
  rw [unifZOf_unifZeta hz] at hsq
  have hz2 : 1 - z ^ 2 ≠ 0 := by
    intro h
    have : (z - 1) * (z + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h1 (by linarith)
    · linarith
  have hpos : 0 ≤ 4 * unifZeta z / (1 - z ^ 2) := by
    rw [show 4 * unifZeta z / (1 - z ^ 2) = 4 * unifQ (unifZeta z) ^ 2 by
      rw [div_eq_iff hz2]; linear_combination (-4) * hsq]
    positivity
  rw [← inv_div (4 * unifZeta z) (1 - z ^ 2), Real.inv_rpow hpos, dlmf_10_20_4_pref hz h1, Real.rpow_neg hq.le]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : 0 < unifQ (unifZeta z) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination (-1 : ℝ) * hs2

/-- **DLMF 10.20.7** (`z ≠ 1`): `J_ν′(νz) + (2/z)((1 − z²)/(4ζ))^{1/4}(Ai(ν^{2/3}ζ)/ν^{4/3}∑C_k/ν^{2k} +
Ai′(ν^{2/3}ζ)/ν^{2/3}∑D_k/ν^{2k}) = O(ν^{−2n})(2/z)((1 − z²)/(4ζ))^{1/4}ν^{−2/3}env Ai′(ν^{2/3}ζ)`. -/
theorem dlmf_10_20_7 (n : ℕ) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z → z ≠ 1 →
    |besselJrD ν (ν * z) + 2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) *
      (Airy.Ai (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) +
        Airy.AiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z))| ≤
      C / ν ^ (2 * n) * (2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) *
        ν ^ (-(2 / 3 : ℝ)) * envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z)) := by
  obtain ⟨C, ν₀, hν₀, h⟩ := dlmf_10_20_7_q n
  exact ⟨C, ν₀, hν₀, fun ν hν z hz h1 => by rw [dlmf_10_20_7_pref hz h1]; exact h ν hν z hz⟩

/-- **DLMF 10.20.8** (`z ≠ 1`). -/
theorem dlmf_10_20_8 (n : ℕ) : ∃ C : ℝ, ∀ ν ≥ 1, ∀ z : ℝ, 0 < z → z ≠ 1 →
    |besselYrD ν (ν * z) - 2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) *
      (Airy.Bi (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) +
        Airy.BiD (ν ^ (2 / 3 : ℝ) * unifZeta z) * ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z))| ≤
      C / ν ^ (2 * n) * (2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) *
        ν ^ (-(2 / 3 : ℝ)) * envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z)) := by
  obtain ⟨C, h⟩ := dlmf_10_20_8_q n
  exact ⟨C, fun ν hν z hz h1 => by rw [dlmf_10_20_7_pref hz h1]; exact h ν hν z hz⟩

/-! ### Hankel functions -/

theorem deriv_besselJ_real (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselJ ν) x = ((besselJrD ν x : ℝ) : ℂ) :=
  Complex.ext (by simp [besselJrD]) (by simp [deriv_besselJ_ofReal_im ν hx])

theorem deriv_besselY_real (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselY ν) x = ((besselYrD ν x : ℝ) : ℂ) :=
  Complex.ext (by simp [besselYrD]) (by simp [deriv_besselY_ofReal_im ν hx])

theorem deriv_hankelH1_real (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1 ν) x = ((besselJrD ν x : ℝ) : ℂ) + I * ((besselYrD ν x : ℝ) : ℂ) :=
  Complex.ext (by simp [deriv_hankelH1_ofReal_re ν hx, besselJrD])
    (by simp [deriv_hankelH1_ofReal_im ν hx, besselYrD])

theorem deriv_hankelH2_real (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2 ν) x = conj (deriv (hankelH1 ν) x) := by
  rw [deriv_hankelH2 ν (ofReal_mem_slitPlane_pos hx), deriv_besselJ_real ν hx,
    deriv_besselY_real ν hx, deriv_hankelH1_real ν hx, map_add, map_mul, conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal]
  ring

theorem cexp_four_pi_thirds :
    -(2 * cexp (-(π * I / 3))) = 2 * cexp (-(2 * π * I / 3)) * cexp (-(2 * π * I / 3)) := by
  rw [mul_assoc, ← Complex.exp_add, show -(2 * π * I / 3) + -(2 * π * I / 3) =
    -(π * I / 3) + -(π * I) by ring, Complex.exp_add, Complex.exp_neg (π * I),
    Complex.exp_pi_mul_I]
  ring

theorem cexp_pi_thirds_mul_hω :
    -(2 * cexp (-(π * I / 3)) * hω) = 2 * cexp (-(2 * π * I / 3)) := by
  rw [hω, mul_assoc, ← Complex.exp_add, show -(π * I / 3) + 2 * π * I / 3 =
    -(2 * π * I / 3) + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- **DLMF 10.20.9, `H^{(1)′}`** (all `z > 0`, `(4/z)((1 − z²)/(4ζ))^{1/4} = 2(√2/z)q^{−1/2}`):
`H^{(1)′}_ν(νz) = 2e^{−2πi/3}(√2/z)q^{−1/2}(e^{−2πi/3}Ai(e^{2πi/3}ν^{2/3}ζ)ν^{−4/3}∑C_kν^{−2k} +
Ai′(e^{2πi/3}ν^{2/3}ζ)ν^{−2/3}∑D_kν^{−2k}) + O(ν^{−2n})(√2/z)q^{−1/2}ν^{−2/3}(env Ai′ + env Bi′)`. -/
theorem dlmf_10_20_9_H1_q (n : ℕ) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    ‖deriv (hankelH1 ν) ((ν * z : ℝ) : ℂ) - 2 * cexp (-(2 * π * I / 3)) *
      ((√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (cexp (-(2 * π * I / 3)) * airyAi (hω * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) : ℝ) : ℂ) +
        airyAiD (hω * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z) : ℝ) : ℂ))‖ ≤
      C / ν ^ (2 * n) * (√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) *
        (envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z) + envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z))) := by
  obtain ⟨C₁, ν₀, hν₀, hJ⟩ := dlmf_10_20_7_q n
  obtain ⟨C₂, hY⟩ := dlmf_10_20_8_q n
  refine ⟨|C₁| + |C₂|, ν₀, hν₀, fun ν hν z hz => ?_⟩
  have hν1 : 1 ≤ ν := hν₀.trans hν
  have hν0 : 0 < ν := by linarith
  have j := hJ ν hν z hz
  have y := hY ν hν1 z hz
  set ζ := unifZeta z
  set x := ν ^ (2 / 3 : ℝ) * ζ
  set P := √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ))
  set SC := ν ^ (-(4 / 3 : ℝ)) * sumC ν n ζ
  set SD := ν ^ (-(2 / 3 : ℝ)) * sumD ν n ζ
  set rJ := besselJrD ν (ν * z) + P * (Airy.Ai x * ν ^ (-(4 / 3 : ℝ)) * sumC ν n ζ +
    Airy.AiD x * ν ^ (-(2 / 3 : ℝ)) * sumD ν n ζ)
  set rY := besselYrD ν (ν * z) - P * (Airy.Bi x * ν ^ (-(4 / 3 : ℝ)) * sumC ν n ζ +
    Airy.BiD x * ν ^ (-(2 / 3 : ℝ)) * sumD ν n ζ)
  have hpos : 0 < ν * z := mul_pos hν0 hz
  have L := airy_lower x
  have LD := airy_lower_deriv x
  have key : deriv (hankelH1 ν) ((ν * z : ℝ) : ℂ) - 2 * cexp (-(2 * π * I / 3)) * (P : ℂ) *
      (cexp (-(2 * π * I / 3)) * airyAi (hω * x) * (SC : ℂ) + airyAiD (hω * x) * (SD : ℂ)) =
      (rJ : ℂ) + I * (rY : ℂ) := by
    rw [deriv_hankelH1_real ν hpos, mul_comm hω]
    have e1 := cexp_four_pi_thirds
    have e2 := cexp_pi_thirds_mul_hω
    simp only [rJ, rY, SC, SD]
    push_cast
    linear_combination (-(P : ℂ) * ((ν ^ (-(4 / 3 : ℝ)) : ℝ) * (sumC ν n ζ : ℂ))) * L -
      ((P : ℂ) * ((ν ^ (-(2 / 3 : ℝ)) : ℝ) * (sumD ν n ζ : ℂ))) * LD -
      -((P : ℂ) * airyAi (↑x * hω) * ((ν ^ (-(4 / 3 : ℝ)) : ℝ) * (sumC ν n ζ : ℂ))) * e1 +
      ((P : ℂ) * airyAiD (↑x * hω) * ((ν ^ (-(2 / 3 : ℝ)) : ℝ) * (sumD ν n ζ : ℂ))) * e2
  rw [key]
  have hq := unifQ_pos ζ
  have hE : 0 ≤ √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) := by positivity
  have hA := envAiD_nonneg x
  have hB := envBiD_nonneg x
  have hp : 0 < ν ^ (2 * n) := pow_pos hν0 _
  calc ‖(rJ : ℂ) + I * (rY : ℂ)‖ ≤ |rJ| + |rY| := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ C₁ / ν ^ (2 * n) * (√2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) * envAiD x) +
        C₂ / ν ^ (2 * n) * (√2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) * envBiD x) :=
        add_le_add j y
    _ ≤ |C₁| / ν ^ (2 * n) * (√2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) * envAiD x) +
        |C₂| / ν ^ (2 * n) * (√2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) * envBiD x) := by
        gcongr <;> exact le_abs_self _
    _ ≤ _ := by
        set Q := √2 / z * unifQ ζ ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ))
        have hx : 0 ≤ |C₁| / ν ^ (2 * n) * (Q * envBiD x) + |C₂| / ν ^ (2 * n) * (Q * envAiD x) := by
          positivity
        have e : (|C₁| + |C₂|) / ν ^ (2 * n) * (Q * (envAiD x + envBiD x)) =
            |C₁| / ν ^ (2 * n) * (Q * envAiD x) + |C₂| / ν ^ (2 * n) * (Q * envBiD x) +
            (|C₁| / ν ^ (2 * n) * (Q * envBiD x) + |C₂| / ν ^ (2 * n) * (Q * envAiD x)) := by ring
        rw [e]; linarith

theorem conj_cexp_neg_two_pi_thirds : conj (cexp (-(2 * π * I / 3))) = cexp (2 * π * I / 3) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_ofNat]
  ring

theorem conj_cexp_two_pi_thirds : conj (cexp (2 * π * I / 3)) = cexp (-(2 * π * I / 3)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_ofNat]
  ring

/-- **DLMF 10.20.9, `H^{(2)′}`**: the conjugate of `dlmf_10_20_9_H1_q`. -/
theorem dlmf_10_20_9_H2_q (n : ℕ) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z →
    ‖deriv (hankelH2 ν) ((ν * z : ℝ) : ℂ) - 2 * cexp (2 * π * I / 3) *
      ((√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (cexp (2 * π * I / 3) * airyAi (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) : ℝ) : ℂ) +
        airyAiD (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z) : ℝ) : ℂ))‖ ≤
      C / ν ^ (2 * n) * (√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) *
        (envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z) + envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z))) := by
  obtain ⟨C, ν₀, hν₀, h⟩ := dlmf_10_20_9_H1_q n
  refine ⟨C, ν₀, hν₀, fun ν hν z hz => ?_⟩
  have hpos : 0 < ν * z := mul_pos (by linarith) hz
  refine le_trans (le_of_eq ?_) (h ν hν z hz)
  rw [deriv_hankelH2_real ν hpos, ← Complex.norm_conj, show hω = cexp (2 * π * I / 3) from rfl]
  congr 1
  simp only [map_sub, map_mul, map_add, map_ofNat, Complex.conj_ofReal, conj_cexp_neg_two_pi_thirds,
    conj_cexp_two_pi_thirds, ← airyAi_conj, ← airyAiD_conj, conj_conj]

/-- **DLMF 10.20.9** (`z ≠ 1`, DLMF's prefactor `(4e^{∓2πi/3}/z)((1 − z²)/(4ζ))^{1/4}`). -/
theorem dlmf_10_20_9 (n : ℕ) : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℝ, 0 < z → z ≠ 1 →
    ‖deriv (hankelH1 ν) ((ν * z : ℝ) : ℂ) - 4 * cexp (-(2 * π * I / 3)) / z *
      (((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) : ℝ) *
      (cexp (-(2 * π * I / 3)) * airyAi (cexp (2 * π * I / 3) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) : ℝ) : ℂ) +
        airyAiD (cexp (2 * π * I / 3) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z) : ℝ) : ℂ))‖ ≤
      C / ν ^ (2 * n) * (2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) *
        ν ^ (-(2 / 3 : ℝ)) *
        (envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z) + envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z))) ∧
    ‖deriv (hankelH2 ν) ((ν * z : ℝ) : ℂ) - 4 * cexp (2 * π * I / 3) / z *
      (((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) : ℝ) *
      (cexp (2 * π * I / 3) * airyAi (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(4 / 3 : ℝ)) * sumC ν n (unifZeta z) : ℝ) : ℂ) +
        airyAiD (cexp (-(2 * π * I / 3)) * (ν ^ (2 / 3 : ℝ) * unifZeta z : ℝ)) *
          ((ν ^ (-(2 / 3 : ℝ)) * sumD ν n (unifZeta z) : ℝ) : ℂ))‖ ≤
      C / ν ^ (2 * n) * (2 / z * ((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) *
        ν ^ (-(2 / 3 : ℝ)) *
        (envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z) + envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z))) := by
  obtain ⟨C₁, ν₁, h₁, H1⟩ := dlmf_10_20_9_H1_q n
  obtain ⟨C₂, ν₂, h₂, H2⟩ := dlmf_10_20_9_H2_q n
  refine ⟨max |C₁| |C₂|, max ν₁ ν₂, le_max_of_le_left h₁, fun ν hν z hz h1 => ?_⟩
  have hν0 : 0 < ν := by linarith [le_max_left ν₁ ν₂, h₁]
  have hp := pow_pos hν0 (2 * n)
  have hpre := dlmf_10_20_7_pref hz h1
  have e4 : ∀ c : ℂ, 4 * c / z * (((1 - z ^ 2) / (4 * unifZeta z)) ^ (1 / 4 : ℝ) : ℝ) =
      2 * c * ((√2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := fun c => by
    rw [← hpre]; push_cast; field_simp; ring
  have hq := unifQ_pos (unifZeta z)
  have hE : 0 ≤ √2 / z * unifQ (unifZeta z) ^ (-(1 / 2 : ℝ)) * ν ^ (-(2 / 3 : ℝ)) *
      (envAiD (ν ^ (2 / 3 : ℝ) * unifZeta z) + envBiD (ν ^ (2 / 3 : ℝ) * unifZeta z)) := by
    have := envAiD_nonneg (ν ^ (2 / 3 : ℝ) * unifZeta z)
    have := envBiD_nonneg (ν ^ (2 / 3 : ℝ) * unifZeta z)
    positivity
  rw [hpre, e4, e4]
  constructor
  · have := H1 ν ((le_max_left _ _).trans hν) z hz
    rw [show hω = cexp (2 * π * I / 3) from rfl] at this
    refine this.trans ?_
    gcongr
    exact (le_abs_self _).trans (le_max_left _ _)
  · refine (H2 ν ((le_max_right _ _).trans hν) z hz).trans ?_
    gcongr
    exact (le_abs_self _).trans (le_max_right _ _)

end Azurite.DLMF
