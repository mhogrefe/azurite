/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10AiryAlg

@[expose] public section

/-!
# DLMF §12.10(vii): the coefficient functions `𝒜`, `ℬ`, `𝒞`, `𝒟` and their expansions

`pcfAe`, `pcfBe`, `pcfCe`, `pcfDe` are the exact coefficient functions, defined for all complex `t`, `ζ`, `φ` by the inversion of 12.10.35–12.10.38 (`pcf_airy_repr`). Under the relations
`LGAiry` they are the solutions of the linear system of `Section10AiryAlg` (`pcfAe_eq`, …), and with a uniform bound for `1/ξ` they have uniform expansions in `μ^{−4}`
(`exists_pcfAe_bound`) with the coefficients `lgConv`.
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-- The relations between `t`, `ζ`, `φ`. -/
structure LGAiry (t ζ φ : ℂ) : Prop where
  ζ_ne : ζ ≠ 0
  φ_ne : φ ≠ 0
  ρ_ne : lgρ 1 t ≠ 0
  arg_nonneg : 0 ≤ arg ζ
  xi : 2 / 3 * ζ ^ (3 / 2 : ℂ) = lgξ 1 t
  rho : φ * lgρ 1 t = ζ ^ (1 / 4 : ℂ)

/-- `μ^{4/3}ζ`. -/
noncomputable def pcfy (μ : ℝ) (ζ : ℂ) : ℂ := ((μ ^ (4 / 3 : ℝ) : ℝ) : ℂ) * ζ
/-- `2π^{½}μ^{⅓}g(μ)φ`. -/
noncomputable def pcfK (μ : ℝ) (φ : ℂ) : ℂ := 2 * √π * (μ ^ (1 / 3 : ℝ) : ℝ) * pcfg μ * φ
/-- `(2π)^{½}μ^{⅔}g(μ)/φ`. -/
noncomputable def pcfK₂ (μ : ℝ) (φ : ℂ) : ℂ := √(2 * π) * (μ ^ (2 / 3 : ℝ) : ℝ) * pcfg μ / φ

noncomputable def pcfAe (μ : ℝ) (t ζ φ : ℂ) : ℂ := π * (pcfUμ μ t * airyBiD (pcfy μ ζ) - pcfVμ μ t * airyAiD (pcfy μ ζ)) / pcfK μ φ
noncomputable def pcfBe (μ : ℝ) (t ζ φ : ℂ) : ℂ := (μ ^ (8 / 3 : ℝ) : ℝ) * (π * (pcfVμ μ t * airyAi (pcfy μ ζ) - pcfUμ μ t * airyBi (pcfy μ ζ)) / pcfK μ φ)
noncomputable def pcfCe (μ : ℝ) (t ζ φ : ℂ) : ℂ := (μ ^ (4 / 3 : ℝ) : ℝ) * (π * (pcfUDμ μ t * airyBiD (pcfy μ ζ) - pcfVDμ μ t * airyAiD (pcfy μ ζ)) / pcfK₂ μ φ)
noncomputable def pcfDe (μ : ℝ) (t ζ φ : ℂ) : ℂ := π * (pcfVDμ μ t * airyAi (pcfy μ ζ) - pcfUDμ μ t * airyBi (pcfy μ ζ)) / pcfK₂ μ φ

theorem pcfK_ne {μ : ℝ} (hμ : 0 < μ) {φ : ℂ} (hφ : φ ≠ 0) : pcfK μ φ ≠ 0 ∧ pcfK₂ μ φ ≠ 0 := by
  have h1 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h2 : ((μ ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have h3 : ((μ ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have h4 : ((pcfg μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pcfg_pos hμ).ne'
  have h5 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) h4) hφ, div_ne_zero (mul_ne_zero (mul_ne_zero h5 h3) h4) hφ⟩

/-- The exact representations behind 12.10.35–12.10.38. -/
theorem pcf_airy_repr {μ : ℝ} (hμ : 0 < μ) (t ζ : ℂ) {φ : ℂ} (hφ : φ ≠ 0) :
    pcfUμ μ t = pcfK μ φ * (airyAi (pcfy μ ζ) * pcfAe μ t ζ φ + airyAiD (pcfy μ ζ) / (μ ^ (8 / 3 : ℝ) : ℝ) * pcfBe μ t ζ φ) ∧
    pcfVμ μ t = pcfK μ φ * (airyBi (pcfy μ ζ) * pcfAe μ t ζ φ + airyBiD (pcfy μ ζ) / (μ ^ (8 / 3 : ℝ) : ℝ) * pcfBe μ t ζ φ) ∧
    pcfUDμ μ t = pcfK₂ μ φ * (airyAi (pcfy μ ζ) / (μ ^ (4 / 3 : ℝ) : ℝ) * pcfCe μ t ζ φ + airyAiD (pcfy μ ζ) * pcfDe μ t ζ φ) ∧
    pcfVDμ μ t = pcfK₂ μ φ * (airyBi (pcfy μ ζ) / (μ ^ (4 / 3 : ℝ) : ℝ) * pcfCe μ t ζ φ + airyBiD (pcfy μ ζ) * pcfDe μ t ζ φ) := by
  obtain ⟨h1, h2⟩ := pcfK_ne hμ hφ
  have h3 : ((μ ^ (8 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have h4 : ((μ ^ (4 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have hW := dlmf_9_2_7 (pcfy μ ζ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff hπ] at hW
  simp only [pcfAe, pcfBe, pcfCe, pcfDe]
  generalize pcfK μ φ = K at *
  generalize pcfK₂ μ φ = K₂ at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · linear_combination (-pcfUμ μ t) * hW
  · linear_combination (-pcfVμ μ t) * hW
  · linear_combination (-pcfUDμ μ t) * hW
  · linear_combination (-pcfVDμ μ t) * hW

section
variable {t ζ φ : ℂ} (h : LGAiry t ζ φ) {μ : ℝ} (hμ : 0 < μ)
include h hμ

theorem LGAiry.y_data : pcfy μ ζ ≠ 0 ∧ arg (pcfy μ ζ) = arg ζ ∧ airyZeta (pcfy μ ζ) = ((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t ∧ pcfy μ ζ ^ (1 / 4 : ℂ) = (μ ^ (1 / 3 : ℝ) : ℝ) * (φ * lgρ 1 t) := by
  have hm : 0 < μ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hμ _
  refine ⟨mul_ne_zero (ofReal_ne_zero.2 hm.ne') h.ζ_ne, arg_ofReal_mul hm _, ?_, ?_⟩
  · rw [airyZeta, pcfy, ofReal_mul_cpow hm.le, ← h.xi, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hm.le, ← Real.rpow_mul hμ.le,
      show (4 / 3 * (3 / 2) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  · rw [pcfy, ofReal_mul_cpow hm.le, h.rho, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hm.le, ← Real.rpow_mul hμ.le]; norm_num

/-- `𝒜`, `ζ^{½}ℬ/μ²`, `𝒟`, `𝒞/(μ²ζ^{½})` as solutions of the linear system, for either choice of the first pair. -/
theorem LGAiry.solve : (pcfAe μ t ζ φ = (pcfN0 μ t * airyNbD (pcfy μ ζ) + pcfNp μ t * airyNaD (pcfy μ ζ)) / 2 ∧
      pcfAe μ t ζ φ = (pcfNm μ t * airyNbD (pcfy μ ζ) + pcfNp μ t * airyNcD (pcfy μ ζ)) / 2) ∧
    (pcfBe μ t ζ φ * (φ * lgρ 1 t) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) * ((pcfNp μ t * airyNa (pcfy μ ζ) - pcfN0 μ t * airyNb (pcfy μ ζ)) / 2) ∧
      pcfBe μ t ζ φ * (φ * lgρ 1 t) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) * ((pcfNp μ t * airyNc (pcfy μ ζ) - pcfNm μ t * airyNb (pcfy μ ζ)) / 2)) ∧
    (pcfDe μ t ζ φ = (pcfN0D μ t * airyNb (pcfy μ ζ) + pcfNpD μ t * airyNa (pcfy μ ζ)) / 2 ∧
      pcfDe μ t ζ φ = (pcfNmD μ t * airyNb (pcfy μ ζ) + pcfNpD μ t * airyNc (pcfy μ ζ)) / 2) ∧
    (pcfCe μ t ζ φ = ((μ ^ 2 : ℝ) : ℂ) * (φ * lgρ 1 t) ^ 2 * ((pcfNpD μ t * airyNaD (pcfy μ ζ) - pcfN0D μ t * airyNbD (pcfy μ ζ)) / 2) ∧
      pcfCe μ t ζ φ = ((μ ^ 2 : ℝ) : ℂ) * (φ * lgρ 1 t) ^ 2 * ((pcfNpD μ t * airyNcD (pcfy μ ζ) - pcfNmD μ t * airyNbD (pcfy μ ζ)) / 2)) := by
  obtain ⟨hy, -, hZ, hq⟩ := h.y_data hμ
  have hφ := h.φ_ne
  have hρ := h.ρ_ne
  have hg : ((pcfg μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pcfg_pos hμ).ne'
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  -- powers of `m = μ^{⅓}`
  set m : ℂ := ((μ ^ (1 / 3 : ℝ) : ℝ) : ℂ) with hm
  have hm0 : m ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have mp (x : ℝ) (k : ℕ) (hx : x = 1 / 3 * k) : ((μ ^ x : ℝ) : ℂ) = m ^ k := by rw [hm, ← ofReal_pow, ← Real.rpow_mul_natCast hμ.le, hx]
  have hμm : (μ : ℂ) = m ^ 3 := by rw [← mp 1 3 (by norm_num), Real.rpow_one]
  have hE : cexp (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) * cexp (-(((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hpp : (π : ℂ) = ((√π : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hsp : ((√(2 * π) : ℝ) : ℂ) = (√2 : ℝ) * (√π : ℝ) := by rw [← ofReal_mul, Real.sqrt_mul two_pos.le]
  simp only [pcfAe, pcfBe, pcfCe, pcfDe, pcfK, pcfK₂, pcfN0, pcfNp, pcfNm, pcfN0D, pcfNpD, pcfNmD, airyNa, airyNaD, airyNb, airyNbD, airyNc, airyNcD, hZ, hq, hsp]
  rw [mp (8 / 3) 8 (by norm_num), mp (4 / 3) 4 (by norm_num), mp (2 / 3) 2 (by norm_num), hpp, ofReal_pow μ, hμm]
  rw [ofReal_pow μ, hμm] at hE
  have hE1 := left_ne_zero_of_mul_eq_one hE
  have hE' : cexp (-((m ^ 3) ^ 2 * lgξ 1 t)) = (cexp ((m ^ 3) ^ 2 * lgξ 1 t))⁻¹ := Complex.exp_neg _
  rw [hE']
  generalize cexp ((m ^ 3) ^ 2 * lgξ 1 t) = E at *
  generalize airyAi (pcfy μ ζ) = a
  generalize airyAiD (pcfy μ ζ) = a'
  generalize airyBi (pcfy μ ζ) = b
  generalize airyBiD (pcfy μ ζ) = b'
  generalize pcfUμ μ t = U
  generalize pcfVμ μ t = V
  generalize pcfUDμ μ t = U'
  generalize pcfVDμ μ t = V'
  generalize lgρ 1 t = ρ at *
  generalize ((√π : ℝ) : ℂ) = p at *
  generalize ((√2 : ℝ) : ℂ) = s at *
  generalize ((pcfg μ : ℝ) : ℂ) = g at *
  have hI2 : I ^ 2 = -1 := I_sq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp; ring
  · field_simp; ring_nf; simp only [hI2]; ring
  · field_simp; ring
  · field_simp; ring_nf; simp only [hI2]; ring
  · field_simp; ring_nf; simp only [hs]
  · field_simp; ring_nf; simp only [hs, hI2]; ring
  · field_simp; ring_nf; simp only [hs]
  · field_simp; ring_nf; simp only [hs, hI2]; ring

end

/-! ### The coefficients and the expansions -/

/-- `Qₛ(p)`, `Vₛ(p)`, `uₛ/ξˢ`, `vₛ/ξˢ`. -/
noncomputable def lgcQ (t : ℂ) (s : ℕ) : ℂ := aeval (lgp 1 t) (lgQ s)
noncomputable def lgcV (t : ℂ) (s : ℕ) : ℂ := aeval (lgp 1 t) (lgDer lgQ s)
noncomputable def lgcu (t : ℂ) (s : ℕ) : ℂ := (airyU s : ℂ) / lgξ 1 t ^ s
noncomputable def lgcv (t : ℂ) (s : ℕ) : ℂ := (airyV s : ℂ) / lgξ 1 t ^ s

/-- The coefficients of 12.10.42, 12.10.46 without the factors `ζ^{±½}`: `Aₛ`, `−ζ^{½}Bₛ`, `−ζ^{−½}Cₛ`, `Dₛ`. -/
noncomputable def pcfcoA (s : ℕ) (t : ℂ) : ℂ := lgConv (lgcQ t) (lgcv t) (2 * s)
noncomputable def pcfcoB (s : ℕ) (t : ℂ) : ℂ := lgConv (lgcQ t) (lgcu t) (2 * s + 1)
noncomputable def pcfcoC (s : ℕ) (t : ℂ) : ℂ := lgConv (lgcV t) (lgcv t) (2 * s + 1)
noncomputable def pcfcoD (s : ℕ) (t : ℂ) : ℂ := lgConv (lgcV t) (lgcu t) (2 * s)

theorem parity_sums (c : ℕ → ℂ) (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    ∑ s ∈ Finset.range (2 * n + 1), (1 + (-1) ^ s) / 2 * c s / u ^ s = ∑ s ∈ Finset.range n, c (2 * s) / u ^ (2 * s) + c (2 * n) / u ^ (2 * n) ∧
    u * ∑ s ∈ Finset.range (2 * n + 1), ((-1) ^ s - 1) / 2 * c s / u ^ s = -∑ s ∈ Finset.range n, c (2 * s + 1) / u ^ (2 * s) := by
  have h1 (s : ℕ) : ((-1 : ℂ)) ^ (2 * s) = 1 := by rw [pow_mul]; simp
  constructor
  · rw [Finset.sum_range_succ, pcf_sum_two_mul, h1 n]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_succ (-1 : ℂ), h1]; ring
    · ring
  · rw [Finset.sum_range_succ, pcf_sum_two_mul, h1 n, mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [sub_self, zero_div, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_succ (-1 : ℂ), h1, pow_succ u]; field_simp; ring

/-- The uniform expansions of `𝒜`, `ℬ`, `𝒞`, `𝒟` from those of `Section10Upper`. -/
theorem exists_pcfAe_bound (n : ℕ) {R X C₀ : ℝ} (hX : 0 ≤ X) (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : ℝ) (t ζ φ : ℂ), 0 < μ → 1 ≤ μ ^ 2 → LGAiry t ζ φ →
    ‖lgp 1 t‖ ≤ R → ‖lgξ 1 t‖⁻¹ ≤ X →
    (arg ζ ≤ 11 * π / 12 ∧ ‖pcfN0 μ t - lgS lgQ 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ C₀ / (μ ^ 2) ^ (2 * n + 1) ∧
        ‖pcfN0D μ t - lgS (lgDer lgQ) 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ C₀ / (μ ^ 2) ^ (2 * n + 1) ∨
      π / 2 ≤ arg ζ ∧ ‖pcfNm μ t - lgS lgQ 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ C₀ / (μ ^ 2) ^ (2 * n + 1) ∧
        ‖pcfNmD μ t - lgS (lgDer lgQ) 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ C₀ / (μ ^ 2) ^ (2 * n + 1)) →
    ‖pcfNp μ t - lgS lgQ (-1) (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ C₀ / (μ ^ 2) ^ (2 * n + 1) →
    ‖pcfNpD μ t - lgS (lgDer lgQ) (-1) (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ C₀ / (μ ^ 2) ^ (2 * n + 1) →
    ‖pcfAe μ t ζ φ - ∑ s ∈ Finset.range n, pcfcoA s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfBe μ t ζ φ * (φ * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfCe μ t ζ φ + (φ * lgρ 1 t) ^ 2 * ∑ s ∈ Finset.range n, pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ ‖φ * lgρ 1 t‖ ^ 2 * (C / (μ ^ 2) ^ (2 * n)) ∧
    ‖pcfDe μ t ζ φ - ∑ s ∈ Finset.range n, pcfcoD s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  set m := 2 * n + 1 with hm
  obtain ⟨C₁, hC₁, hN⟩ := exists_airyN_bound (2 * n)
  -- a common bound for the coefficients
  choose B hB0 hB using fun s => exists_aeval_bound (lgQ s) R
  choose B' hB'0 hB' using fun s => exists_aeval_bound (lgDer lgQ s) R
  set A := ∑ s ∈ Finset.range m, (B s + B' s + |airyU s| * X ^ s + |airyV s| * X ^ s) with hA
  have hterm (s : ℕ) : 0 ≤ B s + B' s + |airyU s| * X ^ s + |airyV s| * X ^ s := by have := hB0 s; have := hB'0 s; positivity
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ => hterm s
  have hAs (s : ℕ) (hs : s < m) : B s + B' s + |airyU s| * X ^ s + |airyV s| * X ^ s ≤ A := Finset.single_le_sum (fun s _ => hterm s) (Finset.mem_range.2 hs)
  set ε := C₀ + C₁ * X ^ m with hε
  have hε0 : 0 ≤ ε := by positivity
  set C := (m : ℝ) ^ 2 * A ^ 2 + 2 * (m * A) * ε + ε ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C + m * (A * A), by positivity, fun μ t ζ φ hμ hu h hp hξ hNc hNp hNpD => ?_⟩
  have hu0 : 0 < μ ^ 2 := by positivity
  have huc : ((μ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
  obtain ⟨hy, harg, hZ, -⟩ := h.y_data hμ
  have hξ0 : lgξ 1 t ≠ 0 := by
    rw [← h.xi]; exact mul_ne_zero (by norm_num) fun h0 => h.ζ_ne ((cpow_eq_zero_iff _ _).1 h0).1
  have qb (s : ℕ) (hs : s < m) : ‖lgcQ t s‖ ≤ A ∧ ‖lgcV t s‖ ≤ A ∧ ‖lgcu t s‖ ≤ A ∧ ‖lgcv t s‖ ≤ A := by
    have h0 := hAs s hs
    have b1 := hB0 s; have b2 := hB'0 s
    have b3 : 0 ≤ |airyU s| * X ^ s := by positivity
    have b4 : 0 ≤ |airyV s| * X ^ s := by positivity
    have w (a : ℝ) : ‖(a : ℂ) / lgξ 1 t ^ s‖ ≤ |a| * X ^ s := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hξ s) (abs_nonneg a)
    exact ⟨(hB s _ hp).trans (by linarith), (hB' s _ hp).trans (by linarith), (w _).trans (by linarith), (w _).trans (by linarith)⟩
  -- the Airy functions in powers of `1/μ²`
  have hZe : C₁ / ‖airyZeta (pcfy μ ζ)‖ ^ m ≤ ε / (μ ^ 2) ^ m := by
    rw [hZ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le, mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, ← inv_pow ‖lgξ 1 t‖, mul_left_comm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hξ m) hC₁
    rw [hε]; linarith
  have hsum (a : ℕ → ℝ) (σ : ℂ) : ∑ k ∈ Finset.range m, σ ^ k * (a k : ℂ) / airyZeta (pcfy μ ζ) ^ k = ∑ k ∈ Finset.range m, σ ^ k * ((a k : ℂ) / lgξ 1 t ^ k) / ((μ ^ 2 : ℝ) : ℂ) ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [hZ, mul_pow]; field_simp
  have hsum1 (a : ℕ → ℝ) : ∑ k ∈ Finset.range m, (a k : ℂ) / airyZeta (pcfy μ ζ) ^ k = ∑ k ∈ Finset.range m, ((a k : ℂ) / lgξ 1 t ^ k) / ((μ ^ 2 : ℝ) : ℂ) ^ k := by
    simpa using hsum a 1
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hN _ hy (by rw [harg]; exact h.arg_nonneg)
  rw [hsum1] at n1 n2
  have hle : C₀ / (μ ^ 2) ^ m ≤ ε / (μ ^ 2) ^ m := by
    have h0 : 0 ≤ C₁ * X ^ m := by positivity
    exact div_le_div_of_nonneg_right (by rw [hε]; linarith) (by positivity)
  have hS1 (P : ℕ → ℚ[X]) : lgS P 1 m (μ ^ 2) (lgp 1 t) = ∑ s ∈ Finset.range m, aeval (lgp 1 t) (P s) / ((μ ^ 2 : ℝ) : ℂ) ^ s := Finset.sum_congr rfl fun s _ => by rw [one_pow, one_mul]
  obtain ⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, ⟨s3, s3'⟩, ⟨s4, s4'⟩⟩ := h.solve hμ
  -- choose the first pair
  obtain ⟨N, x, N', x', a1, a2, a3, a4, e1, e2, e3, e4⟩ : ∃ N x N' x' : ℂ, ‖N - ∑ s ∈ Finset.range m, lgcQ t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧
      ‖x - ∑ s ∈ Finset.range m, (-1) ^ s * lgcu t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧ ‖N' - ∑ s ∈ Finset.range m, lgcV t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧
      ‖x' - ∑ s ∈ Finset.range m, (-1) ^ s * lgcv t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧
      pcfAe μ t ζ φ = (N * airyNbD (pcfy μ ζ) + pcfNp μ t * x') / 2 ∧ pcfBe μ t ζ φ * (φ * lgρ 1 t) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) * ((pcfNp μ t * x - N * airyNb (pcfy μ ζ)) / 2) ∧
      pcfDe μ t ζ φ = (N' * airyNb (pcfy μ ζ) + pcfNpD μ t * x) / 2 ∧ pcfCe μ t ζ φ = ((μ ^ 2 : ℝ) : ℂ) * (φ * lgρ 1 t) ^ 2 * ((pcfNpD μ t * x' - N' * airyNbD (pcfy μ ζ)) / 2) := by
    rcases hNc with ⟨ha, k1, k2⟩ | ⟨ha, k1, k2⟩
    · obtain ⟨c1, c2⟩ := n3 (by rw [harg]; exact ha)
      rw [hsum] at c1 c2
      rw [hS1] at k1 k2
      exact ⟨_, _, _, _, k1.trans hle, c1.trans hZe, k2.trans hle, c2.trans hZe, s1, s2, s3, s4⟩
    · obtain ⟨c1, c2⟩ := n4 (by rw [harg]; exact ha)
      rw [hsum] at c1 c2
      rw [hS1] at k1 k2
      exact ⟨_, _, _, _, k1.trans hle, c1.trans hZe, k2.trans hle, c2.trans hZe, s1', s2', s3', s4'⟩
  have hQ (i : ℕ) (hi : i < m) := (qb i hi).1
  have hV (i : ℕ) (hi : i < m) := (qb i hi).2.1
  have hu' (i : ℕ) (hi : i < m) := (qb i hi).2.2.1
  have hv (i : ℕ) (hi : i < m) := (qb i hi).2.2.2
  have r1 := (lg_combine hu hA0 hε0 hQ hv a1 (hNp.trans hle) a4 (n2.trans hZe)).1
  have r2 := (lg_combine hu hA0 hε0 hQ hu' a1 (hNp.trans hle) a2 (n1.trans hZe)).2
  have r3 := (lg_combine hu hA0 hε0 hV hu' a3 (hNpD.trans hle) a2 (n1.trans hZe)).1
  have r4 := (lg_combine hu hA0 hε0 hV hv a3 (hNpD.trans hle) a4 (n2.trans hZe)).2
  rw [← e1, (parity_sums _ n huc).1] at r1
  rw [← e3, (parity_sums _ n huc).1] at r3
  have hconv (q w : ℕ → ℂ) (hq : ∀ i < m, ‖q i‖ ≤ A) (hw : ∀ i < m, ‖w i‖ ≤ A) : ‖lgConv q w (2 * n) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * n)‖ ≤ m * (A * A) / (μ ^ 2) ^ (2 * n) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * A) fun p hp => ?_).trans_eq (by rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul]))
    have := Finset.mem_antidiagonal.1 hp
    rw [norm_mul]; exact mul_le_mul (hq _ (by omega)) (hw _ (by omega)) (norm_nonneg _) hA0
  have hCu : C / (μ ^ 2) ^ m ≤ C / (μ ^ 2) ^ (2 * n) := div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_right₀ hu (by omega))
  have hCu' : μ ^ 2 * (C / (μ ^ 2) ^ m) = C / (μ ^ 2) ^ (2 * n) := by rw [hm, pow_succ]; field_simp; ring
  have hCC : C / (μ ^ 2) ^ (2 * n) ≤ (C + m * (A * A)) / (μ ^ 2) ^ (2 * n) := by
    have h0 : 0 ≤ (m : ℝ) * (A * A) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have even {F : ℂ} {q w : ℕ → ℂ} (hq : ∀ i < m, ‖q i‖ ≤ A) (hw : ∀ i < m, ‖w i‖ ≤ A)
      (hF : ‖F - (∑ s ∈ Finset.range n, lgConv q w (2 * s) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) + lgConv q w (2 * n) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * n))‖ ≤ C / (μ ^ 2) ^ m) :
      ‖F - ∑ s ∈ Finset.range n, lgConv q w (2 * s) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ (C + m * (A * A)) / (μ ^ 2) ^ (2 * n) := by
    have e : F - ∑ s ∈ Finset.range n, lgConv q w (2 * s) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) = (F - (∑ s ∈ Finset.range n, lgConv q w (2 * s) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) +
      lgConv q w (2 * n) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * n))) + lgConv q w (2 * n) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * n) := by ring
    rw [e, add_div]
    exact (norm_add_le _ _).trans (add_le_add (hF.trans hCu) (hconv q w hq hw))
  have odd {F : ℂ} {q w : ℕ → ℂ} (hF : ‖F - ∑ s ∈ Finset.range m, ((-1) ^ s - 1) / 2 * lgConv q w s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ C / (μ ^ 2) ^ m) :
      ‖((μ ^ 2 : ℝ) : ℂ) * F + ∑ s ∈ Finset.range n, lgConv q w (2 * s + 1) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ (C + m * (A * A)) / (μ ^ 2) ^ (2 * n) := by
    have e : ((μ ^ 2 : ℝ) : ℂ) * F + ∑ s ∈ Finset.range n, lgConv q w (2 * s + 1) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
        ((μ ^ 2 : ℝ) : ℂ) * (F - ∑ s ∈ Finset.range m, ((-1) ^ s - 1) / 2 * lgConv q w s / ((μ ^ 2 : ℝ) : ℂ) ^ s) := by
      rw [mul_sub, (parity_sums _ n huc).2]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    exact ((mul_le_mul_of_nonneg_left hF hu0.le).trans_eq hCu').trans hCC
  refine ⟨even hQ hv r1, ?_, ?_, even hV hu' r3⟩
  · rw [e2]; exact odd r2
  · have := odd r4
    rw [e4, show ((μ ^ 2 : ℝ) : ℂ) * (φ * lgρ 1 t) ^ 2 * ((pcfNpD μ t * x' - N' * airyNbD (pcfy μ ζ)) / 2) + (φ * lgρ 1 t) ^ 2 * ∑ s ∈ Finset.range n, pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
      (φ * lgρ 1 t) ^ 2 * (((μ ^ 2 : ℝ) : ℂ) * ((pcfNpD μ t * x' - N' * airyNbD (pcfy μ ζ)) / 2) + ∑ s ∈ Finset.range n, pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) by ring, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left this (by positivity)

end Azurite.DLMF
