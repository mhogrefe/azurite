/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14AiryLine
public import Azurite.Texts.DLMF.Chapter12.Section10Airy

@[expose] public section

/-!
# DLMF 12.14.32, 12.14.33: expansions of `W(½μ², ±μt√2)` in Airy functions, uniform for `t ≥ −1 + δ`

With `Y = −μ^{4/3}ζ` the exact coefficient functions `𝒜`, `ℬ` are defined by `U = K(Ai(Y)𝒜 + Ai′(Y)μ^{−8/3}ℬ)`, `V = K(Bi(Y)𝒜 + Bi′(Y)μ^{−8/3}ℬ)`, `K = 2π^{½}μ^{⅓}φ(ζ)`, where
`U`, `V` are the multiples of `W(½μ², −μt√2)`, `W(½μ², μt√2)` of `Section14AiryLine`. This is the linear system of `Section10AiryAlg` after conjugation: in the upper half plane `Ȳ` has
`0 ≤ ph Ȳ ≤ π`. The coefficients are `(−1)ˢAₛ(ζ)`, `(−1)ˢBₛ(ζ)` with `Aₛ`, `Bₛ` from 12.10.42; they are extended to `t = 1` by `exists_coeff_extension`.
-/

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Algebra -/

/-- Even and odd parts of the products, `lg_combine` with `2n + 1` terms. -/
theorem lg_even_odd {q w : ℕ → ℂ} {n : ℕ} {A ε u : ℝ} (hu : 1 ≤ u) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hq : ∀ i < 2 * n + 1, ‖q i‖ ≤ A) (hw : ∀ i < 2 * n + 1, ‖w i‖ ≤ A) {N P x b : ℂ}
    (h1 : ‖N - ∑ s ∈ Finset.range (2 * n + 1), q s / (u : ℂ) ^ s‖ ≤ ε / u ^ (2 * n + 1)) (h2 : ‖P - ∑ s ∈ Finset.range (2 * n + 1), (-1) ^ s * q s / (u : ℂ) ^ s‖ ≤ ε / u ^ (2 * n + 1))
    (h3 : ‖x - ∑ s ∈ Finset.range (2 * n + 1), (-1) ^ s * w s / (u : ℂ) ^ s‖ ≤ ε / u ^ (2 * n + 1)) (h4 : ‖b - ∑ s ∈ Finset.range (2 * n + 1), w s / (u : ℂ) ^ s‖ ≤ ε / u ^ (2 * n + 1)) :
    ‖(N * b + P * x) / 2 - ∑ s ∈ Finset.range n, lgConv q w (2 * s) / (u : ℂ) ^ (2 * s)‖ ≤ ((2 * n + 1 : ℕ) ^ 2 * A ^ 2 + 2 * ((2 * n + 1 : ℕ) * A) * ε + ε ^ 2 + (2 * n + 1 : ℕ) * (A * A)) / u ^ (2 * n) ∧
    ‖(u : ℂ) * ((P * x - N * b) / 2) + ∑ s ∈ Finset.range n, lgConv q w (2 * s + 1) / (u : ℂ) ^ (2 * s)‖ ≤
      ((2 * n + 1 : ℕ) ^ 2 * A ^ 2 + 2 * ((2 * n + 1 : ℕ) * A) * ε + ε ^ 2 + (2 * n + 1 : ℕ) * (A * A)) / u ^ (2 * n) := by
  have hu0 : 0 < u := by linarith
  have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
  obtain ⟨r1, r2⟩ := lg_combine hu hA hε hq hw h1 h2 h3 h4
  rw [(parity_sums _ n huc).1] at r1
  set m := 2 * n + 1 with hm
  set C := (m : ℝ) ^ 2 * A ^ 2 + 2 * (m * A) * ε + ε ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hmA : 0 ≤ (m : ℝ) * (A * A) := by positivity
  have hconv : ‖lgConv q w (2 * n) / (u : ℂ) ^ (2 * n)‖ ≤ m * (A * A) / u ^ (2 * n) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * A) fun p hp => ?_).trans_eq (by rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul]))
    have := Finset.mem_antidiagonal.1 hp
    rw [norm_mul]; exact mul_le_mul (hq _ (by omega)) (hw _ (by omega)) (norm_nonneg _) hA
  constructor
  · rw [show (N * b + P * x) / 2 - ∑ s ∈ Finset.range n, lgConv q w (2 * s) / (u : ℂ) ^ (2 * s) = ((N * b + P * x) / 2 - (∑ s ∈ Finset.range n, lgConv q w (2 * s) / (u : ℂ) ^ (2 * s) +
      lgConv q w (2 * n) / (u : ℂ) ^ (2 * n))) + lgConv q w (2 * n) / (u : ℂ) ^ (2 * n) by ring, add_div C]
    refine (norm_add_le _ _).trans (add_le_add (r1.trans ?_) hconv)
    exact div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_right₀ hu (by omega))
  · rw [show (u : ℂ) * ((P * x - N * b) / 2) + ∑ s ∈ Finset.range n, lgConv q w (2 * s + 1) / (u : ℂ) ^ (2 * s) =
        (u : ℂ) * ((P * x - N * b) / 2 - ∑ s ∈ Finset.range m, ((-1) ^ s - 1) / 2 * lgConv q w s / (u : ℂ) ^ s) by rw [mul_sub, (parity_sums _ n huc).2]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    refine (mul_le_mul_of_nonneg_left r2 hu0.le).trans ?_
    rw [show u * (C / u ^ m) = C / u ^ (2 * n) by rw [hm, pow_succ]; field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem airy_conj (z : ℂ) : (airyAi (conj z) = conj (airyAi z) ∧ airyAiD (conj z) = conj (airyAiD z)) ∧ airyBi (conj z) = conj (airyBi z) ∧ airyBiD (conj z) = conj (airyBiD z) :=
  ⟨⟨airyAi_conj z, airyAiD_conj z⟩, airyBi_conj z, airyBiD_conj z⟩

/-- `2π^{½}μ^{⅓}φ`. -/
noncomputable def pcfWK (μ : ℝ) (φ : ℂ) : ℂ := 2 * √π * (μ ^ (1 / 3 : ℝ) : ℝ) * φ
noncomputable def pcfWAe (μ : ℝ) (t ζ φ : ℂ) : ℂ := π * (pcfWUc μ t * airyBiD (-pcfy μ ζ) - pcfWVc μ t * airyAiD (-pcfy μ ζ)) / pcfWK μ φ
noncomputable def pcfWBe (μ : ℝ) (t ζ φ : ℂ) : ℂ := (μ ^ (8 / 3 : ℝ) : ℝ) * (π * (pcfWVc μ t * airyAi (-pcfy μ ζ) - pcfWUc μ t * airyBi (-pcfy μ ζ)) / pcfWK μ φ)

theorem pcfWK_ne {μ : ℝ} (hμ : 0 < μ) {φ : ℂ} (hφ : φ ≠ 0) : pcfWK μ φ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero sqrt_pi_ne_zero) (ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne')) hφ

/-- The exact representations behind 12.14.32, 12.14.33. -/
theorem pcfW_airy_repr {μ : ℝ} (hμ : 0 < μ) (t ζ : ℂ) {φ : ℂ} (hφ : φ ≠ 0) :
    pcfWUc μ t = pcfWK μ φ * (airyAi (-pcfy μ ζ) * pcfWAe μ t ζ φ + airyAiD (-pcfy μ ζ) / (μ ^ (8 / 3 : ℝ) : ℝ) * pcfWBe μ t ζ φ) ∧
    pcfWVc μ t = pcfWK μ φ * (airyBi (-pcfy μ ζ) * pcfWAe μ t ζ φ + airyBiD (-pcfy μ ζ) / (μ ^ (8 / 3 : ℝ) : ℝ) * pcfWBe μ t ζ φ) := by
  have h1 := pcfWK_ne hμ hφ
  have h3 : ((μ ^ (8 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have hW := dlmf_9_2_7 (-pcfy μ ζ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff hπ] at hW
  simp only [pcfWAe, pcfWBe]
  generalize pcfWK μ φ = K at *
  refine ⟨?_, ?_⟩ <;> field_simp
  · linear_combination (-pcfWUc μ t) * hW
  · linear_combination (-pcfWVc μ t) * hW

section
variable {t ζ φ : ℂ} (h : LGAiry t ζ φ) {μ : ℝ} (hμ : 0 < μ)
include h hμ

/-- `Ȳ = −μ^{4/3}ζ̄`. -/
theorem LGAiry.y_conj_data : conj (-pcfy μ ζ) ≠ 0 ∧ arg (conj (-pcfy μ ζ)) = π - arg ζ ∧ airyZeta (conj (-pcfy μ ζ)) = conj (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t)) ∧
    conj (-pcfy μ ζ) ^ (1 / 4 : ℂ) = conj ((μ ^ (1 / 3 : ℝ) : ℝ) * (pcwω * (φ * lgρ 1 t))) := by
  have hπ := Real.pi_pos
  obtain ⟨hy, harg, hZ, hq⟩ := h.y_data hμ
  set y := pcfy μ ζ
  have h0 := h.arg_nonneg
  have h1 : conj (-y) ≠ 0 := (_root_.map_ne_zero _).2 (neg_ne_zero.2 hy)
  have him : (π * I + conj (log y)).im = π - arg ζ := by rw [Complex.add_im, conj_im, log_im, harg]; simp; ring
  have hl : log (conj (-y)) = π * I + conj (log y) := by
    have e : conj (-y) = cexp (π * I + conj (log y)) := by rw [Complex.exp_add, exp_pi_mul_I, Complex.exp_conj, Complex.exp_log hy, map_neg]; ring
    rw [e, Complex.log_exp] <;> rw [him] <;> linarith [arg_le_pi ζ]
  have hc (r : ℝ) : conj (-y) ^ (r : ℂ) = cexp (π * r * I) * conj (y ^ (r : ℂ)) := by
    rw [cpow_def_of_ne_zero h1, cpow_def_of_ne_zero hy, hl, ← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_ofReal]; congr 1; ring
  refine ⟨h1, by rw [← log_im, hl, him], ?_, ?_⟩
  · have h2 := hc (3 / 2)
    have e1 : cexp (π * ((3 / 2 : ℝ) : ℂ) * I) = -I := by
      rw [show (π : ℂ) * ((3 / 2 : ℝ) : ℂ) * I = π * I + π / 2 * I by push_cast; ring, Complex.exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]; ring
    rw [e1, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; rfl] at h2
    have h3 := congrArg conj hZ
    rw [airyZeta, map_mul] at h3
    have e2 : conj (2 / 3 : ℂ) = 2 / 3 := by simp [map_ofNat]
    rw [e2] at h3
    rw [airyZeta, h2, show ((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t) = I * (((μ ^ 2 : ℝ) : ℂ) * lgξ 1 t) by ring, map_mul conj I, conj_I, ← h3]; ring
  · have h2 := hc (1 / 4)
    have e1 : cexp (π * ((1 / 4 : ℝ) : ℂ) * I) = conj pcwω := by rw [pcwω_facts.2.2.2.2.1, ← pcwω_facts.2.2.2.1]; congr 1; push_cast; ring
    rw [e1, show ((1 / 4 : ℝ) : ℂ) = 1 / 4 by push_cast; rfl, hq] at h2
    rw [h2]; simp only [map_mul]; ring

/-- The linear system. -/
theorem LGAiry.solveW : (pcfWAe μ t ζ φ = (pcwω * lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t)) * pcfWUc μ t * conj (airyNbD (conj (-pcfy μ ζ))) +
        pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) * conj (airyNaD (conj (-pcfy μ ζ)))) / 2 ∧
      pcfWAe μ t ζ φ = (I * (pcwω * lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t - I * pcfWUc μ t) / 2) * conj (airyNbD (conj (-pcfy μ ζ))) +
        pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) * conj (airyNcD (conj (-pcfy μ ζ)))) / 2) ∧
    pcfWBe μ t ζ φ * (pcwω * (φ * lgρ 1 t)) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) * ((pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) *
        conj (airyNa (conj (-pcfy μ ζ))) - pcwω * lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t)) * pcfWUc μ t * conj (airyNb (conj (-pcfy μ ζ)))) / 2) ∧
      pcfWBe μ t ζ φ * (pcwω * (φ * lgρ 1 t)) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) * ((pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) *
        conj (airyNc (conj (-pcfy μ ζ))) - I * (pcwω * lgρ 1 t * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t - I * pcfWUc μ t) / 2) * conj (airyNb (conj (-pcfy μ ζ)))) / 2) := by
  obtain ⟨-, -, hZ, hq⟩ := h.y_conj_data hμ
  have hφ := h.φ_ne
  have hρ := h.ρ_ne
  have hω := pcwω_facts.1
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := airy_conj (-pcfy μ ζ)
  set m : ℂ := ((μ ^ (1 / 3 : ℝ) : ℝ) : ℂ) with hm
  have hm0 : m ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have mp (x : ℝ) (k : ℕ) (hx : x = 1 / 3 * k) : ((μ ^ x : ℝ) : ℂ) = m ^ k := by rw [hm, ← ofReal_pow, ← Real.rpow_mul_natCast hμ.le, hx]
  have hμm : ((μ ^ 2 : ℝ) : ℂ) = m ^ 6 := by rw [← mp 2 6 (by norm_num)]; norm_num
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hpp : (π : ℂ) = ((√π : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  simp only [pcfWAe, pcfWBe, pcfWK, airyNa, airyNaD, airyNb, airyNbD, airyNc, airyNcD, hZ, hq, a1, a2, a3, a4]
  generalize ((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t) = X at *
  have c1 : conj (cexp (conj X)) = cexp X := by rw [← Complex.exp_conj, conj_conj]
  have c2 : conj (cexp (-conj X)) = (cexp X)⁻¹ := by rw [← Complex.exp_conj, map_neg, conj_conj, Complex.exp_neg]
  have hE1' := Complex.exp_ne_zero X
  have hmc : conj m = m := conj_ofReal _
  rw [Complex.exp_neg X]
  simp only [map_mul, map_div₀, map_neg, map_add, map_sub, conj_conj, conj_ofReal, conj_I, map_ofNat, c1, c2, hmc]
  rw [mp (8 / 3) 8 (by norm_num), hμm, hpp]
  simp only [← hm]
  generalize cexp X = E at *
  generalize airyAi (-pcfy μ ζ) = a
  generalize airyAiD (-pcfy μ ζ) = a'
  generalize airyBi (-pcfy μ ζ) = b
  generalize airyBiD (-pcfy μ ζ) = b'
  generalize pcfWUc μ t = U
  generalize pcfWVc μ t = V
  generalize lgρ 1 t = ρ at *
  generalize pcwω = ω at *
  generalize ((√π : ℝ) : ℂ) = p at *
  have hI2 : I ^ 2 = -1 := I_sq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring_nf; simp only [hI2]; ring
  · field_simp; ring
  · field_simp; ring_nf; simp only [hI2]; ring

end

/-! ### The expansions in the region -/

theorem lgConv_pow (c : ℂ) (q w : ℕ → ℂ) (s : ℕ) : lgConv (fun s => c ^ s * q s) (fun s => c ^ s * w s) s = c ^ s * lgConv q w s := by
  rw [lgConv, lgConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, pow_add]; ring

theorem exists_pcfWAe_bound {ρ₀ δ c₀ X : ℝ} (hρ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc₀ : 0 < c₀) (hX : 0 ≤ X) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧
    ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t ζ φ : ℂ, WReg ρ₀ δ t → -(lgξ 1 t).im ≤ π / 2 - c₀ → ‖lgξ 1 t‖⁻¹ ≤ X → LGAiry t ζ φ →
    (t.im ≤ 3 / 2 * (t.re - 1) → arg ζ ≤ π / 2) → (3 / 2 * (t.re - 1) < t.im → π / 12 ≤ arg ζ) →
    ‖pcfWAe μ t ζ φ - ∑ s ∈ Finset.range n, (-1) ^ s * pcfcoA s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfWBe μ t ζ φ * (φ * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, (-1) ^ s * pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ∀ s < n, ‖pcfcoA s t‖ ≤ C ∧ ‖pcfcoB s t‖ ≤ C := by
  have hπ := Real.pi_pos
  obtain ⟨C₀, R, u₀, hC₀, hu₀, hW⟩ := exists_wreg_bound hρ hρ1 hδ hδ1 hc₀ (2 * n + 1)
  obtain ⟨C₁, hC₁, hN⟩ := exists_airyN_bound (2 * n)
  choose B hB0 hB using fun s => exists_aeval_bound (lgQ s) R
  set m := 2 * n + 1 with hm
  set A := ∑ s ∈ Finset.range m, (B s + |airyU s| * X ^ s + |airyV s| * X ^ s) with hA
  have hterm (s : ℕ) : 0 ≤ B s + |airyU s| * X ^ s + |airyV s| * X ^ s := by have := hB0 s; positivity
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ => hterm s
  have hAs (s : ℕ) (hs : s < m) : B s + |airyU s| * X ^ s + |airyV s| * X ^ s ≤ A := Finset.single_le_sum (fun s _ => hterm s) (Finset.mem_range.2 hs)
  set ε := C₀ + C₁ * X ^ m with hε
  have hε0 : 0 ≤ ε := by positivity
  set C := ((2 * n + 1 : ℕ) : ℝ) ^ 2 * A ^ 2 + 2 * ((2 * n + 1 : ℕ) * A) * ε + ε ^ 2 + (2 * n + 1 : ℕ) * (A * A) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, u₀, hC0, hu₀, fun μ hμ hu t ζ φ ht hξi hξ h hargA hargB => ?_⟩
  obtain ⟨-, hW⟩ := hW μ hμ hu
  obtain ⟨hp, p1, p2, p3⟩ := hW t ht hξi
  have hu1 : 1 ≤ μ ^ 2 := hu₀.trans hu
  have hu0 : 0 < μ ^ 2 := by positivity
  have huc : ((μ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
  obtain ⟨hy, harg, hZ, -⟩ := h.y_conj_data hμ
  have hξ0 : lgξ 1 t ≠ 0 := by
    rw [← h.xi]; exact mul_ne_zero (by norm_num) fun h0 => h.ζ_ne ((cpow_eq_zero_iff _ _).1 h0).1
  have hI1 (s : ℕ) : ‖(-I : ℂ) ^ s‖ = 1 := by rw [norm_pow, norm_neg, norm_I, one_pow]
  have qb (s : ℕ) (hs : s < m) : ‖lgcQ t s‖ ≤ A ∧ ‖lgcu t s‖ ≤ A ∧ ‖lgcv t s‖ ≤ A := by
    have h0 := hAs s hs
    have b1 := hB0 s
    have b3 : 0 ≤ |airyU s| * X ^ s := by positivity
    have b4 : 0 ≤ |airyV s| * X ^ s := by positivity
    have w (a : ℝ) : ‖(a : ℂ) / lgξ 1 t ^ s‖ ≤ |a| * X ^ s := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hξ s) (abs_nonneg a)
    exact ⟨(hB s _ hp).trans (by linarith), (w _).trans (by linarith), (w _).trans (by linarith)⟩
  have hconvb (w : ℕ → ℂ) (hw : ∀ i < m, ‖w i‖ ≤ A) (k : ℕ) (hk : k < m) : ‖lgConv (lgcQ t) w k‖ ≤ C := by
    have h1 : ‖lgConv (lgcQ t) w k‖ ≤ ((k + 1 : ℕ) : ℝ) * (A * A) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * A) fun p hp => ?_).trans_eq (by rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul]))
      have := Finset.mem_antidiagonal.1 hp
      rw [norm_mul]; exact mul_le_mul (qb _ (by omega)).1 (hw _ (by omega)) (norm_nonneg _) hA0
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hA0 hA0)
    have h4 : 0 ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 * A ^ 2 + 2 * ((2 * n + 1 : ℕ) * A) * ε + ε ^ 2 := by positivity
    linarith
  -- the Airy functions
  have hZn : ‖airyZeta (conj (-pcfy μ ζ))‖ = μ ^ 2 * ‖lgξ 1 t‖ := by rw [hZ, RCLike.norm_conj, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have hZe : C₁ / ‖airyZeta (conj (-pcfy μ ζ))‖ ^ m ≤ ε / (μ ^ 2) ^ m := by
    rw [hZn, mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, ← inv_pow ‖lgξ 1 t‖, mul_left_comm, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hξ m) hC₁
    rw [hε]; linarith
  have tr {F : ℂ} (a : ℕ → ℝ) (σ : ℝ) (hF : ‖F - ∑ k ∈ Finset.range m, (σ : ℂ) ^ k * (a k : ℂ) / airyZeta (conj (-pcfy μ ζ)) ^ k‖ ≤ C₁ / ‖airyZeta (conj (-pcfy μ ζ))‖ ^ m) :
      ‖conj F - ∑ k ∈ Finset.range m, (σ : ℂ) ^ k * ((-I) ^ k * ((a k : ℂ) / lgξ 1 t ^ k)) / ((μ ^ 2 : ℝ) : ℂ) ^ k‖ ≤ ε / (μ ^ 2) ^ m := by
    refine le_trans (le_of_eq ?_) (hF.trans hZe)
    rw [← RCLike.norm_conj (F - _), map_sub, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_div₀, map_mul, map_pow, map_pow, conj_ofReal, conj_ofReal, hZ, conj_conj, mul_pow, mul_pow]
    have hi : (I : ℂ) ^ k * (-I) ^ k = 1 := by rw [← mul_pow]; simp
    have hi0 : (I : ℂ) ^ k ≠ 0 := pow_ne_zero _ I_ne_zero
    field_simp
    linear_combination ((σ : ℂ) ^ k * a k) * hi
  have hle : C₀ / (μ ^ 2) ^ m ≤ ε / (μ ^ 2) ^ m := by
    have h0 : 0 ≤ C₁ * X ^ m := by positivity
    exact div_le_div_of_nonneg_right (by rw [hε]; linarith) (by positivity)
  have ha := arg_le_pi ζ
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hN _ hy (by rw [harg]; linarith)
  have n1' := tr airyU 1 (by simpa only [ofReal_one, one_pow, one_mul] using n1)
  have n2' := tr airyV 1 (by simpa only [ofReal_one, one_pow, one_mul] using n2)
  simp only [ofReal_one, one_pow, one_mul] at n1' n2'
  obtain ⟨⟨s1, s1'⟩, s2, s2'⟩ := h.solveW hμ
  obtain ⟨N, x, x', a1, a2, a4, e1, e2⟩ : ∃ N x x' : ℂ, ‖N - ∑ s ∈ Finset.range m, lgcW t s / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧
      ‖x - ∑ s ∈ Finset.range m, (-1) ^ s * ((-I) ^ s * lgcu t s) / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧
      ‖x' - ∑ s ∈ Finset.range m, (-1) ^ s * ((-I) ^ s * lgcv t s) / ((μ ^ 2 : ℝ) : ℂ) ^ s‖ ≤ ε / (μ ^ 2) ^ m ∧
      pcfWAe μ t ζ φ = (N * conj (airyNbD (conj (-pcfy μ ζ))) + pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) * x') / 2 ∧
      pcfWBe μ t ζ φ * (pcwω * (φ * lgρ 1 t)) ^ 2 = ((μ ^ 2 : ℝ) : ℂ) * ((pcwω * lgρ 1 t * cexp (-(((μ ^ 2 : ℝ) : ℂ) * (I * lgξ 1 t))) * ((pcfWVc μ t + I * pcfWUc μ t) / 2) * x -
        N * conj (airyNb (conj (-pcfy μ ζ)))) / 2) := by
    rcases le_or_gt t.im (3 / 2 * (t.re - 1)) with hc | hc
    · obtain ⟨c1, c2⟩ := n4 (by rw [harg]; linarith [hargA hc])
      have c1' := tr airyU (-1) (by simpa only [ofReal_neg, ofReal_one] using c1)
      have c2' := tr airyV (-1) (by simpa only [ofReal_neg, ofReal_one] using c2)
      simp only [ofReal_neg, ofReal_one] at c1' c2'
      exact ⟨_, _, _, (p2 hc).trans hle, c1', c2', s1', s2'⟩
    · obtain ⟨c1, c2⟩ := n3 (by rw [harg]; linarith [hargB hc])
      have c1' := tr airyU (-1) (by simpa only [ofReal_neg, ofReal_one] using c1)
      have c2' := tr airyV (-1) (by simpa only [ofReal_neg, ofReal_one] using c2)
      simp only [ofReal_neg, ofReal_one] at c1' c2'
      exact ⟨_, _, _, (p3 hc).trans hle, c1', c2', s1, s2⟩
  have hQ (i : ℕ) (hi : i < m) : ‖lgcW t i‖ ≤ A := by rw [lgcW, norm_mul, hI1, one_mul]; exact (qb i hi).1
  have hu' (i : ℕ) (hi : i < m) : ‖(-I) ^ i * lgcu t i‖ ≤ A := by rw [norm_mul, hI1, one_mul]; exact (qb i hi).2.1
  have hv (i : ℕ) (hi : i < m) : ‖(-I) ^ i * lgcv t i‖ ≤ A := by rw [norm_mul, hI1, one_mul]; exact (qb i hi).2.2
  have r1 := (lg_even_odd hu1 hA0 hε0 hQ hv a1 (p1.trans hle) a4 n2').1
  have r2 := (lg_even_odd hu1 hA0 hε0 hQ hu' a1 (p1.trans hle) a2 n1').2
  rw [← e1] at r1
  rw [← e2] at r2
  have i2 (s : ℕ) : (-I : ℂ) ^ (2 * s) = (-1) ^ s := by rw [pow_mul, neg_sq, I_sq]
  have cA (s : ℕ) : lgConv (lgcW t) (fun s => (-I) ^ s * lgcv t s) (2 * s) = (-1) ^ s * pcfcoA s t := by
    rw [show lgcW t = fun s => (-I) ^ s * lgcQ t s from rfl, lgConv_pow, i2]; rfl
  have cB (s : ℕ) : lgConv (lgcW t) (fun s => (-I) ^ s * lgcu t s) (2 * s + 1) = -I * ((-1) ^ s * pcfcoB s t) := by
    rw [show lgcW t = fun s => (-I) ^ s * lgcQ t s from rfl, lgConv_pow, pow_succ, i2, pcfcoB]; ring
  simp only [cA] at r1
  simp only [cB] at r2
  refine ⟨r1, ?_, fun s hs => ⟨hconvb _ (fun i hi => (qb i hi).2.2) _ (by omega), hconvb _ (fun i hi => (qb i hi).2.1) _ (by omega)⟩⟩
  refine le_trans (le_of_eq ?_) r2
  rw [show pcfWBe μ t ζ φ * (pcwω * (φ * lgρ 1 t)) ^ 2 + ∑ s ∈ Finset.range n, -I * ((-1) ^ s * pcfcoB s t) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
    -I * (pcfWBe μ t ζ φ * (φ * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, (-1) ^ s * pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) by
      rw [mul_pow pcwω, pcwω_facts.2.1, mul_add, Finset.mul_sum]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun s _ => by ring, norm_mul, norm_neg, norm_I, one_mul]

/-! ### The disk around `t = 1` -/

theorem norm_lgξ_disk {t : ℂ} (h1 : ‖t - 1‖ ≤ 1 / 2) (h2 : t ≠ 1) (him : 0 ≤ t.im) : ‖lgξ 1 t‖ ≤ 5 / 4 := by
  have ht : ‖t - 1‖ < 1 := by linarith
  have hK : ‖lgKf t‖ ≤ 7 / 2 := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 7 / 2) (f := fun v : ℝ => 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)) fun v hv => by
      rw [uIoc_of_le zero_le_one] at hv
      have h4 : ‖2 + (v : ℂ) ^ 2 * (t - 1)‖ ≤ 3 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le, Complex.norm_ofNat]
        have := pow_le_one₀ hv.1.le hv.2 (n := 2)
        nlinarith [norm_nonneg (t - 1)]
      have h5 : ‖(2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)‖ ≤ 7 / 4 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real, ← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1.le, Complex.norm_ofNat]
      have := pow_le_one₀ hv.1.le hv.2 (n := 2)
      calc 2 * v ^ 2 * _ ≤ 2 * 1 * (7 / 4) := by gcongr
        _ = _ := by norm_num
    simpa [lgKf] using h3
  rw [lgξ_eq_lgKf ht h2 him, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
  have h6 : ‖t - 1‖ ^ (3 / 2 : ℝ) ≤ 5 / 14 := by
    refine (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)).trans ?_
    have h7 : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 1 / 8 := by rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
    have h8 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  exact (mul_le_mul h6 hK (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- The position of `t` against the line `ℑt = (3/2)ℜ(t − 1)`. -/
theorem arg_split {z : ℂ} (hz : z ≠ 0) (him : 0 ≤ z.im) : (z.im ≤ 3 / 2 * z.re → arg z ≤ π / 3) ∧ (3 / 2 * z.re < z.im → π / 6 ≤ arg z) := by
  have hπ := Real.pi_pos
  have hn := norm_pos_iff.2 hz
  have a1 := arg_nonneg_iff.2 him
  have a2 := arg_le_pi z
  have ec := norm_mul_cos_arg z
  have es := norm_mul_sin_arg z
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h30 := Real.sqrt_nonneg 3
  constructor
  · intro h
    by_contra hlt; push Not at hlt
    have hre : 0 ≤ z.re := by linarith
    have a3 : arg z ≤ π / 2 := by have := abs_arg_le_pi_div_two_iff.2 hre; exact (abs_le.1 this).2
    have s1 : √3 / 2 ≤ Real.sin (arg z) := by rw [← Real.sin_pi_div_three]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a3 hlt.le
    have c1 : Real.cos (arg z) ≤ 1 / 2 := by rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) a2 hlt.le
    rw [← ec, ← es] at h
    have h5 : ‖z‖ * Real.sin (arg z) ≤ ‖z‖ * (3 / 2 * Real.cos (arg z)) := by linarith
    have h6 := le_of_mul_le_mul_left h5 hn
    nlinarith
  · intro h
    by_contra hlt; push Not at hlt
    have s1 : Real.sin (arg z) ≤ 1 / 2 := by rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hlt.le
    have c1 : √3 / 2 ≤ Real.cos (arg z) := by rw [← Real.cos_pi_div_six]; exact Real.cos_le_cos_of_nonneg_of_le_pi a1 (by linarith) hlt.le
    rw [← ec, ← es] at h
    have h5 : ‖z‖ * (3 / 2 * Real.cos (arg z)) < ‖z‖ * Real.sin (arg z) := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 hn.le
    nlinarith

theorem differentiable_pcfWUc (μ : ℝ) : Differentiable ℂ (pcfWUc μ) ∧ Differentiable ℂ (pcfWVc μ) := by
  have h : Differentiable ℂ (pcfWz (1 / 2 * μ ^ 2)) := fun z => (isPCW_pcfW _ z).1.differentiableAt
  have l1 : Differentiable ℂ fun t : ℂ => (μ : ℂ) * t * (√2 : ℝ) := by fun_prop
  have l2 : Differentiable ℂ fun t : ℂ => -((μ : ℂ) * t * (√2 : ℝ)) := by fun_prop
  exact ⟨((h.comp l2).const_mul _).div_const _, ((h.comp l1).const_mul _).div_const _⟩

theorem pcfWUc_real (μ t : ℝ) : pcfWUc μ t = ((2 * √(pcfk (1 / 2 * μ ^ 2)) * pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) / pcflr μ : ℝ) : ℂ) ∧
    pcfWVc μ t = ((2 * √(pcfk (1 / 2 * μ ^ 2))⁻¹ * pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) / pcflr μ : ℝ) : ℂ) := by
  have e1 : (μ : ℂ) * t * (√2 : ℝ) = ((μ * t * √2 : ℝ) : ℂ) := by push_cast; ring
  rw [pcfWUc, pcfWVc, e1, ← ofReal_neg, (pcfW_ofReal _ _).1, (pcfW_ofReal _ _).1]
  constructor <;> push_cast <;> rfl

theorem differentiableAt_pcfWAe {μ : ℝ} (hμ : 0 < μ) {t : ℂ} (ht : ‖t - 1‖ < 1) : DifferentiableAt ℂ (fun t => pcfWAe μ t (pcfζc t) (pcfφc t)) t ∧
    DifferentiableAt ℂ (fun t => pcfWBe μ t (pcfζc t) (pcfφc t)) t := by
  obtain ⟨u1, u2⟩ := differentiable_pcfWUc μ
  obtain ⟨a1, a2, a3, a4⟩ := differentiable_airy
  have hζ : DifferentiableAt ℂ pcfζc t := (differentiableAt_id.sub_const 1).mul (lgκf_facts ht).2.2.2
  obtain ⟨hφ0, hφ, -, -⟩ := pcfφc_facts ht
  have hK := pcfWK_ne hμ hφ0
  have hy : DifferentiableAt ℂ (fun t => -pcfy μ (pcfζc t)) t := (hζ.const_mul _).neg
  have dK : DifferentiableAt ℂ (fun t => pcfWK μ (pcfφc t)) t := hφ.const_mul _
  have c {f : ℂ → ℂ} (hf : Differentiable ℂ f) : DifferentiableAt ℂ (fun t => f (-pcfy μ (pcfζc t))) t := (hf _).comp t hy
  exact ⟨(((((u1 t).mul (c a4)).sub ((u2 t).mul (c a2))).const_mul _).div dK hK), (((((u2 t).mul (c a1)).sub ((u1 t).mul (c a3))).const_mul _).div dK hK).const_mul _⟩

theorem pcfWAe_im (μ x z f : ℝ) : (pcfWAe μ x z f).im = 0 ∧ (pcfWBe μ x z f).im = 0 := by
  obtain ⟨u1, u2⟩ := pcfWUc_real μ x
  have hy : -pcfy μ z = ((-(μ ^ (4 / 3 : ℝ) * z) : ℝ) : ℂ) := by rw [pcfy]; push_cast; rfl
  obtain ⟨a1, a2, a3, a4⟩ := airy_ofReal (-(μ ^ (4 / 3 : ℝ) * z))
  simp only [pcfWAe, pcfWBe, pcfWK, u1, u2, hy, a1, a2, a3, a4]
  norm_cast

theorem pcfWBe_div {B w : ℂ} (hw : w ≠ 0) {b : ℕ → ℂ} {u : ℂ} {n : ℕ} : B - ∑ s ∈ Finset.range n, (-1) ^ s * (-b s / w ^ 2) / u ^ (2 * s) =
    (B * w ^ 2 + ∑ s ∈ Finset.range n, (-1) ^ s * b s / u ^ (2 * s)) / w ^ 2 := by
  rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw), Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun s _ => by ring

/-- The expansions near `t = 1` with holomorphic coefficients. -/
theorem exists_diskW_bound : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ gA gB : ℕ → ℂ → ℂ,
    (∀ s, (DifferentiableOn ℂ (gA s) (Metric.ball 1 r) ∧ DifferentiableOn ℂ (gB s) (Metric.ball 1 r)) ∧
      ∀ t : ℂ, 0 ≤ t.im → t ≠ 1 → ‖t - 1‖ < r → LGAiry t (pcfζc t) (pcfφc t) ∧ gA s t = (-1) ^ s * pcfcoA s t ∧ gB s t = (-1) ^ s * (-pcfcoB s t / (pcfφc t * lgρ 1 t) ^ 2)) ∧
    ∀ n : ℕ, ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, ‖t - 1‖ ≤ r / 2 →
      ‖pcfWAe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, gA s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
      ‖pcfWBe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, gB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  have hπ := Real.pi_gt_three
  obtain ⟨r, hr0, hr, hdisk⟩ := exists_lgAiry_disk
  have hball {t : ℂ} (ht : t ∈ Metric.ball (1 : ℂ) r) : ‖t - 1‖ < 1 := by rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
  have hreal (μ x : ℝ) (hx : |x - 1| < r) : (pcfWAe μ x (pcfζc x) (pcfφc x)).im = 0 ∧ (pcfWBe μ x (pcfζc x) (pcfφc x)).im = 0 := by
    obtain ⟨k, -, -, e1, e2⟩ := pcfζc_real (x := x) (by linarith)
    rw [e1, e2]; exact pcfWAe_im μ x _ _
  have hw {t : ℂ} (h : LGAiry t (pcfζc t) (pcfφc t)) : (‖pcfφc t * lgρ 1 t‖ ^ 2) ^ 2 = ‖t - 1‖ * ‖lgκf t‖ := by
    rw [h.rho, ← pow_mul, ← norm_pow, ← cpow_nat_mul, ← norm_mul]; norm_num [pcfζc]
  have hκ1 {t : ℂ} (ht : ‖t - 1‖ < 1) : 1 ≤ ‖lgκf t‖ := by
    have h1 := (lgκf_facts ht).2.2.1
    have h2 : ‖lgκf t‖ ^ (3 / 2 : ℝ) = ‖3 / 2 * lgKf t‖ := by rw [← h1, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    have h3 : 1 ≤ ‖3 / 2 * lgKf t‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; linarith [lgKf_re_ge ht]
    by_contra hlt
    have := Real.rpow_lt_one (norm_nonneg _) (not_le.1 hlt) (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  -- the annulus
  have hann (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, 0 ≤ t.im → ρ₀ ≤ ‖t - 1‖ → ‖t - 1‖ ≤ r →
      ‖pcfWAe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, (-1) ^ s * pcfcoA s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
      ‖pcfWBe μ t (pcfζc t) (pcfφc t) * (pcfφc t * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, (-1) ^ s * pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
    rcases lt_or_ge r ρ₀ with hlt | hρr
    · exact ⟨0, 1, le_rfl, le_rfl, fun μ _ _ t _ h1 h2 => absurd (h1.trans h2) (not_le.2 hlt)⟩
    have hX0 : 0 < ρ₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hρ₀ _
    obtain ⟨C, u₀, hC, hu₀, h⟩ := exists_pcfWAe_bound (ρ₀ := ρ₀) (δ := 1) (c₀ := 1 / 5) (X := (ρ₀ ^ (3 / 2 : ℝ) * (2 / 3))⁻¹) hρ₀ (by linarith) one_pos le_rfl (by norm_num) (by positivity) n
    refine ⟨C, u₀, hC, hu₀, fun μ hμ hu t him h1 h2 => ?_⟩
    have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, norm_zero] at h1; linarith
    have ht : ‖t - 1‖ < 1 := by linarith
    obtain ⟨hL, harg, hκ⟩ := hdisk t h2 him ht1
    obtain ⟨k1, k2⟩ := abs_le.1 hκ
    obtain ⟨s1, s2⟩ := arg_split (sub_ne_zero.2 ht1) (by simpa using him)
    rw [sub_re, sub_im, one_re, one_im, sub_zero] at s1 s2
    have hξ := norm_lgξ_disk (by linarith) ht1 him
    have hξi := (abs_le.1 ((abs_im_le_norm _).trans hξ)).1
    obtain ⟨q1, q2, -⟩ := h μ hμ hu t _ _ ⟨him, h1, Or.inr (by linarith)⟩ (by linarith) (by
      refine inv_anti₀ (by positivity) ?_
      rw [lgξ_eq_lgKf ht ht1 him, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
      exact mul_le_mul (Real.rpow_le_rpow hρ₀.le h1 (by norm_num)) ((lgKf_re_ge ht).trans (re_le_norm _)) (by norm_num) (by positivity)) hL
      (fun hA => by rw [harg]; linarith [s1 hA]) (fun hB => by rw [harg]; linarith [s2 hB])
    exact ⟨q1, q2⟩
  obtain ⟨gA, hA1, hA2⟩ := exists_coeff_extension (F := fun μ t => pcfWAe μ t (pcfζc t) (pcfφc t)) (a := fun s t => (-1) ^ s * pcfcoA s t) (r := r)
    (fun μ hμ t ht => (differentiableAt_pcfWAe hμ (hball ht)).1.differentiableWithinAt) (fun μ x _ hx => (hreal μ x hx).1) fun ρ₀ hρ₀ n => by
      obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ₀ hρ₀ n
      exact ⟨C, u₀, hC, hu₀, fun μ hμ hu t him h1 h2 => (h μ hμ hu t him h1 h2.le).1⟩
  obtain ⟨gB, hB1, hB2⟩ := exists_coeff_extension (F := fun μ t => pcfWBe μ t (pcfζc t) (pcfφc t)) (a := fun s t => (-1) ^ s * (-pcfcoB s t / (pcfφc t * lgρ 1 t) ^ 2)) (r := r)
    (fun μ hμ t ht => (differentiableAt_pcfWAe hμ (hball ht)).2.differentiableWithinAt) (fun μ x _ hx => (hreal μ x hx).2) fun ρ₀ hρ₀ n => by
      obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ₀ hρ₀ n
      refine ⟨C / √ρ₀, u₀, by positivity, hu₀, fun μ hμ hu t him h1 h2 => ?_⟩
      have h3 := (h μ hμ hu t him h1 h2.le).2
      have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, norm_zero] at h1; linarith
      have hL := (hdisk t h2.le him ht1).1
      have hw0 : pcfφc t * lgρ 1 t ≠ 0 := mul_ne_zero hL.φ_ne hL.ρ_ne
      have h4 : √ρ₀ ≤ ‖pcfφc t * lgρ 1 t‖ ^ 2 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [hw hL]
        calc ρ₀ = ρ₀ * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul h1 (hκ1 (by linarith)) zero_le_one (norm_nonneg _)
      rw [pcfWBe_div hw0, norm_div, norm_pow (pcfφc t * lgρ 1 t), div_div, mul_comm (√ρ₀), ← div_div]
      exact div_le_div₀ (by positivity) h3 (Real.sqrt_pos.2 hρ₀) h4
  refine ⟨r, hr0, by linarith, gA, gB, fun s => ⟨⟨(hA1 s).1, (hB1 s).1⟩, fun t him ht1 ht => ⟨(hdisk t ht.le him ht1).1, (hA1 s).2.2 t him ht1 ht, (hB1 s).2.2 t him ht1 ht⟩⟩, fun n => ?_⟩
  have hr2 : r / 2 < r := by linarith
  obtain ⟨C₁, u₁, h11, h12, h1⟩ := hA2 (r / 2) (by positivity) hr2 n
  obtain ⟨C₂, u₂, h21, h22, h2⟩ := hB2 (r / 2) (by positivity) hr2 n
  refine ⟨C₁ + C₂, u₁ + u₂, by positivity, by linarith, fun μ hμ hu t ht => ?_⟩
  exact ⟨(h1 μ hμ (by linarith) t ht).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), (h2 μ hμ (by linarith) t ht).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

/-- The expansions of the exact coefficient functions for all `t ≥ −1 + δ`, and bounds for the coefficients. -/
theorem exists_airyW_coeff_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ t : ℝ, -1 + δ ≤ t → (∀ s < n, |pcfAs' s t| ≤ C ∧ |pcfBs' s t| ≤ C) ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    ‖pcfWAe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (-1) ^ s * (pcfAs' s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfWBe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (-1) ^ s * (pcfBs' s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  have hπ := Real.pi_gt_three
  obtain ⟨r, hr0, hr1, gA, gB, hg, hb⟩ := exists_diskW_bound
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := hb n
  -- away from `t = 1`
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  set δ' := min δ 1 with hδ'
  have hδ0 : 0 < δ' := lt_min hδ one_pos
  have hδ1 : δ' ≤ 1 := min_le_right _ _
  set ξ₀ := min (pcfξ (1 + ρ)) (pcfη (1 - ρ)) with hξ₀
  have hξ0 : 0 < ξ₀ := lt_min (pcfξ_pos (by linarith)) (pcfη_pos (by linarith) (by linarith))
  have hη1 : pcfη (-1) = π / 2 := by rw [pcfη, Real.arccos_neg_one]; norm_num; ring
  have hη2 : pcfη (-1 + δ') < π / 2 := by rw [← hη1]; exact pcfη_strictAnti ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  set c₀ := min 1 (π / 2 - pcfη (-1 + δ')) with hc₀
  have hc0 : 0 < c₀ := lt_min one_pos (by linarith)
  obtain ⟨C₂, u₂, hC₂, hu₂, h2⟩ := exists_pcfWAe_bound (X := ξ₀⁻¹) hρ hρ1.le hδ0 hδ1 hc0 (by positivity) n
  set z₀ := (3 / 2 * ξ₀) ^ (2 / 3 : ℝ) with hz₀
  have hz0 : 0 < z₀ := by positivity
  have hnorm (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsg (s : ℕ) : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hsn (s : ℕ) : ‖(-1 : ℂ) ^ s‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
  -- bounds for the coefficients in the disk
  have hcomp (g : ℕ → ℂ → ℂ) (hg : ∀ s, DifferentiableOn ℂ (g s) (Metric.ball 1 r)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s < n, ∀ t : ℂ, ‖t - 1‖ ≤ ρ → ‖g s t‖ ≤ M := by
    have h3 (s : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℂ, ‖t - 1‖ ≤ ρ → ‖g s t‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (1 : ℂ) ρ).exists_bound_of_continuousOn (f := g s) ((hg s).continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
      exact ⟨|M|, abs_nonneg _, fun t ht => (hM t (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans (le_abs_self M)⟩
    choose M hM0 hM using h3
    exact ⟨∑ s ∈ Finset.range n, M s, Finset.sum_nonneg fun s _ => hM0 s, fun s hs t ht => (hM s t ht).trans (Finset.single_le_sum (fun s _ => hM0 s) (Finset.mem_range.2 hs))⟩
  obtain ⟨M₁, hM₁, k1⟩ := hcomp gA fun s => (hg s).1.1
  obtain ⟨M₂, hM₂, k2⟩ := hcomp gB fun s => (hg s).1.2
  refine ⟨C₁ + M₁ + M₂ + (C₂ + C₂ / √z₀), u₁ + u₂, by positivity, by linarith, fun t ht => ?_⟩
  have hCz : 0 ≤ C₂ / √z₀ := by positivity
  rcases le_or_gt |t - 1| ρ with h | h
  · -- near `t = 1`
    have hmem {x : ℝ} (hx : |x - 1| < r) (hx1 : x ≠ 1) : pcfζc x = (pcfζ x : ℝ) ∧ pcfφc x = (pcfφ x : ℝ) := by
      have h3 : -1 < x := by have := (abs_lt.1 hx).1; linarith
      exact ((hg 0).2 x (by simp) (fun h0 => hx1 (by exact_mod_cast h0)) (by rwa [hnorm])).1.unique (lgAiry_real h3 hx1).1
    have hval (s : ℕ) {x : ℝ} (hx : |x - 1| < r) (hx1 : x ≠ 1) : (-1) ^ s * gA s x = (pcfAfm s x : ℝ) ∧ (-1) ^ s * gB s x = (pcfBfm s x : ℝ) := by
      have h3 : -1 < x := by have := (abs_lt.1 hx).1; linarith
      obtain ⟨-, a1, a2⟩ := (hg s).2 x (by simp) (fun h0 => hx1 (by exact_mod_cast h0)) (by rwa [hnorm])
      obtain ⟨c1, c2, -⟩ := pcf_coeff_eq h3 hx1 s
      rw [(hmem hx hx1).2] at a2
      rw [a1, a2, ← mul_assoc, ← mul_assoc, hsg, one_mul, one_mul]; exact ⟨c1, c2⟩
    have hx : |t - 1| < r := by linarith
    have hζφ : pcfζc t = (pcfζ t : ℝ) ∧ pcfφc t = (pcfφ t : ℝ) := by
      rcases eq_or_ne t 1 with rfl | h1
      · rw [ofReal_one]; exact pcfζc_one
      · exact hmem hx h1
    have d1 (s : ℕ) : gA s t = (-1) ^ s * (pcfAs' s t : ℝ) := by
      have := pcfAtOne_eq hr0 (g := fun t => (-1) ^ s * gA s t) ((hg s).1.1.const_mul _) (fun x h1 hx => (hval s hx h1).1) hx
      rw [pcfAs', ← this, ← mul_assoc, hsg, one_mul]
    have d2 (s : ℕ) : gB s t = (-1) ^ s * (pcfBs' s t : ℝ) := by
      have := pcfAtOne_eq hr0 (g := fun t => (-1) ^ s * gB s t) ((hg s).1.2.const_mul _) (fun x h1 hx => (hval s hx h1).2) hx
      rw [pcfBs', ← this, ← mul_assoc, hsg, one_mul]
    refine ⟨fun s hs => ?_, fun μ hμ hu => ?_⟩
    · have b1 := k1 s hs t (by rw [hnorm]; exact h)
      have b2 := k2 s hs t (by rw [hnorm]; exact h)
      rw [d1, norm_mul, hsn, one_mul, Complex.norm_real, Real.norm_eq_abs] at b1
      rw [d2, norm_mul, hsn, one_mul, Complex.norm_real, Real.norm_eq_abs] at b2
      exact ⟨b1.trans (by linarith), b2.trans (by linarith)⟩
    · obtain ⟨b1, b2⟩ := h1 μ hμ (by linarith) t (by rw [hnorm]; exact h)
      rw [hζφ.1, hζφ.2] at b1 b2
      simp only [d1, d2] at b1 b2
      exact ⟨b1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), b2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  · have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, abs_zero] at h; linarith
    have htm : -1 < t := by linarith
    have htδ : -1 + δ' ≤ t := by have := min_le_left δ 1; linarith
    obtain ⟨hL, harg1, harg2⟩ := lgAiry_real htm ht1
    have hξdata : -(lgξ 1 (t : ℂ)).im ≤ π / 2 - c₀ ∧ ξ₀ ≤ ‖lgξ 1 (t : ℂ)‖ := by
      rcases lt_or_gt_of_ne ht1 with h3 | h3
      · have hx : t ≤ 1 - ρ := by rw [abs_of_neg (by linarith)] at h; linarith
        have e := (lg_real_lt (abs_lt.2 ⟨htm, h3⟩)).2.2
        have hηp := pcfη_pos htm.le h3
        constructor
        · have h4 : (lgξ 1 (t : ℂ)).im = -pcfη t := by rw [e]; simp
          have h5 := pcfη_strictAnti.antitoneOn (a := -1 + δ') (b := t) ⟨by linarith, by linarith⟩ ⟨htm.le, h3.le⟩ htδ
          rw [h4, neg_neg]; linarith [min_le_right 1 (π / 2 - pcfη (-1 + δ'))]
        · rw [e, norm_neg, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hηp.le]
          exact (min_le_right _ _).trans (pcfη_strictAnti.antitoneOn ⟨htm.le, h3.le⟩ ⟨by linarith, by linarith⟩ hx)
      · have hx : 1 + ρ ≤ t := by rw [abs_of_pos (by linarith)] at h; linarith
        have e := (lg_real_gt h3).2.2.1
        constructor
        · rw [e, ofReal_im]; linarith [min_le_left 1 (π / 2 - pcfη (-1 + δ'))]
        · rw [e, Complex.norm_real, Real.norm_of_nonneg (pcfξ_pos h3).le]
          exact (min_le_left _ _).trans (pcfξ_strictMono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 h3.le) hx)
    obtain ⟨hξi, hξn⟩ := hξdata
    have hreg : WReg ρ δ' (t : ℂ) := ⟨by simp, by rw [hnorm]; exact h.le, Or.inl ⟨by simp, by simpa using htδ⟩⟩
    have hw0 : (pcfφ t : ℂ) * lgρ 1 t ≠ 0 := mul_ne_zero hL.φ_ne hL.ρ_ne
    have hw : ‖(pcfφ t : ℂ) * lgρ 1 t‖ ^ 2 = √|pcfζ t| := by
      refine (Real.sqrt_eq_iff_mul_self_eq (abs_nonneg _) (by positivity)).2 ?_ |>.symm
      rw [hL.rho, ← Real.norm_eq_abs, ← Complex.norm_real, ← sq, ← pow_mul, ← norm_pow, ← cpow_nat_mul]; norm_num
    have hzz : z₀ ≤ |pcfζ t| := by
      have h5 : ‖lgξ 1 (t : ℂ)‖ = 2 / 3 * |pcfζ t| ^ (3 / 2 : ℝ) := by
        rw [← hL.xi, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [h5] at hξn
      have h6 : 3 / 2 * ξ₀ ≤ |pcfζ t| ^ (3 / 2 : ℝ) := by linarith
      have h7 := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rwa [← Real.rpow_mul (abs_nonneg _), show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num, Real.rpow_one] at h7
    have hwz : √z₀ ≤ ‖(pcfφ t : ℂ) * lgρ 1 t‖ ^ 2 := by rw [hw]; exact Real.sqrt_le_sqrt hzz
    have hsz := Real.sqrt_pos.2 hz0
    have key (μ : ℝ) (hμ : 0 < μ) (hu : u₁ + u₂ ≤ μ ^ 2) := h2 μ hμ (by linarith) t _ _ hreg hξi (inv_anti₀ hξ0 hξn) hL
      (fun hA => by
        rw [ofReal_im, ofReal_re] at hA
        rw [harg1 (lt_of_le_of_ne (by linarith) (Ne.symm ht1))]; positivity)
      (fun hB => by
        rw [ofReal_im, ofReal_re] at hB
        rw [harg2 (by linarith)]; linarith)
    have hc (s : ℕ) := pcf_coeff_eq htm ht1 s
    have hc1 (s : ℕ) : ((pcfAfm s t : ℝ) : ℂ) = pcfcoA s t := (hc s).1.symm
    have hc2 (s : ℕ) : ((pcfBfm s t : ℝ) : ℂ) = -pcfcoB s t / ((pcfφ t : ℂ) * lgρ 1 t) ^ 2 := (hc s).2.1.symm
    simp only [pcfAs', pcfBs', pcfAtOne_ne ht1]
    refine ⟨fun s hs => ?_, fun μ hμ hu => ?_⟩
    · obtain ⟨-, -, b⟩ := key (√(u₁ + u₂)) (Real.sqrt_pos.2 (by linarith)) (by rw [Real.sq_sqrt (by linarith)])
      obtain ⟨b1, b2⟩ := b s hs
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.norm_real, hc1, hc2]
      refine ⟨b1.trans (by linarith), ?_⟩
      rw [norm_div, norm_neg, norm_pow]
      exact (div_le_div₀ hC₂ b2 hsz hwz).trans (by linarith)
    · obtain ⟨b1, b2, -⟩ := key μ hμ hu
      simp only [hc1, hc2]
      refine ⟨b1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), ?_⟩
      rw [pcfWBe_div hw0, norm_div, norm_pow ((pcfφ t : ℂ) * lgρ 1 t)]
      refine (div_le_div₀ (by positivity) b2 hsz hwz).trans ?_
      rw [div_right_comm]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **DLMF 12.14.32, 12.14.33**, uniformly for `t ≥ −1 + δ`:
`W(½μ², μt√2) = (π^{½}μ^{⅓}l(μ)/(2^{½}e^{¼πμ²}))φ(ζ)(Bi(−μ^{4/3}ζ)(∑_{s<n}(−1)ˢAₛ(ζ)/μ^{4s} + O(μ^{−4n})) + (Bi′(−μ^{4/3}ζ)/μ^{8/3})(∑_{s<n}(−1)ˢBₛ(ζ)/μ^{4s} + O(μ^{−4n})))`,
`W(½μ², −μt√2) = (π^{½}μ^{⅓}l(μ)/(2^{−½}e^{−¼πμ²}))φ(ζ)(Ai(−μ^{4/3}ζ)(⋯) + (Ai′(−μ^{4/3}ζ)/μ^{8/3})(⋯))`. -/
theorem dlmf_12_14_32_33 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, -1 + δ ≤ t →
    (∃ ρ₁ ρ₂ : ℂ, ‖ρ₁‖ ≤ C / μ ^ (4 * n) ∧ ‖ρ₂‖ ≤ C / μ ^ (4 * n) ∧ (pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) =
      ((√π * μ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * pcfl μ / ((2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) : ℝ) : ℂ) * pcfφ t *
        ((Airy.Bi (-(μ ^ (4 / 3 : ℝ) * pcfζ t)) : ℂ) * (((∑ s ∈ Finset.range n, (-1) ^ s * pcfAs' s t / μ ^ (4 * s) : ℝ) : ℂ) + ρ₁) +
          ((Airy.BiD (-(μ ^ (4 / 3 : ℝ) * pcfζ t)) / μ ^ (8 / 3 : ℝ) : ℝ) : ℂ) * (((∑ s ∈ Finset.range n, (-1) ^ s * pcfBs' s t / μ ^ (4 * s) : ℝ) : ℂ) + ρ₂))) ∧
    ∃ ρ₁ ρ₂ : ℂ, ‖ρ₁‖ ≤ C / μ ^ (4 * n) ∧ ‖ρ₂‖ ≤ C / μ ^ (4 * n) ∧ (pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) : ℂ) =
      ((√π * μ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * pcfl μ / ((2 ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)) : ℝ) : ℂ) * pcfφ t *
        ((Airy.Ai (-(μ ^ (4 / 3 : ℝ) * pcfζ t)) : ℂ) * (((∑ s ∈ Finset.range n, (-1) ^ s * pcfAs' s t / μ ^ (4 * s) : ℝ) : ℂ) + ρ₁) +
          ((Airy.AiD (-(μ ^ (4 / 3 : ℝ) * pcfζ t)) / μ ^ (8 / 3 : ℝ) : ℝ) : ℂ) * (((∑ s ∈ Finset.range n, (-1) ^ s * pcfBs' s t / μ ^ (4 * s) : ℝ) : ℂ) + ρ₂)) := by
  obtain ⟨C, u₁, hC, hu₁, h⟩ := exists_airyW_coeff_bound hδ n
  obtain ⟨u₂, hu₂, h'⟩ := pcflr_bound
  refine ⟨5 * (2 * n).factorial * (n * C + C) + C, max u₁ u₂, fun μ hμ hu t ht => ?_⟩
  obtain ⟨hb, h2⟩ := h t ht
  obtain ⟨k1, k2⟩ := h2 μ hμ ((le_max_left _ _).trans hu)
  obtain ⟨l0, -, l2⟩ := h' μ hμ ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ μ ^ 2 := hu₁.trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < μ ^ 2 := by positivity
  have hπ := Real.pi_gt_three
  have hφ := pcfφ_pos (by linarith : -1 < t)
  have hl0 : pcfl μ ≠ 0 := fun h0 => l0 (by rw [pcflr, h0, zero_re])
  obtain ⟨f1, ⟨r, r1, r2⟩, ⟨r', r1', r2'⟩, -⟩ := pcfk_near hu1
  set E := Real.exp (-(π * μ ^ 2 / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hl2 : ‖(pcflr μ : ℂ) / pcfl μ - 1‖ ≤ 2 * E := l2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) zero_le_two)
  have hE2 : E ≤ (2 * n).factorial / (μ ^ 2) ^ (2 * n) := (Real.exp_le_exp.2 (by nlinarith)).trans (exp_neg_le_div_pow hu0 (2 * n))
  -- the factor
  have hf {r : ℝ} (hr : |r - 1| ≤ 2 * E) : ‖(r : ℂ) * (pcflr μ / pcfl μ) - 1‖ ≤ 5 * E := by
    have h3 : |r| ≤ 3 / 2 := by have := abs_sub_abs_le_abs_sub r 1; rw [abs_one] at this; linarith
    rw [show (r : ℂ) * (pcflr μ / pcfl μ) - 1 = r * (pcflr μ / pcfl μ - 1) + ((r - 1 : ℝ) : ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul h3 hl2 (norm_nonneg _) (by norm_num)
    linarith
  have hpow : (μ ^ 2) ^ (2 * n) = μ ^ (4 * n) := by rw [← pow_mul]; congr 1; ring
  have hcast (a : ℕ → ℝ) : ∑ s ∈ Finset.range n, (-1) ^ s * (a s : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) = ((∑ s ∈ Finset.range n, (-1) ^ s * a s / μ ^ (4 * s) : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun s _ => by rw [← pow_mul]; congr 2; ring
  have hsum (a : ℕ → ℝ) (ha : ∀ s < n, |a s| ≤ C) : ‖((∑ s ∈ Finset.range n, (-1) ^ s * a s / μ ^ (4 * s) : ℝ) : ℂ)‖ ≤ n * C := by
    rw [← hcast]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun s hs => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]))
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu0.le, Real.norm_eq_abs]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hu1)).trans (ha s (Finset.mem_range.1 hs))
  have fin {F : ℂ} {a : ℕ → ℝ} (ha : ∀ s < n, |a s| ≤ C) (hF : ‖F - ∑ s ∈ Finset.range n, (-1) ^ s * (a s : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n)) {r : ℝ} (hr : |r - 1| ≤ 2 * E) :
      ‖(r : ℂ) * (pcflr μ / pcfl μ) * F - ((∑ s ∈ Finset.range n, (-1) ^ s * a s / μ ^ (4 * s) : ℝ) : ℂ)‖ ≤ (5 * (2 * n).factorial * (n * C + C) + C) / μ ^ (4 * n) := by
    rw [hcast] at hF
    refine (norm_scaled_sub_le (hf hr) hF (hsum a ha)).trans ?_
    have h3 : C / (μ ^ 2) ^ (2 * n) ≤ C := div_le_self hC (one_le_pow₀ hu1)
    have h4 : 5 * E * (n * C + C / (μ ^ 2) ^ (2 * n)) ≤ 5 * ((2 * n).factorial / (μ ^ 2) ^ (2 * n)) * (n * C + C) := by gcongr
    refine (add_le_add_left h4 _).trans_eq ?_
    rw [hpow]; ring
  have hy : -pcfy μ (pcfζ t) = ((-(μ ^ (4 / 3 : ℝ) * pcfζ t) : ℝ) : ℂ) := by rw [pcfy]; push_cast; rfl
  obtain ⟨a1, a2, a3, a4⟩ := airy_ofReal (-(μ ^ (4 / 3 : ℝ) * pcfζ t))
  obtain ⟨q1, q2⟩ := pcfW_airy_repr hμ t (pcfζ t) (ofReal_ne_zero.2 hφ.ne')
  obtain ⟨u1, u2⟩ := pcfWUc_real μ t
  rw [u1, hy, a1, a2, pcfWK] at q1
  rw [u2, hy, a3, a4, pcfWK] at q2
  have hlc : (pcflr μ : ℂ) ≠ 0 := ofReal_ne_zero.2 l0
  have kk := (pcfk_facts (1 / 2 * μ ^ 2)).2.2
  have kkc : ((√(pcfk (1 / 2 * μ ^ 2))⁻¹ : ℝ) : ℂ) * (√(pcfk (1 / 2 * μ ^ 2)) : ℝ) = 1 := by rw [← ofReal_mul, kk, ofReal_one]
  have gen (x s s' : ℂ) (h : s' * s = 1) : x = pcflr μ / 2 * s * (2 * s' * x / pcflr μ) := by field_simp; linear_combination (-x) * h
  have hm8 : ((μ ^ (8 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hμ _).ne'
  have hP : (2 : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)) = (2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2))⁻¹ := by rw [mul_inv, Real.rpow_neg two_pos.le, Real.exp_neg]
  have hP0 : (0 : ℝ) < 2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) := by positivity
  rw [hP] at r2 ⊢
  generalize (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) = P at *
  have hPc : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hP0.ne'
  have r2c : ((√(pcfk (1 / 2 * μ ^ 2)) : ℝ) : ℂ) = r * (P : ℂ)⁻¹ := by rw [r2]; push_cast; rfl
  have r2c' : ((√(pcfk (1 / 2 * μ ^ 2))⁻¹ : ℝ) : ℂ) = r' * P := by rw [r2']; push_cast; rfl
  refine ⟨⟨_, _, fin (fun s hs => (hb s hs).1) k1 r1, fin (fun s hs => (hb s hs).2) k2 r1, ?_⟩, ⟨_, _, fin (fun s hs => (hb s hs).1) k1 r1', fin (fun s hs => (hb s hs).2) k2 r1', ?_⟩⟩
  · have e : (pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) = pcflr μ / 2 * (√(pcfk (1 / 2 * μ ^ 2)) : ℝ) * ((2 * √(pcfk (1 / 2 * μ ^ 2))⁻¹ * pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) / pcflr μ : ℝ) : ℂ) := by
      rw [ofReal_div, ofReal_mul, ofReal_mul, ofReal_ofNat]; exact gen _ _ _ kkc
    rw [e, q2, r2c, add_sub_cancel, add_sub_cancel, ofReal_div (Airy.BiD _), ofReal_mul (√π)]
    field_simp
  · have e : (pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) : ℂ) = pcflr μ / 2 * (√(pcfk (1 / 2 * μ ^ 2))⁻¹ : ℝ) * ((2 * √(pcfk (1 / 2 * μ ^ 2)) * pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) / pcflr μ : ℝ) : ℂ) := by
      rw [ofReal_div, ofReal_mul, ofReal_mul, ofReal_ofNat]; exact gen _ _ _ (by rw [mul_comm]; exact kkc)
    rw [e, q1, r2c', add_sub_cancel, add_sub_cancel, ofReal_div (Airy.AiD _), ofReal_mul (√π), ofReal_inv]
    field_simp

end Azurite.DLMF
