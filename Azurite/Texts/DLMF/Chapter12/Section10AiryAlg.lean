/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Elem
public import Azurite.Texts.DLMF.Chapter9.Section7AiD
public import Azurite.Texts.DLMF.Chapter9.Section2Connection

@[expose] public section

/-!
# DLMF §12.10(vii): the algebra of the expansions in Airy functions

At a point `t` let `ζ`, `φ` satisfy `⅔ζ^{3/2} = ξ`, `φ(t² − 1)^{¼} = ζ^{¼}`, `0 ≤ ph ζ ≤ π` (`LGAiry`), and `y = μ^{4/3}ζ`. The functions `𝒜`, `ℬ`, `𝒞`, `𝒟` are defined exactly by
`U = K(Ai(y)𝒜 + Ai′(y)μ^{−8/3}ℬ)`, `ΓV = K(Bi(y)𝒜 + Bi′(y)μ^{−8/3}ℬ)`, `K = 2π^{½}μ^{⅓}gφ`, and
`U′ = K₂(Ai(y)μ^{−4/3}𝒞 + Ai′(y)𝒟)`, `ΓV′ = K₂(Bi(y)μ^{−4/3}𝒞 + Bi′(y)𝒟)`, `K₂ = (2π)^{½}μ^{⅔}g/φ`.

With normalized Airy functions (`airyNa`, …) this is a linear system with determinant `2`, whose solution is `𝒜 = ½(N·b′ + N₊·a′)` and so on. The expansions of
`Section10Upper` and 9.7.5, 9.7.6 give expansions in `μ^{−2}` in which every second term cancels (`lg_combine`); the remaining coefficients are 12.10.42 and 12.10.46.
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### Normalized Airy functions -/

noncomputable def airyNa (y : ℂ) : ℂ := 2 * √π * y ^ (1 / 4 : ℂ) * cexp (airyZeta y) * airyAi y
noncomputable def airyNaD (y : ℂ) : ℂ := -(2 * √π * cexp (airyZeta y) / y ^ (1 / 4 : ℂ)) * airyAiD y
noncomputable def airyNb (y : ℂ) : ℂ := √π * y ^ (1 / 4 : ℂ) * cexp (-airyZeta y) * (airyBi y - I * airyAi y)
noncomputable def airyNbD (y : ℂ) : ℂ := √π * cexp (-airyZeta y) / y ^ (1 / 4 : ℂ) * (airyBiD y - I * airyAiD y)
noncomputable def airyNc (y : ℂ) : ℂ := -I * (√π * y ^ (1 / 4 : ℂ) * cexp (airyZeta y) * (airyBi y + I * airyAi y))
noncomputable def airyNcD (y : ℂ) : ℂ := I * (√π * cexp (airyZeta y) / y ^ (1 / 4 : ℂ) * (airyBiD y + I * airyAiD y))

theorem airyN_wronskian {y : ℂ} (hy : y ≠ 0) : airyNa y * airyNbD y + airyNaD y * airyNb y = 2 ∧ airyNc y * airyNbD y + airyNcD y * airyNb y = 2 := by
  have h4 : y ^ (1 / 4 : ℂ) ≠ 0 := fun h => hy ((cpow_eq_zero_iff _ _).1 h).1
  have hW := dlmf_9_2_7 y
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hpp : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hE : cexp (airyZeta y) * cexp (-airyZeta y) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [eq_div_iff hπ, ← hpp] at hW
  simp only [airyNa, airyNaD, airyNb, airyNbD, airyNc, airyNcD]
  generalize ((√π : ℝ) : ℂ) = s at *
  generalize cexp (airyZeta y) = E at *
  generalize cexp (-airyZeta y) = E' at *
  generalize y ^ (1 / 4 : ℂ) = q at *
  constructor
  · field_simp
    linear_combination (E * E') * hW + hE
  · field_simp
    linear_combination (-2 * I ^ 2 * E * E') * hW - 2 * I ^ 2 * hE - 2 * I_sq

/-- `Ai(y)`, `Ai′(y)` in `|ph y| ≤ π − δ`. -/
theorem airyNa_bound {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedSectorDLMF 0 (π - δ),
    ‖airyNa y - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyU k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1) ∧
    ‖airyNaD y - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1) := by
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  set S := Real.sin (δ / 2) ^ (3 * (n + 1)) * √(Real.sin (δ / 2)) with hS
  have hS0 : 0 < S := by have := Real.sqrt_pos.2 hs; positivity
  have hu (k : ℕ) := airyU_pos k
  refine ⟨(airyU (n + 1) + (airyU (n + 1) + (6 * n + 1) / 6 * airyU n)) / S, by have := hu n; have := hu (n + 1); positivity, fun y hy => ?_⟩
  have h1 := dlmf_9_7_5 hδ hδπ (n + 1) hy
  have h2 := dlmf_9_7_6 hδ hδπ n hy
  have w {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ airyU (n + 1) + (airyU (n + 1) + (6 * n + 1) / 6 * airyU n)) :
      a / (‖airyZeta y‖ ^ (n + 1) * Real.sin (δ / 2) ^ (3 * (n + 1)) * √(Real.sin (δ / 2))) ≤ (airyU (n + 1) + (airyU (n + 1) + (6 * n + 1) / 6 * airyU n)) / S / ‖airyZeta y‖ ^ (n + 1) := by
    rw [mul_assoc, ← hS, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ha' hS0.le) (by positivity)
  have p1 := hu (n + 1)
  have p2 : 0 ≤ (6 * (n : ℝ) + 1) / 6 * airyU n := by have := hu n; positivity
  exact ⟨h1.trans (w p1.le (by linarith)), h2.trans (w (by linarith) (by linarith))⟩

/-- `y e^{−iβ}` with `ph y − β ∈ (−π, π]`. -/
theorem airy_rot_args {y : ℂ} (hy : y ≠ 0) {β : ℝ} (h1 : -π < arg y - β) (h2 : arg y - β ≤ π) :
    y * cexp (-(β * I)) ≠ 0 ∧ arg (y * cexp (-(β * I))) = arg y - β ∧ (y * cexp (-(β * I))) ^ (1 / 4 : ℂ) = y ^ (1 / 4 : ℂ) * cexp (-(β / 4 * I)) ∧
      airyZeta (y * cexp (-(β * I))) = airyZeta y * cexp (-(3 * β / 2 * I)) := by
  have hne : y * cexp (-(β * I)) ≠ 0 := mul_ne_zero hy (Complex.exp_ne_zero _)
  have him : (log y - β * I).im = arg y - β := by simp [log_im]
  have hl : log (y * cexp (-(β * I))) = log y - β * I := by
    have e : y * cexp (-(β * I)) = cexp (log y - β * I) := by rw [Complex.exp_sub, Complex.exp_log hy, Complex.exp_neg, div_eq_mul_inv]
    rw [e, Complex.log_exp] <;> rw [him] <;> assumption
  refine ⟨hne, by rw [← log_im, hl, him], ?_, ?_⟩
  · rw [cpow_def_of_ne_zero hne, cpow_def_of_ne_zero hy, hl, ← Complex.exp_add]; congr 1; ring
  · rw [airyZeta, airyZeta, cpow_def_of_ne_zero hne, cpow_def_of_ne_zero hy, hl, mul_assoc (2 / 3 : ℂ), ← Complex.exp_add]; congr 2; ring

/-- `w = e^{πi/6}`. -/
theorem airy_w : ∃ w : ℂ, w ≠ 0 ∧ w ^ 3 = I ∧ w⁻¹ = -I * w ^ 2 ∧ cexp (π * I / 6) = w ∧ cexp (π * I / 3) = w ^ 2 ∧ cexp (-(π * I / 3)) = (w ^ 2)⁻¹ ∧
    cexp (2 * π * I / 3) = w ^ 4 ∧ cexp (-(2 * π * I / 3)) = (w ^ 4)⁻¹ := by
  have w3 : cexp (π * I / 6) ^ 3 = I := by rw [← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * (π * I / 6) = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
  have w2 : cexp (π * I / 3) = cexp (π * I / 6) ^ 2 := by rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have w4 : cexp (2 * π * I / 3) = cexp (π * I / 6) ^ 4 := by rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨cexp (π * I / 6), Complex.exp_ne_zero _, w3, ?_, rfl, w2, by rw [Complex.exp_neg, w2], w4, by rw [Complex.exp_neg, w4]⟩
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (-I) * w3 - I_sq

/-- 9.2.11 differentiated. -/
theorem airy_connection_deriv (y : ℂ) :
    2 * (cexp (-(2 * π * I / 3)) * airyAiD (y * cexp (-(2 * π * I / 3)))) = cexp (-(π * I / 3)) * (airyAiD y + I * airyBiD y) ∧
    2 * (cexp (2 * π * I / 3) * airyAiD (y * cexp (2 * π * I / 3))) = cexp (π * I / 3) * (airyAiD y - I * airyBiD y) := by
  have hm (c : ℂ) : HasDerivAt (fun y : ℂ => y * c) c y := by simpa using (hasDerivAt_id y).mul_const c
  constructor
  · have d1 := ((hasDerivAt_airyAi (y * cexp (-(2 * π * I / 3)))).comp y (hm _)).const_mul 2
    have d2 := (((hasDerivAt_airyAi y).add ((hasDerivAt_airyBi y).const_mul I))).const_mul (cexp (-(π * I / 3)))
    have := d1.unique (d2.congr_of_eventuallyEq (Eventually.of_forall dlmf_9_2_11_upper))
    linear_combination this
  · have d1 := ((hasDerivAt_airyAi (y * cexp (2 * π * I / 3))).comp y (hm _)).const_mul 2
    have d2 := (((hasDerivAt_airyAi y).sub ((hasDerivAt_airyBi y).const_mul I))).const_mul (cexp (π * I / 3))
    have := d1.unique (d2.congr_of_eventuallyEq (Eventually.of_forall dlmf_9_2_11_lower))
    linear_combination this

theorem airyNb_eq {y : ℂ} (hy : y ≠ 0) (h0 : 0 ≤ arg y) : airyNb y = airyNa (y * cexp (-((2 * π / 3 : ℝ) * I))) ∧ airyNbD y = airyNaD (y * cexp (-((2 * π / 3 : ℝ) * I))) ∧
    airyZeta (y * cexp (-((2 * π / 3 : ℝ) * I))) = -airyZeta y ∧ y * cexp (-((2 * π / 3 : ℝ) * I)) ∈ closedSectorDLMF 0 (π - π / 6) := by
  have hπ := Real.pi_pos
  have ha := arg_le_pi y
  obtain ⟨hne, harg, h4, hZ⟩ := airy_rot_args hy (β := 2 * π / 3) (by linarith) (by linarith)
  have hZ' : airyZeta (y * cexp (-((2 * π / 3 : ℝ) * I))) = -airyZeta y := by
    rw [hZ, show -(3 * ((2 * π / 3 : ℝ) : ℂ) / 2 * I) = -(π * I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e0 : cexp (-((2 * π / 3 : ℝ) * I)) = cexp (-(2 * π * I / 3)) := by congr 1; push_cast; ring
  obtain ⟨w, hw0, w3, wi, v0, -, v1, -, v2⟩ := airy_w
  have v3 : cexp (-(((2 * π / 3 : ℝ) : ℂ) / 4 * I)) = w⁻¹ := by
    rw [← v0, ← Complex.exp_neg]; congr 1; push_cast; ring
  have h11 := dlmf_9_2_11_upper y
  have h11D := (airy_connection_deriv y).1
  have hq0 : y ^ (1 / 4 : ℂ) ≠ 0 := fun h => hy ((cpow_eq_zero_iff _ _).1 h).1
  refine ⟨?_, ?_, hZ', hne, by rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, harg, abs_le]; constructor <;> linarith⟩
  · rw [airyNb, airyNa, hZ', h4, v3, e0]
    rw [v1] at h11
    generalize airyAi (y * cexp (-(2 * π * I / 3))) = A at *
    have h : w ^ 2 * (2 * A) = airyAi y + I * airyBi y := by rw [h11]; field_simp
    have k : airyBi y - I * airyAi y = 2 * A * w⁻¹ := by rw [wi]; linear_combination I * h + airyBi y * I_sq
    rw [k]; ring
  · rw [airyNbD, airyNaD, hZ', h4, v3, e0]
    generalize airyAiD (y * cexp (-(2 * π * I / 3))) = A at *
    rw [v1, v2] at h11D
    have h : (w ^ 2)⁻¹ * (2 * A) = airyAiD y + I * airyBiD y := by field_simp at h11D ⊢; linear_combination h11D
    have k : airyBiD y - I * airyAiD y = -(2 * A * w) := by
      have e : (w ^ 2)⁻¹ * I = w := by rw [← w3]; field_simp
      linear_combination I * h + airyBiD y * I_sq - (2 * A) * e
    rw [k]; field_simp

theorem airyNc_eq {y : ℂ} (hy : y ≠ 0) (h0 : π / 2 ≤ arg y) : airyNc y = airyNa (y * cexp (-((4 * π / 3 : ℝ) * I))) ∧ airyNcD y = airyNaD (y * cexp (-((4 * π / 3 : ℝ) * I))) ∧
    airyZeta (y * cexp (-((4 * π / 3 : ℝ) * I))) = airyZeta y ∧ y * cexp (-((4 * π / 3 : ℝ) * I)) ∈ closedSectorDLMF 0 (π - π / 6) := by
  have hπ := Real.pi_pos
  have ha := arg_le_pi y
  obtain ⟨hne, harg, h4, hZ⟩ := airy_rot_args hy (β := 4 * π / 3) (by linarith) (by linarith)
  have hZ' : airyZeta (y * cexp (-((4 * π / 3 : ℝ) * I))) = airyZeta y := by
    rw [hZ, show -(3 * ((4 * π / 3 : ℝ) : ℂ) / 2 * I) = -(2 * π * I) by push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have e0 : cexp (-((4 * π / 3 : ℝ) * I)) = cexp (2 * π * I / 3) := by
    rw [show -(((4 * π / 3 : ℝ) : ℂ) * I) = 2 * π * I / 3 - 2 * π * I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have v3' : cexp (-(((4 * π / 3 : ℝ) : ℂ) / 4 * I)) = cexp (-(π * I / 3)) := by congr 1; push_cast; ring
  obtain ⟨w, hw0, w3, wi, -, v1, v1', v2, -⟩ := airy_w
  have v3 := v3'.trans v1'
  have h11 := dlmf_9_2_11_lower y
  have h11D := (airy_connection_deriv y).2
  have hq0 : y ^ (1 / 4 : ℂ) ≠ 0 := fun h => hy ((cpow_eq_zero_iff _ _).1 h).1
  refine ⟨?_, ?_, hZ', hne, by rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, harg, abs_le]; constructor <;> linarith⟩
  · rw [airyNc, airyNa, hZ', h4, v3, e0]
    rw [v1] at h11
    generalize airyAi (y * cexp (2 * π * I / 3)) = A at *
    have h : (w ^ 2)⁻¹ * (2 * A) = airyAi y - I * airyBi y := by rw [h11]; field_simp
    have k : airyBi y + I * airyAi y = I * ((w ^ 2)⁻¹ * (2 * A)) := by rw [h]; linear_combination airyBi y * I_sq
    rw [k]; linear_combination (-(√π * y ^ (1 / 4 : ℂ) * cexp (airyZeta y) * ((w ^ 2)⁻¹ * (2 * A)))) * I_sq
  · rw [airyNcD, airyNaD, hZ', h4, v3, e0]
    generalize airyAiD (y * cexp (2 * π * I / 3)) = A at *
    rw [v1, v2] at h11D
    have h : w ^ 2 * (2 * A) = airyAiD y - I * airyBiD y := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hw0) ?_
      linear_combination h11D
    have k : airyBiD y + I * airyAiD y = I * (w ^ 2 * (2 * A)) := by rw [h]; linear_combination airyBiD y * I_sq
    rw [k]; field_simp
    linear_combination A * I_sq

/-- Bounds for the three normalized pairs. -/
theorem exists_airyN_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℂ, y ≠ 0 → 0 ≤ arg y →
    (‖airyNb y - ∑ k ∈ Finset.range (n + 1), (airyU k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1) ∧
      ‖airyNbD y - ∑ k ∈ Finset.range (n + 1), (airyV k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1)) ∧
    (arg y ≤ 11 * π / 12 → ‖airyNa y - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyU k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1) ∧
      ‖airyNaD y - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1)) ∧
    (π / 2 ≤ arg y → ‖airyNc y - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyU k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1) ∧
      ‖airyNcD y - ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) / airyZeta y ^ k‖ ≤ C / ‖airyZeta y‖ ^ (n + 1)) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, h1, k1⟩ := airyNa_bound (δ := π / 6) (by positivity) (by linarith) n
  obtain ⟨C₂, h2, k2⟩ := airyNa_bound (δ := π / 12) (by positivity) (by linarith) n
  refine ⟨C₁ + C₂, by positivity, fun y hy h0 => ⟨?_, fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨e1, e2, e3, e4⟩ := airyNb_eq hy h0
    have := k1 _ e4
    rw [← e1, ← e2, e3, norm_neg] at this
    have hs (a : ℕ → ℝ) : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (a k : ℂ) / (-airyZeta y) ^ k = ∑ k ∈ Finset.range (n + 1), (a k : ℂ) / airyZeta y ^ k :=
      Finset.sum_congr rfl fun k _ => by
        rw [neg_pow (airyZeta y), mul_div_mul_left _ _ (pow_ne_zero k (by norm_num))]
    rw [hs, hs] at this
    exact ⟨this.1.trans (by gcongr; linarith), this.2.trans (by gcongr; linarith)⟩
  · have := k2 y ⟨hy, by rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, abs_of_nonneg h0]; linarith⟩
    exact ⟨this.1.trans (by gcongr; linarith), this.2.trans (by gcongr; linarith)⟩
  · obtain ⟨e1, e2, e3, e4⟩ := airyNc_eq hy ha
    have := k1 _ e4
    rw [← e1, ← e2, e3] at this
    exact ⟨this.1.trans (by gcongr; linarith), this.2.trans (by gcongr; linarith)⟩

/-! ### The elimination -/

/-- `∑_{i+j=s}qᵢwⱼ`. -/
noncomputable def lgConv (q w : ℕ → ℂ) (s : ℕ) : ℂ := ∑ p ∈ Finset.antidiagonal s, q p.1 * w p.2

/-- If `N ~ ∑qₛu^{−s}`, `N₊ ~ ∑(−1)ˢqₛu^{−s}`, `x ~ ∑(−1)ˢwₛu^{−s}`, `b ~ ∑wₛu^{−s}`, then `½(Nb + N₊x) ~ ∑_{s even}`, `½(N₊x − Nb) ~ −∑_{s odd}` of `lgConv q w s u^{−s}`. -/
theorem lg_combine {q w : ℕ → ℂ} {m : ℕ} {A ε u : ℝ} (hu : 1 ≤ u) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hq : ∀ i < m, ‖q i‖ ≤ A) (hw : ∀ i < m, ‖w i‖ ≤ A) {N P x b : ℂ}
    (h1 : ‖N - ∑ s ∈ Finset.range m, q s / (u : ℂ) ^ s‖ ≤ ε / u ^ m) (h2 : ‖P - ∑ s ∈ Finset.range m, (-1) ^ s * q s / (u : ℂ) ^ s‖ ≤ ε / u ^ m)
    (h3 : ‖x - ∑ s ∈ Finset.range m, (-1) ^ s * w s / (u : ℂ) ^ s‖ ≤ ε / u ^ m) (h4 : ‖b - ∑ s ∈ Finset.range m, w s / (u : ℂ) ^ s‖ ≤ ε / u ^ m) :
    ‖(N * b + P * x) / 2 - ∑ s ∈ Finset.range m, (1 + (-1) ^ s) / 2 * lgConv q w s / (u : ℂ) ^ s‖ ≤ (m ^ 2 * A ^ 2 + 2 * (m * A) * ε + ε ^ 2) / u ^ m ∧
    ‖(P * x - N * b) / 2 - ∑ s ∈ Finset.range m, ((-1) ^ s - 1) / 2 * lgConv q w s / (u : ℂ) ^ s‖ ≤ (m ^ 2 * A ^ 2 + 2 * (m * A) * ε + ε ^ 2) / u ^ m := by
  have hu0 : 0 < u := by linarith
  have hum : 1 ≤ u ^ m := one_le_pow₀ hu
  have hs (a : ℕ → ℂ) (ha : ∀ i < m, ‖a i‖ ≤ A) : ‖∑ s ∈ Finset.range m, a s / (u : ℂ) ^ s‖ ≤ m * A := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ A fun s hs => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]))
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hu)).trans (ha s (Finset.mem_range.1 hs))
  have hsgn {a : ℕ → ℂ} (ha : ∀ i < m, ‖a i‖ ≤ A) : ∀ i < m, ‖(-1) ^ i * a i‖ ≤ A := fun i hi => by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact ha i hi
  -- a product of two expansions
  have prod (a c : ℕ → ℂ) (ha : ∀ i < m, ‖a i‖ ≤ A) (hc : ∀ i < m, ‖c i‖ ≤ A) {X Y : ℂ} (hX : ‖X - ∑ s ∈ Finset.range m, a s / (u : ℂ) ^ s‖ ≤ ε / u ^ m)
      (hY : ‖Y - ∑ s ∈ Finset.range m, c s / (u : ℂ) ^ s‖ ≤ ε / u ^ m) :
      ‖X * Y - ∑ s ∈ Finset.range m, lgConv a c s / (u : ℂ) ^ s‖ ≤ (m ^ 2 * A ^ 2 + 2 * (m * A) * ε + ε ^ 2) / u ^ m := by
    have h0 := trunc_mul_le a c m hu ha hc
    have ea := hs a ha
    have ec := hs c hc
    set Sa := ∑ s ∈ Finset.range m, a s / (u : ℂ) ^ s
    set Sc := ∑ s ∈ Finset.range m, c s / (u : ℂ) ^ s
    have e : X * Y - ∑ s ∈ Finset.range m, lgConv a c s / (u : ℂ) ^ s = (Sa * Sc - ∑ s ∈ Finset.range m, lgConv a c s / (u : ℂ) ^ s) + (Sa * (Y - Sc) + (X - Sa) * Sc) + (X - Sa) * (Y - Sc) := by ring
    have hε' : 0 ≤ ε / u ^ m := by positivity
    have b1 : ‖Sa * (Y - Sc)‖ ≤ m * A * (ε / u ^ m) := by rw [norm_mul]; exact mul_le_mul ea hY (norm_nonneg _) (by positivity)
    have b2 : ‖(X - Sa) * Sc‖ ≤ ε / u ^ m * (m * A) := by rw [norm_mul]; exact mul_le_mul hX ec (norm_nonneg _) hε'
    have b3 : ‖(X - Sa) * (Y - Sc)‖ ≤ ε / u ^ m * ε := by
      rw [norm_mul]; exact mul_le_mul hX (hY.trans (div_le_self hε hum)) (norm_nonneg _) hε'
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h0 ((norm_add_le _ _).trans (add_le_add b1 b2))) b3).trans_eq ?_)
    ring
  have p1 := prod q w hq hw h1 h4
  have p2 := prod _ _ (hsgn hq) (hsgn hw) h2 h3
  have ep (s : ℕ) : lgConv (fun s => (-1) ^ s * q s) (fun s => (-1) ^ s * w s) s = (-1) ^ s * lgConv q w s := by
    rw [lgConv, lgConv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.1 hp, pow_add]; ring
  simp only [ep] at p2
  constructor
  · have e : (N * b + P * x) / 2 - ∑ s ∈ Finset.range m, (1 + (-1) ^ s) / 2 * lgConv q w s / (u : ℂ) ^ s =
        1 / 2 * ((N * b - ∑ s ∈ Finset.range m, lgConv q w s / (u : ℂ) ^ s) + (P * x - ∑ s ∈ Finset.range m, (-1) ^ s * lgConv q w s / (u : ℂ) ^ s)) := by
      have : ∑ s ∈ Finset.range m, (1 + (-1) ^ s) / 2 * lgConv q w s / (u : ℂ) ^ s = 1 / 2 * (∑ s ∈ Finset.range m, lgConv q w s / (u : ℂ) ^ s + ∑ s ∈ Finset.range m, (-1) ^ s * lgConv q w s / (u : ℂ) ^ s) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this]; ring
    rw [e, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [norm_add_le (N * b - ∑ s ∈ Finset.range m, lgConv q w s / (u : ℂ) ^ s) (P * x - ∑ s ∈ Finset.range m, (-1) ^ s * lgConv q w s / (u : ℂ) ^ s)]
  · have e : (P * x - N * b) / 2 - ∑ s ∈ Finset.range m, ((-1) ^ s - 1) / 2 * lgConv q w s / (u : ℂ) ^ s =
        1 / 2 * ((P * x - ∑ s ∈ Finset.range m, (-1) ^ s * lgConv q w s / (u : ℂ) ^ s) - (N * b - ∑ s ∈ Finset.range m, lgConv q w s / (u : ℂ) ^ s)) := by
      have : ∑ s ∈ Finset.range m, ((-1) ^ s - 1) / 2 * lgConv q w s / (u : ℂ) ^ s = 1 / 2 * (∑ s ∈ Finset.range m, (-1) ^ s * lgConv q w s / (u : ℂ) ^ s - ∑ s ∈ Finset.range m, lgConv q w s / (u : ℂ) ^ s) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this]; ring
    rw [e, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [norm_sub_le (P * x - ∑ s ∈ Finset.range m, (-1) ^ s * lgConv q w s / (u : ℂ) ^ s) (N * b - ∑ s ∈ Finset.range m, lgConv q w s / (u : ℂ) ^ s)]

end Azurite.DLMF
