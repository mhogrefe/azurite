/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section9

@[expose] public section

/-!
# DLMF 12.9.2–12.9.4: the expansions of `V`, and of `U` beyond `|ph z| = ¾π`

`z = eʷ`, `z^α = e^{αw}`, `ph z = ℑw`; `σ = ±1` is the choice of sign. Everything follows from 12.9.1 (`exists_pcfUN_bound`):

* 12.9.3 (`dlmf_12_9_3`, `¼π + δ ≤ σ ph z ≤ 5π/4 − δ`): 12.2.19 expresses `U(a, z)` by `U(a, −z)` and `U(−a, ∓iz)`, both in the range of 12.9.1.
* 12.9.4 (`dlmf_12_9_4`, `−¼π + δ ≤ σ ph z ≤ ¾π − δ`): 12.2.20. Each of the two series has its own error term.
* 12.9.2 (`dlmf_12_9_2_L`, `dlmf_12_9_2`): for `|ph z| ≤ ¼π − δ` the second term of 12.9.4 is `O(z^{−2N})` relative to the first (`exists_gauss_small`).
* "To obtain approximations for `U(a, −z)` and `V(a, −z)`": `dlmf_12_9_neg`, `|ph z| ≤ ¼π − δ`, from 12.2.15, 12.2.16.
-/

open Complex Set Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-- The first `N` terms of the series in 12.9.2: `∑_{s<N}(½ − a)₂ₛ/(s!(2z²)ˢ)`. -/
noncomputable def pcfBs (a : ℂ) (N : ℕ) (z : ℂ) : ℂ := ∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * (2 * z ^ 2) ^ s)

theorem pcfAs_mul_I (a z : ℂ) (N : ℕ) {ι : ℂ} (hι : ι ^ 2 = -1) : pcfAs (-a) N (ι * z) = pcfBs a N z := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
  have hi : ((-1 : ℂ) ^ s)⁻¹ = (-1) ^ s := inv_eq_of_mul_eq_one_left h
  rw [show 2 * (ι * z) ^ 2 = -1 * (2 * z ^ 2) by rw [mul_pow, hι]; ring, mul_pow (-1 : ℂ), ← sub_eq_add_neg]
  generalize (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) = P
  simp only [div_eq_mul_inv, mul_inv, hi]
  linear_combination (P * ((s ! : ℂ)⁻¹ * ((2 * z ^ 2) ^ s)⁻¹)) * h

theorem pcfAs_neg (a z : ℂ) (N : ℕ) : pcfAs a N (-z) = pcfAs a N z := by simp only [pcfAs, neg_sq]

/-- `e^{σπi} = −1`, `e^{−σπi/2} = −σi`. -/
theorem exp_sigma {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : cexp (-(σ * π * I)) = -1 ∧ cexp (-(σ * π / 2 * I)) = -σ * I ∧ cexp (σ * π / 2 * I) = σ * I := by
  have h1 := Complex.exp_pi_mul_I
  have h2 := exp_pi_div_two_mul_I
  rcases hσ with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [one_mul, Complex.exp_neg, h1]; norm_num
    · rw [one_mul, Complex.exp_neg, h2, inv_I]; ring
    · rw [one_mul, h2, one_mul]
  · refine ⟨?_, ?_, ?_⟩
    · rw [neg_one_mul, neg_mul, neg_neg, h1]
    · rw [show -(-1 * (π : ℂ) / 2 * I) = π / 2 * I by ring, h2]; ring
    · rw [show (-1 * (π : ℂ) / 2 * I) = -(π / 2 * I) by ring, Complex.exp_neg, h2, inv_I]; ring

/-- `U(−a, ∓iz)` by 12.9.1: `e^{¼z²}z^{a−½}e^{∓πi(a − ½)/2}pcfUN(−a, w ∓ ½πi)`. -/
theorem pcfU_neg_eq_pcfUN (a w : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    pcfU (-a) (-σ * I * cexp w) = cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w) * cexp (-((a - 1 / 2) * (σ * π / 2 * I))) * pcfUN (-a) (w - σ * π / 2 * I) := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : cexp (w - σ * π / 2 * I) = -σ * I * cexp w := by rw [sub_eq_add_neg, Complex.exp_add, (exp_sigma hσ).2.1]; ring
  have h := pcfU_eq_pcfUN (-a) (w - σ * π / 2 * I)
  rw [e, show -(1 / 4 * (-σ * I * cexp w) ^ 2) = 1 / 4 * cexp w ^ 2 by linear_combination (-(1 / 4) * cexp w ^ 2 * I ^ 2) * hs - (1 / 4 * cexp w ^ 2) * I_sq,
    show -((-a + 1 / 2) * (w - σ * π / 2 * I)) = (a - 1 / 2) * w + -((a - 1 / 2) * (σ * π / 2 * I)) by ring, Complex.exp_add] at h
  rw [h]; ring

/-- `U(a, −z)` by 12.9.1. -/
theorem pcfU_neg_arg_eq_pcfUN (a w : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    pcfU a (-cexp w) = cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) * cexp ((a + 1 / 2) * (σ * π * I)) * pcfUN a (w - σ * π * I) := by
  have e : cexp (w - σ * π * I) = -cexp w := by rw [sub_eq_add_neg, Complex.exp_add, (exp_sigma hσ).1]; ring
  have h := pcfU_eq_pcfUN a (w - σ * π * I)
  rw [e, neg_sq, show -((a + 1 / 2) * (w - σ * π * I)) = -((a + 1 / 2) * w) + (a + 1 / 2) * (σ * π * I) by ring, Complex.exp_add] at h
  rw [h]; ring

/-- 12.2.19 in terms of `pcfUN`. -/
theorem pcfU_two_terms (a w : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : pcfU a (cexp w) =
    cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) * pcfUN a (w - σ * π * I) +
      σ * I * (√(2 * π) / Gamma (1 / 2 + a)) * cexp (-(σ * I * π * a)) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * pcfUN (-a) (w - σ * π / 2 * I) := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h := dlmf_12_2_19 a (cexp w) (σ := -σ) (by rcases hσ with rfl | rfl; exacts [Or.inr rfl, Or.inl (neg_neg 1)])
  rw [pcfU_neg_eq_pcfUN a w hσ, pcfU_neg_arg_eq_pcfUN a w hσ] at h
  have e1 : cexp (-σ * (π * a * I)) * cexp ((a + 1 / 2) * (σ * π * I)) = σ * I := by
    rw [← Complex.exp_add, ← (exp_sigma hσ).2.2]; congr 1; ring
  have e2 : cexp (-σ * (π * (a / 2 - 1 / 4) * I)) * cexp (-((a - 1 / 2) * (σ * π / 2 * I))) = σ * I * cexp (-(σ * I * π * a)) := by
    calc _ = cexp (σ * π / 2 * I) * cexp (-(σ * I * π * a)) := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      _ = _ := by rw [(exp_sigma hσ).2.2]
  rw [h]
  linear_combination (-σ * I * (cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) * pcfUN a (w - σ * π * I))) * e1 +
    (√(2 * π) / Gamma (1 / 2 + a) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * pcfUN (-a) (w - σ * π / 2 * I)) * e2 -
    (cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) * pcfUN a (w - σ * π * I)) * (I ^ 2 * hs + I_sq)

/-- 12.2.20 in terms of `pcfUN`. -/
theorem pcfV_two_terms (a w : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : pcfV a (cexp w) =
    √(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * pcfUN (-a) (w - σ * π / 2 * I) +
      σ * (I / Gamma (1 / 2 - a)) * (cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w))) * pcfUN a w := by
  have h := dlmf_12_2_20 a (cexp w) (σ := -σ) (by rcases hσ with rfl | rfl; exacts [Or.inr rfl, Or.inl (neg_neg 1)])
  rw [pcfU_neg_eq_pcfUN a w hσ, pcfU_eq_pcfUN] at h
  have e2 : cexp (- -σ * (π * (a / 2 - 1 / 4) * I)) * cexp (-((a - 1 / 2) * (σ * π / 2 * I))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  rw [h]
  linear_combination (√(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * pcfUN (-a) (w - σ * π / 2 * I)) * e2

/-- The sign as a real number. -/
theorem shift_im (w : ℂ) (σ c : ℝ) : (w - σ * c * I).im = w.im - σ * c ∧ (w - σ * c * I).re = w.re := by
  constructor <;> simp

/-- `pcfUN(−a, w ∓ ½πi) = ∑_{s<N}(½ − a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N})` for `|ph z ∓ ½π| ≤ ¾π − δ`. -/
theorem exists_pcfUN_bound_shift (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (w : ℂ), σ = 1 ∨ σ = -1 → 0 ≤ w.re →
    (|w.im - σ * (π / 2)| ≤ 3 / 4 * π - δ → ‖pcfUN (-a) (w - σ * π / 2 * I) - pcfBs a N (cexp w)‖ ≤ C * Real.exp (-(2 * N * w.re))) ∧
    (|w.im - σ * π| ≤ 3 / 4 * π - δ → ‖pcfUN a (w - σ * π * I) - pcfAs a N (cexp w)‖ ≤ C * Real.exp (-(2 * N * w.re))) := by
  obtain ⟨C₁, h1, b1⟩ := exists_pcfUN_bound (-a) hδ N
  obtain ⟨C₂, h2, b2⟩ := exists_pcfUN_bound a hδ N
  refine ⟨C₁ + C₂, by positivity, fun σ w hσ hr => ?_⟩
  have hσ' : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hs : (σ : ℂ) ^ 2 = 1 := by rcases hσ' with h | h <;> rw [h] <;> norm_num
  obtain ⟨i1, r1⟩ := shift_im w σ (π / 2)
  obtain ⟨i2, r2⟩ := shift_im w σ π
  rw [show (σ : ℂ) * ((π / 2 : ℝ) : ℂ) = σ * π / 2 by push_cast; ring] at i1 r1
  have hE := (Real.exp_pos (-(2 * N * w.re))).le
  constructor
  · intro hw
    have h := b1 (w - σ * π / 2 * I) (by rwa [i1]) (by rwa [r1])
    rw [r1, show cexp (w - σ * π / 2 * I) = -σ * I * cexp w by rw [sub_eq_add_neg, Complex.exp_add, (exp_sigma hσ').2.1]; ring,
      pcfAs_mul_I a (cexp w) N (by linear_combination I ^ 2 * hs + I_sq)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hE)
  · intro hw
    have h := b2 (w - σ * π * I) (by rwa [i2]) (by rwa [r2])
    rw [r2, show cexp (w - σ * π * I) = -cexp w by rw [sub_eq_add_neg, Complex.exp_add, (exp_sigma hσ').1]; ring, pcfAs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hE)

/-- **DLMF 12.9.3**, `z = eʷ`, uniformly in `¼π + δ ≤ ±ph z ≤ 5π/4 − δ`:
`U(a, z) = e^{−¼z²}z^{−a−½}(∑_{s<N}(−1)ˢ(½ + a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N})) ± i(√(2π)/Γ(½ + a))e^{∓iπa}e^{¼z²}z^{a−½}(∑_{s<N}(½ − a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N}))`. -/
theorem dlmf_12_9_3 (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, ∀ (σ : ℝ) (w : ℂ), σ = 1 ∨ σ = -1 → 1 / 4 * π + δ ≤ σ * w.im → σ * w.im ≤ 5 / 4 * π - δ → 0 ≤ w.re →
    ∃ ρ₁ ρ₂ : ℂ, ‖ρ₁‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧ ‖ρ₂‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧ pcfU a (cexp w) =
      cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) *
        (∑ s ∈ Finset.range N, (-1) ^ s * ((ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * (2 * cexp w ^ 2) ^ s)) + ρ₁) +
      σ * I * (√(2 * π) / Gamma (1 / 2 + a)) * cexp (-(σ * I * π * a)) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) *
        (∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * (2 * cexp w ^ 2) ^ s) + ρ₂) := by
  obtain ⟨C, -, h⟩ := exists_pcfUN_bound_shift a hδ N
  refine ⟨C, fun σ w hσ h1 h2 hr => ?_⟩
  obtain ⟨b1, b2⟩ := h σ w hσ hr
  have hσ' : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hπ := Real.pi_pos
  refine ⟨_, _, b2 ?_, b1 ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · rw [pcfU_two_terms a w hσ']; unfold pcfAs pcfBs; rw [add_sub_cancel, add_sub_cancel]

/-- **DLMF 12.9.4**, `z = eʷ`, uniformly in `−¼π + δ ≤ ±ph z ≤ ¾π − δ`:
`V(a, z) = √(2/π)e^{¼z²}z^{a−½}(∑_{s<N}(½ − a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N})) ± (i/Γ(½ − a))e^{−¼z²}z^{−a−½}(∑_{s<N}(−1)ˢ(½ + a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N}))`. -/
theorem dlmf_12_9_4 (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, ∀ (σ : ℝ) (w : ℂ), σ = 1 ∨ σ = -1 → -(1 / 4 * π) + δ ≤ σ * w.im → σ * w.im ≤ 3 / 4 * π - δ → 0 ≤ w.re →
    ∃ ρ₁ ρ₂ : ℂ, ‖ρ₁‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧ ‖ρ₂‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧ pcfV a (cexp w) =
      √(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) *
        (∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * (2 * cexp w ^ 2) ^ s) + ρ₁) +
      σ * (I / Gamma (1 / 2 - a)) * (cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w))) *
        (∑ s ∈ Finset.range N, (-1) ^ s * ((ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * (2 * cexp w ^ 2) ^ s)) + ρ₂) := by
  obtain ⟨C, hC, h⟩ := exists_pcfUN_bound_shift a hδ N
  obtain ⟨C', hC', h'⟩ := exists_pcfUN_bound a hδ N
  refine ⟨C + C', fun σ w hσ h1 h2 hr => ?_⟩
  have hσ' : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hπ := Real.pi_pos
  have hE := (Real.exp_pos (-(2 * N * w.re))).le
  refine ⟨_, _, ((h σ w hσ hr).1 ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hE), (h' w ?_ hr).trans (mul_le_mul_of_nonneg_right (by linarith) hE), ?_⟩
  · rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · rw [pcfV_two_terms a w hσ']; unfold pcfAs pcfBs; rw [add_sub_cancel, add_sub_cancel]

/-! ### The recessive term -/

/-- `ℜz² ≥ |z|² sin 2δ` for `|ph z| ≤ ¼π − δ`. -/
theorem re_exp_sq_ge {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : |w.im| ≤ π / 4 - δ) : Real.sin (2 * δ) * Real.exp (2 * w.re) ≤ (cexp w ^ 2).re := by
  have hπ := Real.pi_pos
  have h0 := abs_nonneg w.im
  rw [← Complex.exp_natCast_mul, exp_re, show (((2 : ℕ) : ℂ) * w).re = 2 * w.re by simp, show (((2 : ℕ) : ℂ) * w).im = 2 * w.im by simp, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (2 * w.im), abs_mul, abs_two]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

/-- `e^{−½z²}z^κ = O(z^{−2N})` uniformly in `|ph z| ≤ ¼π − δ`. -/
theorem exists_gauss_small (κ : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ π / 4 - δ → 0 ≤ w.re →
    ‖cexp (-(1 / 2 * cexp w ^ 2)) * cexp (κ * w)‖ ≤ C * Real.exp (-(2 * N * w.re)) := by
  have hπ := Real.pi_pos
  rcases lt_or_ge (π / 4) δ with h | h
  · exact ⟨0, le_rfl, fun w hw => absurd (abs_nonneg w.im) (by linarith)⟩
  set c := Real.sin (2 * δ)
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set M := κ.re + 2 * N
  refine ⟨Real.exp (M ^ 2 / (4 * c) + π * |κ.im|), (Real.exp_pos _).le, fun w hw hr => ?_⟩
  have h1 := re_exp_sq_ge hδ hw
  have h2 : 1 + 2 * w.re + 2 * w.re ^ 2 ≤ Real.exp (2 * w.re) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * w.re by linarith); linarith
  have h3 : -(κ.im * w.im) ≤ π * |κ.im| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [norm_mul, norm_exp, norm_exp, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [neg_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, mul_re]
  have h4 : c * w.re ^ 2 ≤ 1 / 2 * (cexp w ^ 2).re := by
    have := mul_le_mul_of_nonneg_left h2 hc.le
    nlinarith [mul_nonneg hc.le hr]
  have h5 : M * w.re - c * w.re ^ 2 ≤ M ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (M - 2 * c * w.re)]
  have h6 : M * w.re = κ.re * w.re + 2 * N * w.re := by simp only [M]; ring
  linarith

/-- `|pcfUN a w| ≤ C` for `|ph z| ≤ ¾π − δ`, `|z| ≥ 1`. -/
theorem exists_pcfUN_le (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ 3 / 4 * π - δ → 0 ≤ w.re → ‖pcfUN a w‖ ≤ C := by
  obtain ⟨C, h0, h⟩ := exists_pcfUN_bound a hδ 0
  exact ⟨C, h0, fun w hw hr => by simpa [pcfAs] using h w hw hr⟩

/-- `e^{−¼z²}z^{−a−½} = e^{¼z²}z^{a−½}·e^{−½z²}z^{−2a}`. -/
theorem recessive_eq (a w : ℂ) : cexp (-(1 / 4 * cexp w ^ 2)) * cexp (-((a + 1 / 2) * w)) =
    cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w) * (cexp (-(1 / 2 * cexp w ^ 2)) * cexp (-(2 * a) * w)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

/-- 12.9.2 with a multiple of `U(a, z)` added, `|ph z| ≤ ¼π − δ`. -/
theorem exists_pcfV_add_bound (a β : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ π / 4 - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧
    pcfV a (cexp w) + β * pcfU a (cexp w) = √(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * (pcfBs a N (cexp w) + ρ) := by
  have hπ := Real.pi_pos
  have hs0 : ((√(2 / π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨C₁, h1, b1⟩ := exists_pcfUN_bound_shift a hδ N
  obtain ⟨C₂, h2, b2⟩ := exists_gauss_small (-(2 * a)) hδ N
  obtain ⟨C₃, h3, b3⟩ := exists_pcfUN_le a hδ
  set g : ℂ := (I / Gamma (1 / 2 - a) + β) / √(2 / π)
  refine ⟨C₁ + ‖g‖ * (C₂ * C₃), by positivity, fun w hw hr => ⟨(pcfUN (-a) (w - (1 : ℝ) * π / 2 * I) - pcfBs a N (cexp w)) +
    g * ((cexp (-(1 / 2 * cexp w ^ 2)) * cexp (-(2 * a) * w)) * pcfUN a w), ?_, ?_⟩⟩
  · obtain ⟨l, u⟩ := abs_le.1 hw
    have k1 := (b1 1 w (Or.inl rfl) hr).1 (by rw [abs_le]; constructor <;> linarith)
    have k2 := b2 w hw hr
    have k3 := b3 w (hw.trans (by linarith)) hr
    rw [add_mul C₁]
    refine (norm_add_le _ _).trans (add_le_add k1 ?_)
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc _ ≤ C₂ * Real.exp (-(2 * N * w.re)) * C₃ := mul_le_mul k2 k3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have h := pcfV_two_terms a w (Or.inl rfl)
    rw [h, pcfU_eq_pcfUN, recessive_eq, ofReal_one]
    have hg : √(2 / π) * g = I / Gamma (1 / 2 - a) + β := mul_div_cancel₀ _ hs0
    linear_combination (-(cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w) * (cexp (-(1 / 2 * cexp w ^ 2)) * cexp (-(2 * a) * w)) * pcfUN a w)) * hg

/-- **DLMF 12.9.2**, `z = eʷ`: `V(a, z) = √(2/π)e^{¼z²}z^{a−½}(∑_{s<N}(½ − a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N}))`, uniformly in `|ph z| ≤ ¼π − δ`. -/
theorem dlmf_12_9_2_L (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ π / 4 - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧
    pcfV a (cexp w) = √(2 / π) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) *
      (∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * (2 * cexp w ^ 2) ^ s) + ρ) := by
  obtain ⟨C, -, h⟩ := exists_pcfV_add_bound a 0 hδ N
  simp only [zero_mul, add_zero] at h
  exact ⟨C, h⟩

/-- **DLMF 12.9.2**, principal values: uniformly in `|ph z| ≤ ¼π − δ`, `|z| ≥ 1`. -/
theorem dlmf_12_9_2 (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ C : ℝ, ∀ z : ℂ, |arg z| ≤ π / 4 - δ → 1 ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖z‖ ^ (-(2 * N : ℤ)) ∧
    pcfV a z = √(2 / π) * cexp (1 / 4 * z ^ 2) * z ^ (a - 1 / 2) *
      (∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * (2 * z ^ 2) ^ s) + ρ) := by
  obtain ⟨C, h⟩ := dlmf_12_9_2_L a hδ N
  refine ⟨C, fun z hz h1 => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨ρ, hρ, e⟩ := h (log z) (by rwa [log_im]) (by rw [log_re]; exact Real.log_nonneg h1)
  rw [Complex.exp_log hz0] at e
  refine ⟨ρ, hρ.trans_eq ?_, ?_⟩
  · rw [log_re, show -(2 * (N : ℝ) * Real.log ‖z‖) = Real.log ‖z‖ * ((-(2 * N : ℤ) : ℤ) : ℝ) by push_cast; ring, ← Real.rpow_def_of_pos (by linarith), Real.rpow_intCast]
  · rw [e, cpow_def_of_ne_zero hz0, mul_comm (log z)]; ring

/-- **§12.9(i)**, `U(a, −z)` and `V(a, −z)`, uniformly in `|ph z| ≤ ¼π − δ`: with `S = ∑_{s<N}(½ − a)₂ₛ/(s!(2z²)ˢ) + O(z^{−2N})`,
`U(a, −z) = (√(2π)/Γ(½ + a))e^{¼z²}z^{a−½}S` if `a ≠ −½, −3/2, …`, `V(a, −z) = √(2/π)sin(πa)e^{¼z²}z^{a−½}S` if `a ∉ ℤ`. (In the excluded cases these are multiples of
`U(a, z)`: 12.2.15, 12.2.16.) -/
theorem dlmf_12_9_neg (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ((∀ n : ℕ, 1 / 2 + a ≠ -n) → ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ π / 4 - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧
      pcfU a (-cexp w) = √(2 * π) / Gamma (1 / 2 + a) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * (pcfBs a N (cexp w) + ρ)) ∧
    (Complex.sin (π * a) ≠ 0 → ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ π / 4 - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(2 * N * w.re)) ∧
      pcfV a (-cexp w) = √(2 / π) * Complex.sin (π * a) * (cexp (1 / 4 * cexp w ^ 2) * cexp ((a - 1 / 2) * w)) * (pcfBs a N (cexp w) + ρ)) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · intro ha
    have hG := Complex.Gamma_ne_zero ha
    obtain ⟨C, -, h⟩ := exists_pcfV_add_bound a (-Complex.sin (π * a) * Gamma (1 / 2 + a) / π) hδ N
    refine ⟨C, fun w hw hr => ?_⟩
    obtain ⟨ρ, hρ, e⟩ := h w hw hr
    refine ⟨ρ, hρ, ?_⟩
    have hs : ((√(2 * π) : ℝ) : ℂ) = π * √(2 / π) := by
      have : √(2 * π) = π * √(2 / π) := by
        rw [show 2 * π = π ^ 2 * (2 / π) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]
      rw [this]; push_cast; rfl
    have e' : pcfU a (-cexp w) = π / Gamma (1 / 2 + a) * (pcfV a (cexp w) + -Complex.sin (π * a) * Gamma (1 / 2 + a) / π * pcfU a (cexp w)) := by
      rw [dlmf_12_2_15]
      generalize Gamma (1 / 2 + a) = G at hG ⊢
      field_simp; ring
    rw [e', e, hs]; ring
  · intro ha
    obtain ⟨C, -, h⟩ := exists_pcfV_add_bound a (Complex.cos (π * a) / Gamma (1 / 2 - a) / Complex.sin (π * a)) hδ N
    refine ⟨C, fun w hw hr => ?_⟩
    obtain ⟨ρ, hρ, e⟩ := h w hw hr
    refine ⟨ρ, hρ, ?_⟩
    have e' : pcfV a (-cexp w) = Complex.sin (π * a) * (pcfV a (cexp w) + Complex.cos (π * a) / Gamma (1 / 2 - a) / Complex.sin (π * a) * pcfU a (cexp w)) := by
      rw [dlmf_12_2_16, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha]; ring
    rw [e', e]; ring

end Azurite.DLMF
