/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13Gen
public import Azurite.Texts.DLMF.Chapter10.Section30

@[expose] public section

/-!
# DLMF 9.13.9–9.13.12: asymptotics of `A_n(±z)`, `B_n(±z)`

With `ph ζ = ph z/(2p)`, the sectors `|ph z| ≤ 3pπ − δ`, `2pπ − δ`, `pπ − δ` are `|ph ζ| ≤ 3π/2 − δ′`, `π − δ′`,
`½π − δ′`: the ranges of `K_p(ζ) ∼ (π/(2ζ))^{1/2}e^{−ζ}` (10.25.3), of the two-term formula for `J_{±p}`, and of
`I_{±p}(ζ) ∼ (2πζ)^{−1/2}e^ζ` (10.30.4), all with relative error `O(ζ⁻¹)`. For the second,
`πi(J_{−p} + J_p)(ζ) = 2cos(½pπ)(K_p(ζe^{−πi/2}) − K_p(ζe^{πi/2}))` and
`πi(J_{−p} − J_p)(ζ) = 2i sin(½pπ)(K_p(ζe^{−πi/2}) + K_p(ζe^{πi/2}))` (10.27.9). Theorems `…_L` are on the logarithmic
surface; since `3pπ ≤ π` for `n ≥ 1`, DLMF's statements are for principal values.
-/

open Complex Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Constants and sectors -/

theorem genAiryLogZeta_abs_im {n : ℕ} {w : ℂ} {δ c : ℝ}
    (h : |w.im| ≤ 2 * c * genAiryP n * π - δ) :
    |(genAiryLogZeta n w).im| ≤ c * π - min (δ * ((n + 2) / 2)) (π / 2) := by
  have hn : (0 : ℝ) < (n + 2) / 2 := by positivity
  have e : 2 * c * genAiryP n * π * ((n + 2) / 2) = c * π := by rw [genAiryP]; field_simp
  rw [genAiryLogZeta_im, abs_mul, abs_of_pos hn]
  have h1 := mul_le_mul_of_nonneg_left h hn.le
  have h2 := min_le_left (δ * ((n + 2 : ℝ) / 2)) (π / 2)
  linarith

theorem genAiry_delta_pos (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < min (δ * ((n + 2 : ℝ) / 2)) (π / 2) ∧ min (δ * ((n + 2 : ℝ) / 2)) (π / 2) ≤ π / 2 :=
  ⟨lt_min (by positivity) (by positivity), min_le_right _ _⟩

/-- `ℜw` large makes `ℜ ln ζ` large. -/
theorem genAiryLogZeta_re_ge (n : ℕ) (R : ℝ) : ∃ R' : ℝ, ∀ w : ℂ, R' ≤ w.re → R ≤ (genAiryLogZeta n w).re := by
  have hn : (0 : ℝ) < (n + 2) / 2 := by positivity
  refine ⟨(R - Real.log (2 * genAiryP n)) / ((n + 2) / 2), fun w hw => ?_⟩
  rw [div_le_iff₀ hn] at hw
  rw [genAiryLogZeta, add_re, ofReal_re, show (((n : ℂ) + 2) / 2) = (((n + 2) / 2 : ℝ) : ℂ) by push_cast; ring,
    re_ofReal_mul]
  linarith

/-- `z^{1/2}ζ^{−1/2} = (2p)^{−1/2}z^{−n/4}`. -/
theorem cexp_half_sub_genAiryLogZeta (n : ℕ) (w : ℂ) :
    cexp (w / 2) * cexp (-(genAiryLogZeta n w / 2)) = cexp (-(n / 4 * w)) * ((1 / √(2 * genAiryP n) : ℝ) : ℂ) := by
  have hp := genAiryP_pos n
  have e : (1 / √(2 * genAiryP n) : ℝ) = Real.exp (-(Real.log (2 * genAiryP n) / 2)) := by
    rw [← Real.log_sqrt (by positivity), Real.exp_neg, Real.exp_log (by positivity), one_div]
  rw [e, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, genAiryLogZeta]
  congr 1; push_cast; ring

theorem genAiry_const_A (n : ℕ) :
    2 * genAiryP n / π * √(π / 2) * (1 / √(2 * genAiryP n)) = √(genAiryP n / π) := by
  have hp := genAiryP_pos n
  have hπ := Real.pi_pos
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h1 := Real.mul_self_sqrt (show 0 ≤ π / 2 by positivity)
  have h2 := Real.mul_self_sqrt (show 0 ≤ 2 * genAiryP n by positivity)
  have ht := Real.sqrt_pos.2 (show 0 < 2 * genAiryP n by positivity)
  generalize √(π / 2) = s at *
  generalize √(2 * genAiryP n) = t at *
  field_simp
  linear_combination π * h2 - 4 * genAiryP n * h1

theorem genAiry_const_B (n : ℕ) :
    √(genAiryP n) * (2 / √(2 * π)) * (1 / √(2 * genAiryP n)) = 1 / √π := by
  have hp := genAiryP_pos n
  have hπ := Real.pi_pos
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le]
  have h1 := Real.mul_self_sqrt two_pos.le
  have hs := Real.sqrt_pos.2 hp
  have h2 := Real.sqrt_pos.2 (two_pos (α := ℝ))
  have h3 := Real.sqrt_pos.2 hπ
  field_simp
  nlinarith

theorem genAiryP_half_eq (n : ℕ) : (genAiryP n : ℂ) ^ (1 / 2 : ℂ) = ((√(genAiryP n) : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (genAiryP_pos n).le]; push_cast; rfl

/-- `K_ν(ζ) = (½π)^{1/2}ζ^{−1/2}e^{−ζ}N_ν(ζ)`. -/
theorem besselKL_eq_norm (ν w : ℂ) :
    besselKL ν w = ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w) * besselKNorm ν w := by
  have hπ := Real.pi_pos
  have h1 : √(π / 2) * √(2 / π) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp, Real.sqrt_one]
  have h1' : ((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 1 := by rw [← ofReal_mul, h1, ofReal_one]
  have h2 : cexp (-(w / 2)) * cexp (w / 2) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h3 : cexp (-cexp w) * cexp (cexp w) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [besselKNorm]
  linear_combination (-(besselKL ν w * (cexp (-(w / 2)) * cexp (w / 2)) * (cexp (-cexp w) * cexp (cexp w)))) * h1' -
    (besselKL ν w * (cexp (-cexp w) * cexp (cexp w))) * h2 - besselKL ν w * h3

theorem exp_neg_re_eq (C : ℝ) (w : ℂ) : C * Real.exp (-w.re) = C / ‖cexp w‖ := by
  rw [Complex.norm_exp, Real.exp_neg, div_eq_mul_inv]

/-! ### On the logarithmic surface -/

/-- **DLMF 9.13.9** on the surface, `|ph z| ≤ 3pπ − δ`. -/
theorem dlmf_9_13_9_L (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * genAiryP n * π - δ → R ≤ w.re →
    ∃ E : ℂ, ‖E‖ ≤ C / ‖cexp (genAiryLogZeta n w)‖ ∧ genAiryA n (cexp w) =
      ((√(genAiryP n / π) : ℝ) : ℂ) * sin (genAiryP n * π) * cexp (-(n / 4 * w)) *
        cexp (-cexp (genAiryLogZeta n w)) * (1 + E) := by
  obtain ⟨d0, d1⟩ := genAiry_delta_pos n hδ
  obtain ⟨C, R, h⟩ := dlmf_10_25_3 (genAiryP n) d0 d1
  obtain ⟨R', hR'⟩ := genAiryLogZeta_re_ge n R
  refine ⟨C, R', fun w h1 h2 => ⟨besselKNorm (genAiryP n) (genAiryLogZeta n w) - 1, ?_, ?_⟩⟩
  · rw [← exp_neg_re_eq]
    refine h _ ?_ (hR' w h2)
    have := genAiryLogZeta_abs_im (c := 3 / 2) (δ := δ) (n := n) (w := w) (by linarith)
    linarith
  · have hc := cexp_half_sub_genAiryLogZeta n w
    rw [(dlmf_9_13_4_L n w).1, besselKL_eq_norm, ← genAiry_const_A]
    push_cast at hc ⊢
    linear_combination (2 * genAiryP n / π * sin (genAiryP n * π) * ((√(π / 2) : ℝ) : ℂ) *
      cexp (-cexp (genAiryLogZeta n w)) * besselKNorm (genAiryP n) (genAiryLogZeta n w)) * hc

/-- **DLMF 9.13.11** on the surface, `|ph z| ≤ pπ − δ`. -/
theorem dlmf_9_13_11_L (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ genAiryP n * π - δ → R ≤ w.re →
    ∃ E : ℂ, ‖E‖ ≤ C / ‖cexp (genAiryLogZeta n w)‖ ∧ genAiryB n (cexp w) =
      ((1 / √π : ℝ) : ℂ) * cexp (-(n / 4 * w)) * cexp (cexp (genAiryLogZeta n w)) * (1 + E) := by
  obtain ⟨d0, d1⟩ := genAiry_delta_pos n hδ
  obtain ⟨C₁, R₁, h₁⟩ := dlmf_10_30_4_L (genAiryP n) d0 d1
  obtain ⟨C₂, R₂, h₂⟩ := dlmf_10_30_4_L (-genAiryP n) d0 d1
  obtain ⟨R', hR'⟩ := genAiryLogZeta_re_ge n (max R₁ R₂)
  set N : ℂ → ℂ → ℂ := fun ν Z => ((√(2 * π) : ℝ) : ℂ) * cexp (Z / 2) * cexp (-cexp Z) * besselIL ν Z with hN
  have hI : ∀ ν Z : ℂ, besselIL ν Z = ((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(Z / 2)) * cexp (cexp Z) * N ν Z := by
    intro ν Z
    have h1 : ((1 / √(2 * π) : ℝ) : ℂ) * ((√(2 * π) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, one_div_mul_cancel (by positivity), ofReal_one]
    have h2 : cexp (-(Z / 2)) * cexp (Z / 2) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h3 : cexp (cexp Z) * cexp (-cexp Z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp only [hN]
    linear_combination (-(besselIL ν Z * (cexp (-(Z / 2)) * cexp (Z / 2)) * (cexp (cexp Z) * cexp (-cexp Z)))) * h1 -
      (besselIL ν Z * (cexp (cexp Z) * cexp (-cexp Z))) * h2 - besselIL ν Z * h3
  refine ⟨(C₁ + C₂) / 2, R', fun w h1 h2 => ⟨((N (genAiryP n) (genAiryLogZeta n w) - 1) +
    (N (-genAiryP n) (genAiryLogZeta n w) - 1)) / 2, ?_, ?_⟩⟩
  · have him : |(genAiryLogZeta n w).im| ≤ π / 2 - min (δ * ((n + 2 : ℝ) / 2)) (π / 2) := by
      have := genAiryLogZeta_abs_im (c := 1 / 2) (δ := δ) (n := n) (w := w) (by linarith)
      linarith
    have k1 := h₁ _ him ((le_max_left _ _).trans (hR' w h2))
    have k2 := h₂ _ him ((le_max_right _ _).trans (hR' w h2))
    rw [exp_neg_re_eq] at k1 k2
    rw [norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
    ring
  · have hc := cexp_half_sub_genAiryLogZeta n w
    rw [(dlmf_9_13_4_L n w).2, hI, hI, genAiryP_half_eq, ← genAiry_const_B n]
    push_cast at hc ⊢
    linear_combination (((√(genAiryP n) : ℝ) : ℂ) * (1 / ((√(2 * π) : ℝ) : ℂ)) *
      cexp (cexp (genAiryLogZeta n w)) * (N (-genAiryP n) (genAiryLogZeta n w) +
        N (genAiryP n) (genAiryLogZeta n w))) * hc

/-- `πi(J_{−p} ± J_p)` through `K_p(ζe^{∓πi/2})`. -/
theorem besselJL_pm_eq (ν w : ℂ) :
    π * I * (besselJL (-ν) w + besselJL ν w) =
      2 * cos (ν * π / 2) * (besselKL ν (w - π / 2 * I) - besselKL ν (w + π / 2 * I)) ∧
    π * I * (besselJL (-ν) w - besselJL ν w) =
      2 * I * sin (ν * π / 2) * (besselKL ν (w - π / 2 * I) + besselKL ν (w + π / 2 * I)) := by
  have h1 := dlmf_10_27_9_L ν w
  have h2 := dlmf_10_27_9_L (-ν) w
  rw [dlmf_10_27_3_L, dlmf_10_27_3_L] at h2
  have e1 : cexp (ν * π * I / 2) = cos (ν * π / 2) + sin (ν * π / 2) * I := by
    rw [← Complex.exp_mul_I]; ring_nf
  have e2 : cexp (-(ν * π * I / 2)) = cos (ν * π / 2) - sin (ν * π / 2) * I := by
    rw [show -(ν * π * I / 2) = -(ν * π / 2) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [show -(-ν * π * I / 2) = ν * π * I / 2 by ring, show -ν * π * I / 2 = -(ν * π * I / 2) by ring] at h2
  rw [e1, e2] at h1 h2
  exact ⟨by linear_combination h1 + h2, by linear_combination h2 - h1⟩

/-- `K_ν(ζe^{∓πi/2}) = (½π)^{1/2}ζ^{−1/2}e^{±i(ζ + π/4)}N_ν`. -/
theorem besselKL_rot (ν w : ℂ) :
    besselKL ν (w - π / 2 * I) = ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp ((cexp w + π / 4) * I) *
      besselKNorm ν (w - π / 2 * I) ∧
    besselKL ν (w + π / 2 * I) = ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-(cexp w + π / 4) * I) *
      besselKNorm ν (w + π / 2 * I) := by
  have h1 : cexp (w - π / 2 * I) = -(I * cexp w) := by
    rw [Complex.exp_sub, Complex.exp_pi_div_two_mul_I, div_I]; ring
  constructor
  · rw [besselKL_eq_norm, h1, mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add, mul_assoc _ (cexp _) (cexp _),
      ← Complex.exp_add]
    congr 3; ring
  · rw [besselKL_eq_norm, exp_add_half_pi_I, mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add,
      mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add]
    congr 3; ring

/-- The error of `e^{iα}(1 + a) ∓ e^{−iα}(1 + b)`. -/
theorem norm_osc_error_le (α a b : ℂ) {ε : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) (s : ℂ) (hs : ‖s‖ = 1) :
    ‖cexp (α * I) * a + s * (cexp (-α * I) * b)‖ ≤ Real.exp |α.im| * (2 * ε) := by
  have h1 : ‖cexp (α * I)‖ ≤ Real.exp |α.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
    rw [mul_I_re]; exact neg_le_abs _
  have h2 : ‖cexp (-α * I)‖ ≤ Real.exp |α.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
    rw [mul_I_re, neg_im, neg_neg]; exact le_abs_self _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hs, one_mul]
  have := mul_le_mul h1 ha (norm_nonneg _) (Real.exp_pos _).le
  have := mul_le_mul h2 hb (norm_nonneg _) (Real.exp_pos _).le
  linarith

/-- The oscillatory formulas for `J_{−p} ± J_p`, `|ph ζ| ≤ π − δ`. -/
theorem besselJL_pm_asymp (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) : ∃ C R : ℝ, ∀ w : ℂ,
    |w.im| ≤ π - δ → R ≤ w.re → ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C / ‖cexp w‖ ∧ ‖E₂‖ ≤ C / ‖cexp w‖ ∧
    π * (besselJL (-ν) w + besselJL ν w) = 4 * cos (ν * π / 2) * ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) *
      (cos (cexp w - π / 4) + Real.exp |(cexp w).im| * E₁) ∧
    π * (besselJL (-ν) w - besselJL ν w) = -(4 * sin (ν * π / 2) * ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) *
      (sin (cexp w - π / 4) + Real.exp |(cexp w).im| * E₂)) := by
  obtain ⟨C, R, h⟩ := dlmf_10_25_3 ν hδ hδ'
  refine ⟨C, R, fun w h1 h2 => ?_⟩
  have h1' := abs_le.1 h1
  set a := besselKNorm ν (w - π / 2 * I) - 1 with ha
  set b := besselKNorm ν (w + π / 2 * I) - 1 with hb
  have ia : (w - π / 2 * I).im = w.im - π / 2 := by simp
  have ib : (w + π / 2 * I).im = w.im + π / 2 := by simp
  have ra : (w - π / 2 * I).re = w.re := by simp
  have rb : (w + π / 2 * I).re = w.re := by simp
  have na := h (w - π / 2 * I) (by rw [ia, abs_le]; constructor <;> linarith) (by rwa [ra])
  have nb := h (w + π / 2 * I) (by rw [ib, abs_le]; constructor <;> linarith) (by rwa [rb])
  rw [ra, exp_neg_re_eq] at na
  rw [rb, exp_neg_re_eq] at nb
  set α := cexp w + π / 4 with hα
  have him : α.im = (cexp w).im := by
    rw [hα, add_im, show ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_im, add_zero]
  have hX := Real.exp_pos |(cexp w).im|
  have hXc : ((Real.exp |(cexp w).im| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hX.ne'
  set e₁ := cexp (α * I) * a + (-1) * (cexp (-α * I) * b)
  set e₂ := cexp (α * I) * a + 1 * (cexp (-α * I) * b)
  have b1 := norm_osc_error_le α a b na nb (-1) (by simp)
  have b2 := norm_osc_error_le α a b na nb 1 (by simp)
  rw [him] at b1 b2
  have hcos : cos (cexp w - π / 4) = sin α := by
    rw [← Complex.cos_pi_div_two_sub, ← Complex.cos_neg]; congr 1; rw [hα]; ring
  have hsin : sin (cexp w - π / 4) = -cos α := by
    rw [← Complex.sin_pi_div_two_sub, ← Complex.sin_neg]; congr 1; rw [hα]; ring
  have t1 : cexp (α * I) = cos α + sin α * I := Complex.exp_mul_I α
  have t2 : cexp (-α * I) = cos α - sin α * I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  obtain ⟨j1, j2⟩ := besselJL_pm_eq ν w
  obtain ⟨k1, k2⟩ := besselKL_rot ν w
  rw [show besselKNorm ν (w - π / 2 * I) = 1 + a by rw [ha]; ring] at k1
  rw [show besselKNorm ν (w + π / 2 * I) = 1 + b by rw [hb]; ring] at k2
  rw [k1, k2] at j1 j2
  have bnd : ∀ {e s : ℂ}, ‖e‖ ≤ Real.exp |(cexp w).im| * (2 * (C / ‖cexp w‖)) → ‖s‖ = 1 →
      ‖s * e / (2 * ((Real.exp |(cexp w).im| : ℝ) : ℂ))‖ ≤ C / ‖cexp w‖ := fun {e s} he hs => by
    rw [norm_div, norm_mul, norm_mul, hs, one_mul, norm_real, Real.norm_of_nonneg hX.le, RCLike.norm_ofNat,
      div_le_iff₀ (by positivity)]
    linarith
  refine ⟨-I * e₁ / (2 * ((Real.exp |(cexp w).im| : ℝ) : ℂ)), (-1) * e₂ / (2 * ((Real.exp |(cexp w).im| : ℝ) : ℂ)),
    bnd b1 (by simp), bnd b2 (by simp), ?_, ?_⟩
  · have hd : cexp (α * I) * (1 + a) - cexp (-α * I) * (1 + b) = 2 * I * sin α + e₁ := by
      simp only [e₁]; rw [t1, t2]; ring
    rw [hcos, show ((Real.exp |(cexp w).im| : ℝ) : ℂ) * (-I * e₁ / (2 * ((Real.exp |(cexp w).im| : ℝ) : ℂ))) =
      -I * e₁ / 2 by field_simp]
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination j1 + (2 * cos (ν * π / 2) * ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2))) * hd +
      (2 * cos (ν * π / 2) * ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2)) * e₁) * I_sq
  · have hd : cexp (α * I) * (1 + a) + cexp (-α * I) * (1 + b) = 2 * cos α + e₂ := by
      simp only [e₂]; rw [t1, t2]; ring
    rw [hsin, show ((Real.exp |(cexp w).im| : ℝ) : ℂ) * ((-1) * e₂ / (2 * ((Real.exp |(cexp w).im| : ℝ) : ℂ))) =
      -e₂ / 2 by field_simp]
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination j2 + (2 * I * sin (ν * π / 2) * ((√(π / 2) : ℝ) : ℂ) * cexp (-(w / 2))) * hd

/-- **DLMF 9.13.10**, **9.13.12**, `n` odd, on the surface, `|ph z| ≤ 2pπ − δ`. -/
theorem dlmf_9_13_10_12_odd_L {n : ℕ} (hn : Odd n) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ w : ℂ,
    |w.im| ≤ 2 * genAiryP n * π - δ → R ≤ w.re → ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C / ‖cexp (genAiryLogZeta n w)‖ ∧
    ‖E₂‖ ≤ C / ‖cexp (genAiryLogZeta n w)‖ ∧
    genAiryA n (-cexp w) = 2 * ((√(genAiryP n / π) : ℝ) : ℂ) * cos (genAiryP n * π / 2) * cexp (-(n / 4 * w)) *
      (cos (cexp (genAiryLogZeta n w) - π / 4) + Real.exp |(cexp (genAiryLogZeta n w)).im| * E₁) ∧
    genAiryB n (-cexp w) = -(((2 / √π : ℝ) : ℂ) * sin (genAiryP n * π / 2) * cexp (-(n / 4 * w)) *
      (sin (cexp (genAiryLogZeta n w) - π / 4) + Real.exp |(cexp (genAiryLogZeta n w)).im| * E₂)) := by
  obtain ⟨d0, d1⟩ := genAiry_delta_pos n hδ
  obtain ⟨C, R, h⟩ := besselJL_pm_asymp (genAiryP n) d0 d1
  obtain ⟨R', hR'⟩ := genAiryLogZeta_re_ge n R
  refine ⟨C, R', fun w h1 h2 => ?_⟩
  have him := genAiryLogZeta_abs_im (c := 1) (δ := δ) (n := n) (w := w) (by linarith)
  rw [one_mul] at him
  obtain ⟨E₁, E₂, b1, b2, j1, j2⟩ := h _ him (hR' w h2)
  refine ⟨E₁, E₂, b1, b2, ?_, ?_⟩
  · have hc := cexp_half_sub_genAiryLogZeta n w
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [(dlmf_9_13_6_L n).1 hn w, ← genAiry_const_A]
    refine mul_left_cancel₀ hπ ?_
    generalize cos (cexp (genAiryLogZeta n w) - π / 4) + _ = T at j1 ⊢
    push_cast at hc ⊢
    have e : (π : ℂ) * (2 * (2 * genAiryP n / π * ((√(π / 2) : ℝ) : ℂ) * (1 / ((√(2 * genAiryP n) : ℝ) : ℂ))) *
        cos (genAiryP n * π / 2) * cexp (-(n / 4 * w)) * T) =
        4 * genAiryP n * ((√(π / 2) : ℝ) : ℂ) * (cexp (-(n / 4 * w)) * (1 / ((√(2 * genAiryP n) : ℝ) : ℂ))) *
          cos (genAiryP n * π / 2) * T := by field_simp; ring
    rw [e]
    linear_combination (genAiryP n * cexp (w / 2)) * j1 + (4 * genAiryP n * ((√(π / 2) : ℝ) : ℂ) *
      cos (genAiryP n * π / 2) * T) * hc
  · have hc := cexp_half_sub_genAiryLogZeta n w
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hpr := genAiryP_pos n
    have hk : √(genAiryP n) * (4 * √(π / 2)) * (1 / √(2 * genAiryP n)) = π * (2 / √π) := by
      have k1 := genAiry_const_B n
      have k2 : √(π / 2) = π / √(2 * π) := by
        rw [eq_div_iff (by positivity), ← Real.sqrt_mul (by positivity),
          show π / 2 * (2 * π) = π ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
      rw [k2]; linear_combination (2 * π) * k1
    have hk' : ((√(genAiryP n) : ℝ) : ℂ) * (4 * ((√(π / 2) : ℝ) : ℂ)) * (1 / ((√(2 * genAiryP n) : ℝ) : ℂ)) =
        π * ((2 / √π : ℝ) : ℂ) := by rw [← ofReal_mul π, ← hk]; push_cast; ring
    rw [(dlmf_9_13_7_L n).1 hn w, genAiryP_half_eq]
    refine mul_left_cancel₀ hπ ?_
    generalize sin (cexp (genAiryLogZeta n w) - π / 4) + _ = T at j2 ⊢
    rw [ofReal_div, ofReal_one] at hc
    linear_combination (((√(genAiryP n) : ℝ) : ℂ) * cexp (w / 2)) * j2 - (4 * ((√(genAiryP n) : ℝ) : ℂ) *
      ((√(π / 2) : ℝ) : ℂ) * sin (genAiryP n * π / 2) * T) * hc -
      (sin (genAiryP n * π / 2) * cexp (-(n / 4 * w)) * T) * hk'

/-! ### Principal values: DLMF's statements -/

/-- From the surface to principal values. -/
theorem genAiry_principal (n : ℕ) {C R θ : ℝ} {P : ℝ → ℂ → ℂ → ℂ → Prop}
    (h : ∀ w : ℂ, |w.im| ≤ θ → R ≤ w.re →
      P (C / ‖cexp (genAiryLogZeta n w)‖) (cexp w) (cexp (-(n / 4 * w))) (cexp (genAiryLogZeta n w))) :
    ∀ z : ℂ, |arg z| ≤ θ → Real.exp R ≤ ‖z‖ →
      P (C / ‖genAiryZeta n z‖) z (z ^ (-(n / 4) : ℂ)) (genAiryZeta n z) := fun z h1 h2 => by
  have hz : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h2)
  have h3 := h (log z) (by rwa [log_im]) (by rw [log_re, Real.le_log_iff_exp_le (norm_pos_iff.2 hz)]; exact h2)
  rwa [Complex.exp_log hz, ← genAiryZeta_eq_cexp n hz, show -((n : ℂ) / 4 * log z) = log z * (-(n / 4)) by ring,
    ← cpow_def_of_ne_zero hz] at h3

/-- **DLMF 9.13.9**: `A_n(z) = (p/π)^{1/2} sin(pπ)z^{−n/4}e^{−ζ}(1 + O(ζ⁻¹))`, `|ph z| ≤ 3pπ − δ`. -/
theorem dlmf_9_13_9 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ 3 * genAiryP n * π - δ → R ≤ ‖z‖ →
    ∃ E : ℂ, ‖E‖ ≤ C / ‖genAiryZeta n z‖ ∧ genAiryA n z = ((√(genAiryP n / π) : ℝ) : ℂ) * sin (genAiryP n * π) *
      z ^ (-(n / 4) : ℂ) * cexp (-genAiryZeta n z) * (1 + E) := by
  obtain ⟨C, R, h⟩ := dlmf_9_13_9_L n hδ
  exact ⟨C, _, genAiry_principal n (P := fun ε z q ζ => ∃ E : ℂ, ‖E‖ ≤ ε ∧ genAiryA n z =
    ((√(genAiryP n / π) : ℝ) : ℂ) * sin (genAiryP n * π) * q * cexp (-ζ) * (1 + E)) h⟩

/-- **DLMF 9.13.11**: `B_n(z) = π^{−1/2}z^{−n/4}e^ζ(1 + O(ζ⁻¹))`, `|ph z| ≤ pπ − δ`. -/
theorem dlmf_9_13_11 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ genAiryP n * π - δ → R ≤ ‖z‖ →
    ∃ E : ℂ, ‖E‖ ≤ C / ‖genAiryZeta n z‖ ∧ genAiryB n z = ((1 / √π : ℝ) : ℂ) * z ^ (-(n / 4) : ℂ) *
      cexp (genAiryZeta n z) * (1 + E) := by
  obtain ⟨C, R, h⟩ := dlmf_9_13_11_L n hδ
  exact ⟨C, _, genAiry_principal n (P := fun ε z q ζ => ∃ E : ℂ, ‖E‖ ≤ ε ∧ genAiryB n z =
    ((1 / √π : ℝ) : ℂ) * q * cexp ζ * (1 + E)) h⟩

/-- **DLMF 9.13.10**: `n` odd, `|ph z| ≤ 2pπ − δ`:
`A_n(−z) = 2(p/π)^{1/2} cos(½pπ)z^{−n/4}(cos(ζ − ¼π) + e^{|ℑζ|}O(ζ⁻¹))`; `n` even, `|ph z| ≤ pπ − δ`:
`A_n(−z) = (p/π)^{1/2}z^{−n/4}e^ζ(1 + O(ζ⁻¹))`. -/
theorem dlmf_9_13_10 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ,
    (Odd n → ∀ z : ℂ, |arg z| ≤ 2 * genAiryP n * π - δ → R ≤ ‖z‖ → ∃ E : ℂ, ‖E‖ ≤ C / ‖genAiryZeta n z‖ ∧
      genAiryA n (-z) = 2 * ((√(genAiryP n / π) : ℝ) : ℂ) * cos (genAiryP n * π / 2) * z ^ (-(n / 4) : ℂ) *
        (cos (genAiryZeta n z - π / 4) + Real.exp |(genAiryZeta n z).im| * E)) ∧
    (Even n → ∀ z : ℂ, |arg z| ≤ genAiryP n * π - δ → R ≤ ‖z‖ → ∃ E : ℂ, ‖E‖ ≤ C / ‖genAiryZeta n z‖ ∧
      genAiryA n (-z) = ((√(genAiryP n / π) : ℝ) : ℂ) * z ^ (-(n / 4) : ℂ) * cexp (genAiryZeta n z) * (1 + E)) := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨C, R, h⟩ := dlmf_9_13_11 n hδ
    refine ⟨C, R, fun ho => absurd hn (Nat.not_even_iff_odd.2 ho), fun _ z h1 h2 => ?_⟩
    obtain ⟨E, hE, hB⟩ := h z h1 h2
    refine ⟨E, hE, ?_⟩
    have hc : √(genAiryP n / π) = √(genAiryP n) * (1 / √π) := by
      rw [Real.sqrt_div (genAiryP_pos n).le]; ring
    rw [(dlmf_9_13_6_L n).2 hn z, hB, genAiryP_half_eq, hc]; push_cast; ring
  · obtain ⟨C, R, h⟩ := dlmf_9_13_10_12_odd_L hn hδ
    refine ⟨C, Real.exp R, fun _ => genAiry_principal n (P := fun ε z q ζ => ∃ E : ℂ, ‖E‖ ≤ ε ∧ genAiryA n (-z) =
      2 * ((√(genAiryP n / π) : ℝ) : ℂ) * cos (genAiryP n * π / 2) * q *
        (cos (ζ - π / 4) + Real.exp |ζ.im| * E)) fun w h1 h2 => ?_, fun he => absurd he (Nat.not_even_iff_odd.2 hn)⟩
    obtain ⟨E₁, E₂, b1, b2, a1, a2⟩ := h w h1 h2
    exact ⟨E₁, b1, a1⟩

/-- **DLMF 9.13.12**: `n` odd, `|ph z| ≤ 2pπ − δ`:
`B_n(−z) = −(2/π^{1/2}) sin(½pπ)z^{−n/4}(sin(ζ − ¼π) + e^{|ℑζ|}O(ζ⁻¹))`; `n` even, `|ph z| ≤ 3pπ − δ`:
`B_n(−z) = π^{−1/2} sin(pπ)z^{−n/4}e^{−ζ}(1 + O(ζ⁻¹))`. -/
theorem dlmf_9_13_12 (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C R : ℝ,
    (Odd n → ∀ z : ℂ, |arg z| ≤ 2 * genAiryP n * π - δ → R ≤ ‖z‖ → ∃ E : ℂ, ‖E‖ ≤ C / ‖genAiryZeta n z‖ ∧
      genAiryB n (-z) = -(((2 / √π : ℝ) : ℂ) * sin (genAiryP n * π / 2) * z ^ (-(n / 4) : ℂ) *
        (sin (genAiryZeta n z - π / 4) + Real.exp |(genAiryZeta n z).im| * E))) ∧
    (Even n → ∀ z : ℂ, |arg z| ≤ 3 * genAiryP n * π - δ → R ≤ ‖z‖ → ∃ E : ℂ, ‖E‖ ≤ C / ‖genAiryZeta n z‖ ∧
      genAiryB n (-z) = ((1 / √π : ℝ) : ℂ) * sin (genAiryP n * π) * z ^ (-(n / 4) : ℂ) *
        cexp (-genAiryZeta n z) * (1 + E)) := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨C, R, h⟩ := dlmf_9_13_9 n hδ
    refine ⟨C, R, fun ho => absurd hn (Nat.not_even_iff_odd.2 ho), fun _ z h1 h2 => ?_⟩
    obtain ⟨E, hE, hA⟩ := h z h1 h2
    refine ⟨E, hE, ?_⟩
    have hc : √(genAiryP n / π) = √(genAiryP n) * (1 / √π) := by
      rw [Real.sqrt_div (genAiryP_pos n).le]; ring
    have hq : (genAiryP n : ℂ) ^ (-(1 / 2) : ℂ) * ((√(genAiryP n) : ℝ) : ℂ) = 1 := by
      rw [← genAiryP_half_eq, ← cpow_add _ _ (genAiryP_ne n), neg_add_cancel, cpow_zero]
    rw [(dlmf_9_13_7_L n).2 hn z, hA, hc]; push_cast
    linear_combination (1 / ((√π : ℝ) : ℂ) * sin (genAiryP n * π) * z ^ (-(n / 4) : ℂ) *
      cexp (-genAiryZeta n z) * (1 + E)) * hq
  · obtain ⟨C, R, h⟩ := dlmf_9_13_10_12_odd_L hn hδ
    refine ⟨C, Real.exp R, fun _ => genAiry_principal n (P := fun ε z q ζ => ∃ E : ℂ, ‖E‖ ≤ ε ∧ genAiryB n (-z) =
      -(((2 / √π : ℝ) : ℂ) * sin (genAiryP n * π / 2) * q *
        (sin (ζ - π / 4) + Real.exp |ζ.im| * E))) fun w h1 h2 => ?_, fun he => absurd he (Nat.not_even_iff_odd.2 hn)⟩
    obtain ⟨E₁, E₂, b1, b2, a1, a2⟩ := h w h1 h2
    exact ⟨E₂, b2, a2⟩

end Azurite.DLMF
