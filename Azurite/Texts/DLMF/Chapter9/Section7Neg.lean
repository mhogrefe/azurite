/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Bi

@[expose] public section

/-!
# DLMF §9.7(ii): the expansions of `Ai(−z)`, `Ai′(−z)`, `Bi(−z)`, `Bi′(−z)`

From the connection formulas 9.2.14–9.2.15 and the expansions of `Ai`, `Ai′` at `z e^{±πi/3}`
(where `ζ ↦ ±iζ`), with the series split into even and odd parts (`sum_split`):
**9.7.9**–**9.7.12**, uniformly in `|ph z| ≤ 2π/3 − δ`. The remainder after `n` terms of each
series is bounded by `e^{|ℑζ|}` times the bound of (9.7.5) (resp. (9.7.6)) at `2n` terms.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- Splitting `∑_{k<2n} (−1)^k c_k/(ζw)^k` with `w² = −1` into even and odd parts. -/
theorem sum_split (c : ℕ → ℝ) {ζ w : ℂ} (_hζ : ζ ≠ 0) (hw : w ^ 2 = -1) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), (-1) ^ k * (c k : ℂ) / (ζ * w) ^ k =
      ∑ j ∈ Finset.range n, (-1) ^ j * (c (2 * j) : ℂ) / ζ ^ (2 * j) +
        w * ∑ j ∈ Finset.range n, (-1) ^ j * (c (2 * j + 1) : ℂ) / ζ ^ (2 * j + 1) := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; norm_num at hw
  have hwinv : w⁻¹ = -w := inv_eq_of_mul_eq_one_right (by linear_combination -hw)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => (-1) ^ j * (c (2 * j) : ℂ) / ζ ^ (2 * j)),
      Finset.sum_range_succ (fun j => (-1) ^ j * (c (2 * j + 1) : ℂ) / ζ ^ (2 * j + 1))]
    set s : ℂ := (-1) ^ n with hs
    have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [hs, ← pow_add, ← two_mul, pow_mul]; norm_num)
    have e1 : (ζ * w) ^ (2 * n) = ζ ^ (2 * n) * s := by rw [mul_pow, pow_mul w, hw]
    have e2 : (ζ * w) ^ (2 * n + 1) = ζ ^ (2 * n + 1) * s * w := by
      rw [pow_succ, e1, pow_succ]; ring
    have e3 : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    have e4 : (-1 : ℂ) ^ (2 * n + 1) = -1 := by rw [pow_succ, e3]; ring
    rw [e1, e2, e3, e4]
    simp only [div_eq_mul_inv, mul_inv, hsinv, hwinv]
    ring

theorem cos_sub_quarter (ζ : ℂ) :
    Complex.cos (ζ - π / 4) = (cexp (ζ * I) * (cexp (π * I / 4))⁻¹ +
      (cexp (ζ * I))⁻¹ * cexp (π * I / 4)) / 2 := by
  have h1 := exp_mul_I (ζ - π / 4)
  have h2 := exp_mul_I (-(ζ - π / 4))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  rw [show ζ * I + -(π * I / 4) = (ζ - π / 4) * I by ring,
    show -(ζ * I) + π * I / 4 = -(ζ - π / 4) * I by ring, h1, h2]
  ring

theorem sin_sub_quarter (ζ : ℂ) :
    Complex.sin (ζ - π / 4) = ((cexp (ζ * I))⁻¹ * cexp (π * I / 4) -
      cexp (ζ * I) * (cexp (π * I / 4))⁻¹) * I / 2 := by
  have h1 := exp_mul_I (ζ - π / 4)
  have h2 := exp_mul_I (-(ζ - π / 4))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  rw [show ζ * I + -(π * I / 4) = (ζ - π / 4) * I by ring,
    show -(ζ * I) + π * I / 4 = -(ζ - π / 4) * I by ring, h1, h2]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_cexp_mul_I_le (ζ : ℂ) : ‖cexp (ζ * I)‖ ≤ Real.exp |ζ.im| := by
  rw [Complex.norm_exp]; simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
  exact Real.exp_le_exp.2 (neg_le_abs _)

theorem norm_cexp_mul_I_inv_le (ζ : ℂ) : ‖(cexp (ζ * I))⁻¹‖ ≤ Real.exp |ζ.im| := by
  rw [← Complex.exp_neg, Complex.norm_exp]; simp only [neg_re, mul_re, I_re, mul_zero, I_im,
    mul_one, zero_sub, neg_neg]
  exact Real.exp_le_exp.2 (le_abs_self _)

theorem airyZeta_ne_zero {z : ℂ} (hz : z ≠ 0) : airyZeta z ≠ 0 := by
  rw [airyZeta_eq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (airy_cpow_half_ne_zero hz))

theorem cexp_three_halves_pi_thirds : cexp (3 / 2 * ((π / 3 : ℝ) : ℂ) * I) = I := by
  rw [show 3 / 2 * ((π / 3 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

theorem cexp_three_halves_neg_pi_thirds : cexp (3 / 2 * ((-(π / 3) : ℝ) : ℂ) * I) = -I := by
  rw [show 3 / 2 * ((-(π / 3) : ℝ) : ℂ) * I = -(π / 2 * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- **DLMF 9.7.9**: `Ai(−z) ∼ (cos(ζ − π/4) ∑ (−1)^k u_{2k}/ζ^{2k} + sin(ζ − π/4) ∑ (−1)^k
u_{2k+1}/ζ^{2k+1})/(√π z^{1/4})`, uniformly in `|ph z| ≤ 2π/3 − δ`; the remainder after `n` terms of
each series is bounded by `e^{|ℑζ|} u_{2n}/(|ζ|^{2n} sin(δ/2)^{6n + 1/2})`. -/
theorem dlmf_9_7_9 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π * z ^ (1 / 4 : ℂ) * airyAi (-z) -
        (Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      Real.exp |(airyZeta z).im| * (airyU (2 * n) / (‖airyZeta z‖ ^ (2 * n) *
        Real.sin (δ / 2) ^ (3 * (2 * n)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, ha1, ha2⟩ := arg_bounds_of_sector hz
  have hζ0 := airyZeta_ne_zero hz0
  obtain ⟨rp, hrp, hp⟩ := airyAi_rot_eq hz0 (θ := π / 3) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) (2 * n)
  obtain ⟨rm, hrm, hm⟩ := airyAi_rot_eq hz0 (θ := -(π / 3)) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) (2 * n)
  rw [cexp_three_halves_pi_thirds, sum_split _ hζ0 I_sq] at hp
  rw [cexp_three_halves_neg_pi_thirds, sum_split _ hζ0 (by rw [neg_sq, I_sq])] at hm
  set E := ∑ j ∈ Finset.range n, (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j)
  set O := ∑ j ∈ Finset.range n, (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)
  set X := cexp (airyZeta z * I) with hX
  set P := cexp (π * I / 4) with hP
  set c := cexp (π * I / 12) with hc
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) = c := by rw [hc]; congr 1; push_cast; ring
  have e2 : cexp (1 / 4 * ((-(π / 3)) : ℝ) * I) = c⁻¹ := by
    rw [hc, ← Complex.exp_neg]; congr 1; push_cast; ring
  have e3 : cexp (((π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 3) := by congr 1; push_cast; ring
  have e4 : cexp (((-(π / 3)) : ℝ) * I) = cexp (-(π * I / 3)) := by congr 1; push_cast; ring
  have e5 : cexp (airyZeta z * -I) = X⁻¹ := by rw [hX, ← Complex.exp_neg]; ring_nf
  have w1 : cexp (π * I / 3) = P * c := by rw [hP, hc, ← Complex.exp_add]; ring_nf
  have w2 : cexp (-(π * I / 3)) = P⁻¹ * c⁻¹ := by
    rw [hP, hc, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]; ring_nf
  rw [e1, e3] at hp
  rw [e2, e4, e5] at hm
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have Ap : airyAi (z * cexp (π * I / 3)) = (E + I * O + rp) /
      (2 * Real.sqrt π * (z ^ (1 / 4 : ℂ) * c) * X) := by
    rw [eq_div_iff (by simp [hsp, hc0, hX0, hz0])]; linear_combination hp
  have Am : airyAi (z * cexp (-(π * I / 3))) = (E + -I * O + rm) /
      (2 * Real.sqrt π * (z ^ (1 / 4 : ℂ) * c⁻¹) * X⁻¹) := by
    rw [eq_div_iff (by simp [hsp, hc0, hX0, hz0])]; linear_combination hm
  have key : Real.sqrt π * z ^ (1 / 4 : ℂ) * airyAi (-z) -
      (Complex.cos (airyZeta z - π / 4) * E + Complex.sin (airyZeta z - π / 4) * O) =
        (P * X⁻¹ * rp + P⁻¹ * X * rm) / 2 := by
    rw [dlmf_9_2_14, Ap, Am, w1, w2, cos_sub_quarter, sin_sub_quarter, ← hX, ← hP]
    field_simp
    ring
  rw [key]
  have hPn : ‖P‖ = 1 := by
    rw [hP, show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have hb1 := norm_cexp_mul_I_le (airyZeta z)
  have hb2 := norm_cexp_mul_I_inv_le (airyZeta z)
  rw [← hX] at hb1 hb2
  set B := airyU (2 * n) / (‖airyZeta z‖ ^ (2 * n) * Real.sin (δ / 2) ^ (3 * (2 * n)) *
    Real.sqrt (Real.sin (δ / 2)))
  calc ‖(P * X⁻¹ * rp + P⁻¹ * X * rm) / 2‖
      ≤ (‖X⁻¹‖ * ‖rp‖ + ‖X‖ * ‖rm‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
        simp only [norm_mul, norm_inv, hPn, inv_one]; ring
    _ ≤ (Real.exp |(airyZeta z).im| * B + Real.exp |(airyZeta z).im| * B) / 2 := by
        gcongr
    _ = _ := by ring

theorem cos_sub_shift (ζ a : ℂ) :
    Complex.cos (ζ - a) = (cexp (ζ * I) * (cexp (a * I))⁻¹ + (cexp (ζ * I))⁻¹ * cexp (a * I)) / 2 := by
  have h1 := exp_mul_I (ζ - a)
  have h2 := exp_mul_I (-(ζ - a))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  rw [show ζ * I + -(a * I) = (ζ - a) * I by ring, show -(ζ * I) + a * I = -(ζ - a) * I by ring,
    h1, h2]
  ring

theorem sin_sub_shift (ζ a : ℂ) :
    Complex.sin (ζ - a) = ((cexp (ζ * I))⁻¹ * cexp (a * I) - cexp (ζ * I) * (cexp (a * I))⁻¹) *
      I / 2 := by
  have h1 := exp_mul_I (ζ - a)
  have h2 := exp_mul_I (-(ζ - a))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  rw [show ζ * I + -(a * I) = (ζ - a) * I by ring, show -(ζ * I) + a * I = -(ζ - a) * I by ring,
    h1, h2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The common setting of (9.7.9)–(9.7.12): the expansions of `Ai(z e^{±πi/3})` (`n` even + odd
terms), solved for `Ai`. -/
theorem airyAi_pm_pi_thirds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (N : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ∃ rp rm : ℂ, ‖rp‖ ≤ airyU (2 * N) / (‖airyZeta z‖ ^ (2 * N) *
        Real.sin (δ / 2) ^ (3 * (2 * N)) * Real.sqrt (Real.sin (δ / 2))) ∧
      ‖rm‖ ≤ airyU (2 * N) / (‖airyZeta z‖ ^ (2 * N) *
        Real.sin (δ / 2) ^ (3 * (2 * N)) * Real.sqrt (Real.sin (δ / 2))) ∧
      airyAi (z * cexp (π * I / 3)) =
        (∑ j ∈ Finset.range N, (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          I * ∑ j ∈ Finset.range N, (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1) +
          rp) / (2 * Real.sqrt π * (z ^ (1 / 4 : ℂ) * cexp (π * I / 12)) * cexp (airyZeta z * I)) ∧
      airyAi (z * cexp (-(π * I / 3))) =
        (∑ j ∈ Finset.range N, (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          -I * ∑ j ∈ Finset.range N, (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1) +
          rm) / (2 * Real.sqrt π * (z ^ (1 / 4 : ℂ) * (cexp (π * I / 12))⁻¹) *
            (cexp (airyZeta z * I))⁻¹) := by
  obtain ⟨hz0, ha1, ha2⟩ := arg_bounds_of_sector hz
  have hζ0 := airyZeta_ne_zero hz0
  obtain ⟨rp, hrp, hp⟩ := airyAi_rot_eq hz0 (θ := π / 3) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) (2 * N)
  obtain ⟨rm, hrm, hm⟩ := airyAi_rot_eq hz0 (θ := -(π / 3)) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) (2 * N)
  rw [cexp_three_halves_pi_thirds, sum_split _ hζ0 I_sq] at hp
  rw [cexp_three_halves_neg_pi_thirds, sum_split _ hζ0 (by rw [neg_sq, I_sq])] at hm
  have e1 : cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 12) := by congr 1; push_cast; ring
  have e2 : cexp (1 / 4 * ((-(π / 3)) : ℝ) * I) = (cexp (π * I / 12))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have e3 : cexp (((π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 3) := by congr 1; push_cast; ring
  have e4 : cexp (((-(π / 3)) : ℝ) * I) = cexp (-(π * I / 3)) := by congr 1; push_cast; ring
  have e5 : cexp (airyZeta z * -I) = (cexp (airyZeta z * I))⁻¹ := by
    rw [← Complex.exp_neg]; ring_nf
  rw [e1, e3] at hp
  rw [e2, e4, e5] at hm
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine ⟨rp, rm, hrp, hrm, ?_, ?_⟩
  · rw [eq_div_iff (by simp [hsp, hz0, Complex.exp_ne_zero])]; linear_combination hp
  · rw [eq_div_iff (by simp [hsp, hz0, Complex.exp_ne_zero])]; linear_combination hm

/-- The same for `Ai′(z e^{±πi/3})` (`N + 1` even and odd terms). -/
theorem airyAiD_pm_pi_thirds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (N : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ∃ rp rm : ℂ, ‖rp‖ ≤ (airyU (2 * N + 1 + 1) + (6 * ((2 * N + 1 : ℕ) : ℝ) + 1) / 6 *
          airyU (2 * N + 1)) / (‖airyZeta z‖ ^ (2 * N + 1 + 1) *
          Real.sin (δ / 2) ^ (3 * (2 * N + 1 + 1)) * Real.sqrt (Real.sin (δ / 2))) ∧
      ‖rm‖ ≤ (airyU (2 * N + 1 + 1) + (6 * ((2 * N + 1 : ℕ) : ℝ) + 1) / 6 *
          airyU (2 * N + 1)) / (‖airyZeta z‖ ^ (2 * N + 1 + 1) *
          Real.sin (δ / 2) ^ (3 * (2 * N + 1 + 1)) * Real.sqrt (Real.sin (δ / 2))) ∧
      airyAiD (z * cexp (π * I / 3)) =
        -(z ^ (1 / 4 : ℂ) * cexp (π * I / 12)) * (cexp (airyZeta z * I))⁻¹ / (2 * Real.sqrt π) *
          (∑ j ∈ Finset.range (N + 1), (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
            I * ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (airyV (2 * j + 1) : ℂ) /
              airyZeta z ^ (2 * j + 1) + rp) ∧
      airyAiD (z * cexp (-(π * I / 3))) =
        -(z ^ (1 / 4 : ℂ) * (cexp (π * I / 12))⁻¹) * cexp (airyZeta z * I) / (2 * Real.sqrt π) *
          (∑ j ∈ Finset.range (N + 1), (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
            -I * ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (airyV (2 * j + 1) : ℂ) /
              airyZeta z ^ (2 * j + 1) + rm) := by
  obtain ⟨hz0, ha1, ha2⟩ := arg_bounds_of_sector hz
  have hζ0 := airyZeta_ne_zero hz0
  obtain ⟨rp, hrp, hp⟩ := airyAiD_rot_eq hz0 (θ := π / 3) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) (2 * N + 1)
  obtain ⟨rm, hrm, hm⟩ := airyAiD_rot_eq hz0 (θ := -(π / 3)) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) (2 * N + 1)
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring] at hp hm
  rw [cexp_three_halves_pi_thirds, sum_split _ hζ0 I_sq] at hp
  rw [cexp_three_halves_neg_pi_thirds, sum_split _ hζ0 (by rw [neg_sq, I_sq])] at hm
  have e1 : cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 12) := by congr 1; push_cast; ring
  have e2 : cexp (1 / 4 * ((-(π / 3)) : ℝ) * I) = (cexp (π * I / 12))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have e3 : cexp (((π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 3) := by congr 1; push_cast; ring
  have e4 : cexp (((-(π / 3)) : ℝ) * I) = cexp (-(π * I / 3)) := by congr 1; push_cast; ring
  have e5 : cexp (airyZeta z * -I) = (cexp (airyZeta z * I))⁻¹ := by
    rw [← Complex.exp_neg]; ring_nf
  rw [e1, e3] at hp
  rw [e2, e4, e5] at hm
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX := Complex.exp_ne_zero (airyZeta z * I)
  have hc := Complex.exp_ne_zero (π * I / 12)
  refine ⟨rp, rm, hrp, hrm, ?_, ?_⟩
  · rw [← hp]; field_simp
  · rw [← hm]; field_simp

theorem hasDerivAt_airyAi_neg (z : ℂ) :
    HasDerivAt (fun z => airyAi (-z)) (-airyAiD (-z)) z := by
  have h := (hasDerivAt_airyAi (-z)).comp z (hasDerivAt_neg z)
  rw [mul_neg_one] at h
  exact h

theorem hasDerivAt_airyBi_neg (z : ℂ) :
    HasDerivAt (fun z => airyBi (-z)) (-airyBiD (-z)) z := by
  have h := (hasDerivAt_airyBi (-z)).comp z (hasDerivAt_neg z)
  rw [mul_neg_one] at h
  exact h

/-- Bounds for `(A X⁻¹ r₁ + A⁻¹ X r₂)/2` with `|A| = 1`, `X = e^{iζ}`. -/
theorem norm_pair_le {A X r₁ r₂ : ℂ} {ζ : ℂ} (hA : ‖A‖ = 1) (hX : X = cexp (ζ * I)) {B : ℝ}
    (h1 : ‖r₁‖ ≤ B) (h2 : ‖r₂‖ ≤ B) :
    ‖(A * X⁻¹ * r₁ + A⁻¹ * X * r₂) / 2‖ ≤ Real.exp |ζ.im| * B := by
  have hb1 := norm_cexp_mul_I_le ζ
  have hb2 := norm_cexp_mul_I_inv_le ζ
  rw [← hX] at hb1 hb2
  calc ‖(A * X⁻¹ * r₁ + A⁻¹ * X * r₂) / 2‖
      ≤ (‖X⁻¹‖ * ‖r₁‖ + ‖X‖ * ‖r₂‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
        simp only [norm_mul, norm_inv, hA, inv_one]; ring
    _ ≤ (Real.exp |ζ.im| * B + Real.exp |ζ.im| * B) / 2 := by gcongr
    _ = _ := by ring

theorem norm_cexp_pi_mul_I_div (k : ℝ) : ‖cexp (π * I / k)‖ = 1 := by
  rw [show (π : ℂ) * I / k = ((π / k : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_cexp_real_mul_I _

/-- **DLMF 9.7.10**: `Ai′(−z) ∼ z^{1/4}/√π (sin(ζ − π/4) ∑ (−1)^k v_{2k}/ζ^{2k} −
cos(ζ − π/4) ∑ (−1)^k v_{2k+1}/ζ^{2k+1})`, uniformly in `|ph z| ≤ 2π/3 − δ`, with remainder after
`n + 1` terms of each series bounded by `e^{|ℑζ|}` times the bound of (9.7.6) at `2n + 2` terms. -/
theorem dlmf_9_7_10 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π / z ^ (1 / 4 : ℂ) * airyAiD (-z) -
        (Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) -
          Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      Real.exp |(airyZeta z).im| * ((airyU (2 * n + 1 + 1) + (6 * ((2 * n + 1 : ℕ) : ℝ) + 1) / 6 *
        airyU (2 * n + 1)) / (‖airyZeta z‖ ^ (2 * n + 1 + 1) *
          Real.sin (δ / 2) ^ (3 * (2 * n + 1 + 1)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAiD_pm_pi_thirds hδ hδπ n hz
  have hD := deriv_airy_comb hasDerivAt_airyAi_neg _ _ _ _ dlmf_9_2_14 z
  set X := cexp (airyZeta z * I) with hX
  set T := cexp (3 * π / 4 * I) with hT
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hT0 : T ≠ 0 := Complex.exp_ne_zero _
  have hc0 := Complex.exp_ne_zero (π * I / 12)
  have w1 : cexp (π * I / 3) * cexp (π * I / 3) * cexp (π * I / 12) = T := by
    rw [hT, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have w2 : cexp (-(π * I / 3)) * cexp (-(π * I / 3)) * (cexp (π * I / 12))⁻¹ = T⁻¹ := by
    rw [hT, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have hs : Complex.sin (airyZeta z - π / 4) = Complex.cos (airyZeta z - 3 * π / 4) := by
    rw [show airyZeta z - 3 * π / 4 = (airyZeta z - π / 4) - π / 2 by ring,
      Complex.cos_sub_pi_div_two]
  have hc : Complex.cos (airyZeta z - π / 4) = -Complex.sin (airyZeta z - 3 * π / 4) := by
    rw [show airyZeta z - 3 * π / 4 = (airyZeta z - π / 4) - π / 2 by ring,
      Complex.sin_sub_pi_div_two, neg_neg]
  have hTn : ‖T‖ = 1 := by
    rw [hT, show 3 * (π : ℂ) / 4 * I = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have key : Real.sqrt π / z ^ (1 / 4 : ℂ) * airyAiD (-z) -
      (Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
          (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) -
        Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
          (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      (T * X⁻¹ * rp + T⁻¹ * X * rm) / 2 := by
    have hD' : airyAiD (-z) = -(cexp (π * I / 3) * cexp (π * I / 3) *
        airyAiD (z * cexp (π * I / 3)) + cexp (-(π * I / 3)) * cexp (-(π * I / 3)) *
          airyAiD (z * cexp (-(π * I / 3)))) := by linear_combination -hD
    rw [hD', Ap, Am, hc, hs, cos_sub_shift, sin_sub_shift, ← hX, ← hT, ← w2, ← w1]
    field_simp
    ring
  rw [key]
  exact norm_pair_le hTn hX hrp hrm

/-- **DLMF 9.7.11**: `Bi(−z) ∼ (−sin(ζ − π/4) ∑ (−1)^k u_{2k}/ζ^{2k} + cos(ζ − π/4) ∑ (−1)^k
u_{2k+1}/ζ^{2k+1})/(√π z^{1/4})`, uniformly in `|ph z| ≤ 2π/3 − δ`. -/
theorem dlmf_9_7_11 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π * z ^ (1 / 4 : ℂ) * airyBi (-z) -
        (-Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      Real.exp |(airyZeta z).im| * (airyU (2 * n) / (‖airyZeta z‖ ^ (2 * n) *
        Real.sin (δ / 2) ^ (3 * (2 * n)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAi_pm_pi_thirds hδ hδπ n hz
  set X := cexp (airyZeta z * I) with hX
  set Q := cexp (-(π / 4) * I) with hQ
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hc0 := Complex.exp_ne_zero (π * I / 12)
  have w1 : cexp (-(π * I / 6)) = Q * cexp (π * I / 12) := by
    rw [hQ, ← Complex.exp_add]; ring_nf
  have w2 : cexp (π * I / 6) = Q⁻¹ * (cexp (π * I / 12))⁻¹ := by
    rw [hQ, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]; ring_nf
  have hs : -Complex.sin (airyZeta z - π / 4) = Complex.cos (airyZeta z - -(π / 4)) := by
    rw [show airyZeta z - -(π / 4) = (airyZeta z - π / 4) + π / 2 by ring,
      Complex.cos_add_pi_div_two]
  have hc : Complex.cos (airyZeta z - π / 4) = Complex.sin (airyZeta z - -(π / 4)) := by
    rw [show airyZeta z - -(π / 4) = (airyZeta z - π / 4) + π / 2 by ring,
      Complex.sin_add_pi_div_two]
  have hQn : ‖Q‖ = 1 := by
    rw [hQ, show -((π : ℂ) / 4) * I = ((-(π / 4)) : ℝ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have key : Real.sqrt π * z ^ (1 / 4 : ℂ) * airyBi (-z) -
      (-Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range n,
          (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
        Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range n,
          (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      (Q * X⁻¹ * rp + Q⁻¹ * X * rm) / 2 := by
    rw [dlmf_9_2_15, Ap, Am, hs, hc, cos_sub_shift, sin_sub_shift, ← hX, ← hQ, w1, w2]
    field_simp
    ring
  rw [key]
  exact norm_pair_le hQn hX hrp hrm

/-- **DLMF 9.7.12**: `Bi′(−z) ∼ z^{1/4}/√π (cos(ζ − π/4) ∑ (−1)^k v_{2k}/ζ^{2k} +
sin(ζ − π/4) ∑ (−1)^k v_{2k+1}/ζ^{2k+1})`, uniformly in `|ph z| ≤ 2π/3 − δ`. -/
theorem dlmf_9_7_12 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π / z ^ (1 / 4 : ℂ) * airyBiD (-z) -
        (Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      Real.exp |(airyZeta z).im| * ((airyU (2 * n + 1 + 1) + (6 * ((2 * n + 1 : ℕ) : ℝ) + 1) / 6 *
        airyU (2 * n + 1)) / (‖airyZeta z‖ ^ (2 * n + 1 + 1) *
          Real.sin (δ / 2) ^ (3 * (2 * n + 1 + 1)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAiD_pm_pi_thirds hδ hδπ n hz
  have hD := deriv_airy_comb hasDerivAt_airyBi_neg _ _ _ _ dlmf_9_2_15 z
  set X := cexp (airyZeta z * I) with hX
  set P := cexp (π / 4 * I) with hP
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hc0 := Complex.exp_ne_zero (π * I / 12)
  have w1 : cexp (-(π * I / 6)) * cexp (π * I / 3) * cexp (π * I / 12) = P := by
    rw [hP, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have w2 : cexp (π * I / 6) * cexp (-(π * I / 3)) * (cexp (π * I / 12))⁻¹ = P⁻¹ := by
    rw [hP, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have key : Real.sqrt π / z ^ (1 / 4 : ℂ) * airyBiD (-z) -
      (Complex.cos (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
          (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
        Complex.sin (airyZeta z - π / 4) * ∑ j ∈ Finset.range (n + 1),
          (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      (P * X⁻¹ * rp + P⁻¹ * X * rm) / 2 := by
    have hD' : airyBiD (-z) = -(cexp (-(π * I / 6)) * cexp (π * I / 3) *
        airyAiD (z * cexp (π * I / 3)) + cexp (π * I / 6) * cexp (-(π * I / 3)) *
          airyAiD (z * cexp (-(π * I / 3)))) := by linear_combination -hD
    rw [hD', Ap, Am, cos_sub_shift, sin_sub_shift, ← hX, ← hP, ← w2, ← w1]
    field_simp
    ring
  rw [key]
  have hPn : ‖P‖ = 1 := by
    rw [hP, show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  exact norm_pair_le hPn hX hrp hrm

end Azurite.DLMF
