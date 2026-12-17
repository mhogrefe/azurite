/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Neg

@[expose] public section

/-!
# DLMF §9.7(ii): the expansions of `Bi(z e^{±πi/3})` and `Bi′(z e^{±πi/3})`

From 9.2.10 and 9.2.14, `Bi(z e^{±πi/3}) = ±i Ai(z e^{±πi/3}) + 2 e^{∓πi/6} Ai(z e^{∓πi/3})`
(`airyBi_rot_pi_thirds_upper`/`_lower`); with the expansions of `Ai`, `Ai′` at `z e^{±πi/3}` this
gives **9.7.13**–**9.7.14** (`dlmf_9_7_13_upper` etc.), uniformly in `|ph z| ≤ 2π/3 − δ`. The
remainder is bounded by `(3/2) e^{|ℑζ|}` times the bound of (9.7.5) (resp. (9.7.6)).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem airyBi_rot_pi_thirds_upper (z : ℂ) :
    airyBi (z * cexp (π * I / 3)) = I * airyAi (z * cexp (π * I / 3)) +
      2 * cexp (-(π * I / 6)) * airyAi (z * cexp (-(π * I / 3))) := by
  have a1 : z * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) = z * cexp (-(π * I / 3)) := by
    rw [mul_assoc, ← Complex.exp_add]; ring_nf
  have a2 : z * cexp (π * I / 3) * cexp (2 * π * I / 3) = -z := by
    rw [mul_assoc, ← Complex.exp_add, show π * I / 3 + 2 * π * I / 3 = π * I by ring,
      Complex.exp_pi_mul_I]; ring
  rw [dlmf_9_2_10, a1, a2, dlmf_9_2_14]
  have h1 : cexp (π * I / 6) * cexp (π * I / 3) = I := by
    rw [← Complex.exp_add, show π * I / 6 + π * I / 3 = π / 2 * I by ring,
      Complex.exp_pi_div_two_mul_I]
  have h2 : cexp (π * I / 6) * cexp (-(π * I / 3)) = cexp (-(π * I / 6)) := by
    rw [← Complex.exp_add]; ring_nf
  linear_combination airyAi (z * cexp (π * I / 3)) * h1 +
    airyAi (z * cexp (-(π * I / 3))) * h2

theorem airyBi_rot_pi_thirds_lower (z : ℂ) :
    airyBi (z * cexp (-(π * I / 3))) = -I * airyAi (z * cexp (-(π * I / 3))) +
      2 * cexp (π * I / 6) * airyAi (z * cexp (π * I / 3)) := by
  have a1 : z * cexp (-(π * I / 3)) * cexp (-(2 * π * I / 3)) = -z := by
    rw [mul_assoc, ← Complex.exp_add, show -(π * I / 3) + -(2 * π * I / 3) = -(π * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have a2 : z * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) = z * cexp (π * I / 3) := by
    rw [mul_assoc, ← Complex.exp_add]; ring_nf
  rw [dlmf_9_2_10, a1, a2, dlmf_9_2_14]
  have h1 : cexp (-(π * I / 6)) * cexp (-(π * I / 3)) = -I := by
    rw [← Complex.exp_add, show -(π * I / 6) + -(π * I / 3) = -(π / 2 * I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h2 : cexp (-(π * I / 6)) * cexp (π * I / 3) = cexp (π * I / 6) := by
    rw [← Complex.exp_add]; ring_nf
  linear_combination airyAi (z * cexp (-(π * I / 3))) * h1 +
    airyAi (z * cexp (π * I / 3)) * h2

theorem cexp_half_log_two : cexp ((Real.log 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
  rw [show (Real.log 2 : ℂ) / 2 = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
  congr 2; ring

theorem airy_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem norm_pair_le' {A₁ A₂ X r₁ r₂ : ℂ} {ζ : ℂ} (hX : X = cexp (ζ * I)) {B : ℝ}
    (h1 : ‖r₁‖ ≤ B) (h2 : ‖r₂‖ ≤ B) :
    ‖(A₁ * X⁻¹ * r₁ + A₂ * X * r₂) / 2‖ ≤ (‖A₁‖ + ‖A₂‖) / 2 * Real.exp |ζ.im| * B := by
  have hb1 := norm_cexp_mul_I_le ζ
  have hb2 := norm_cexp_mul_I_inv_le ζ
  rw [← hX] at hb1 hb2
  have hB : 0 ≤ B := (norm_nonneg _).trans h1
  calc ‖(A₁ * X⁻¹ * r₁ + A₂ * X * r₂) / 2‖
      ≤ (‖A₁‖ * (‖X⁻¹‖ * ‖r₁‖) + ‖A₂‖ * (‖X‖ * ‖r₂‖)) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
        simp only [norm_mul]; ring
    _ ≤ (‖A₁‖ * (Real.exp |ζ.im| * B) + ‖A₂‖ * (Real.exp |ζ.im| * B)) / 2 := by gcongr
    _ = _ := by ring

/-- **DLMF 9.7.13** (upper signs): `Bi(z e^{πi/3}) ∼ √(2/π) e^{πi/6} z^{−1/4}
(cos(ζ − π/4 − (i/2) ln 2) ∑ (−1)^k u_{2k}/ζ^{2k} + sin(ζ − π/4 − (i/2) ln 2) ∑ (−1)^k
u_{2k+1}/ζ^{2k+1})`, uniformly in `|ph z| ≤ 2π/3 − δ`. -/
theorem dlmf_9_7_13_upper {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π * z ^ (1 / 4 : ℂ) * airyBi (z * cexp (π * I / 3)) -
        Real.sqrt 2 * cexp (π * I / 6) *
          (Complex.cos (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
              (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
            Complex.sin (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
              (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      3 / 2 * Real.exp |(airyZeta z).im| * (airyU (2 * n) / (‖airyZeta z‖ ^ (2 * n) *
        Real.sin (δ / 2) ^ (3 * (2 * n)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAi_pm_pi_thirds hδ hδπ n hz
  set X := cexp (airyZeta z * I) with hX
  set c := cexp (π * I / 12) with hc
  set P := cexp (π / 4 * I) with hP
  set R : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hR
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hR2 : R ^ 2 = 2 := airy_sqrt_two_sq
  have hR0 : R ≠ 0 := fun h => by rw [h] at hR2; norm_num at hR2
  have hA : cexp ((π / 4 + I / 2 * Real.log 2) * I) = P * R⁻¹ := by
    rw [show ((π : ℂ) / 4 + I / 2 * Real.log 2) * I = π / 4 * I + -((Real.log 2 : ℂ) / 2) by
      linear_combination ((Real.log 2 : ℂ) / 2) * I_sq, Complex.exp_add, Complex.exp_neg,
      cexp_half_log_two]
  have hI := Complex.exp_pi_div_two_mul_I
  have k1 : cexp (π * I / 6) = I * c⁻¹ * P⁻¹ := by
    calc cexp (π * I / 6) = cexp (π / 2 * I + -(π * I / 12) + -(π / 4 * I)) := by congr 1; ring
      _ = I * c⁻¹ * P⁻¹ := by rw [Complex.exp_add, Complex.exp_add, hI, Complex.exp_neg,
            Complex.exp_neg]
  have k2 : cexp (-(π * I / 6)) = I * c⁻¹ * P⁻¹ * P⁻¹ * c⁻¹ := by
    calc cexp (-(π * I / 6)) = cexp (π / 2 * I + -(π * I / 12) + -(π / 4 * I) + -(π / 4 * I) +
          -(π * I / 12)) := by congr 1; ring
      _ = I * c⁻¹ * P⁻¹ * P⁻¹ * c⁻¹ := by
          rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, hI,
            Complex.exp_neg, Complex.exp_neg]
  have key : Real.sqrt π * z ^ (1 / 4 : ℂ) * airyBi (z * cexp (π * I / 3)) -
      R * cexp (π * I / 6) *
        (Complex.cos (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.sin (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      ((I * c⁻¹) * X⁻¹ * rp + (2 * cexp (-(π * I / 6)) * c) * X * rm) / 2 := by
    rw [airyBi_rot_pi_thirds_upper, Ap, Am, sub_sub, cos_sub_shift, sin_sub_shift, ← hX,
      hA, k2, k1]
    field_simp
    ring_nf
    rw [hR2]
    ring
  rw [key]
  refine (norm_pair_le' hX hrp hrm).trans (le_of_eq ?_)
  have nc : ‖c‖ = 1 := by
    rw [hc, show (π : ℂ) * I / 12 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have nm : ‖cexp (-(π * I / 6))‖ = 1 := by
    rw [show -((π : ℂ) * I / 6) = ((-(π / 6)) : ℝ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have n1 : ‖I * c⁻¹‖ = 1 := by rw [norm_mul, norm_I, norm_inv, nc]; norm_num
  have n2 : ‖2 * cexp (-(π * I / 6)) * c‖ = 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, nm, nc]; norm_num
  rw [n1, n2]; norm_num

theorem norm_cexp_pi_I_const (k : ℝ) : ‖cexp (π * I / k)‖ = 1 := norm_cexp_pi_mul_I_div k

/-- **DLMF 9.7.13** (lower signs): `Bi(z e^{−πi/3}) ∼ √(2/π) e^{−πi/6} z^{−1/4}
(cos(ζ − π/4 + (i/2) ln 2) ∑ (−1)^k u_{2k}/ζ^{2k} + sin(ζ − π/4 + (i/2) ln 2) ∑ (−1)^k
u_{2k+1}/ζ^{2k+1})`, uniformly in `|ph z| ≤ 2π/3 − δ`. -/
theorem dlmf_9_7_13_lower {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π * z ^ (1 / 4 : ℂ) * airyBi (z * cexp (-(π * I / 3))) -
        Real.sqrt 2 * cexp (-(π * I / 6)) *
          (Complex.cos (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
              (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
            Complex.sin (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
              (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      3 / 2 * Real.exp |(airyZeta z).im| * (airyU (2 * n) / (‖airyZeta z‖ ^ (2 * n) *
        Real.sin (δ / 2) ^ (3 * (2 * n)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAi_pm_pi_thirds hδ hδπ n hz
  set X := cexp (airyZeta z * I) with hX
  set c := cexp (π * I / 12) with hc
  set P := cexp (π / 4 * I) with hP
  set R : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hR
  set em := cexp (-(π * I / 6)) with hem
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hem0 : em ≠ 0 := Complex.exp_ne_zero _
  have hR2 : R ^ 2 = 2 := airy_sqrt_two_sq
  have hR0 : R ≠ 0 := fun h => by rw [h] at hR2; norm_num at hR2
  have hA : cexp ((π / 4 - I / 2 * Real.log 2) * I) = P * R := by
    rw [show ((π : ℂ) / 4 - I / 2 * Real.log 2) * I = π / 4 * I + (Real.log 2 : ℂ) / 2 by
      linear_combination (-(Real.log 2 : ℂ) / 2) * I_sq, Complex.exp_add, cexp_half_log_two]
  have hI := Complex.exp_pi_div_two_mul_I
  have k1 : cexp (π * I / 6) = em * P * c := by
    rw [hem, hP, hc, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have k2 : I = -(em * P⁻¹ * c⁻¹) := by
    have : em * P⁻¹ * c⁻¹ = cexp (-(π / 2 * I)) := by
      rw [hem, hP, hc, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add,
        ← Complex.exp_add]; congr 1; ring
    rw [this, Complex.exp_neg, hI, Complex.inv_I, neg_neg]
  have key : Real.sqrt π * z ^ (1 / 4 : ℂ) * airyBi (z * cexp (-(π * I / 3))) -
      R * em *
        (Complex.cos (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.sin (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range n,
            (-1) ^ j * (airyU (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      ((2 * cexp (π * I / 6) * c⁻¹) * X⁻¹ * rp + (-I * c) * X * rm) / 2 := by
    rw [airyBi_rot_pi_thirds_lower, Ap, Am, sub_add, cos_sub_shift, sin_sub_shift, ← hX, hA, k1]
    rw [k2]
    field_simp
    ring_nf
    rw [hR2]
    ring
  rw [key]
  refine (norm_pair_le' hX hrp hrm).trans (le_of_eq ?_)
  have nc : ‖c‖ = 1 := by
    rw [hc, show (π : ℂ) * I / 12 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have np : ‖cexp (π * I / 6)‖ = 1 := by
    rw [show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have n1 : ‖2 * cexp (π * I / 6) * c⁻¹‖ = 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, np, norm_inv, nc]; norm_num
  have n2 : ‖-I * c‖ = 1 := by rw [norm_mul, norm_neg, norm_I, nc]; norm_num
  rw [n1, n2]; norm_num

theorem hasDerivAt_airyBi_mul (ω z : ℂ) :
    HasDerivAt (fun z => airyBi (z * ω)) (airyBiD (z * ω) * ω) z := by
  have h := (hasDerivAt_airyBi (z * ω)).comp z ((hasDerivAt_id z).mul_const ω)
  rw [one_mul] at h
  exact h

/-- **DLMF 9.7.14** (upper signs): `Bi′(z e^{πi/3}) ∼ √(2/π) e^{−πi/6} z^{1/4}
(−sin(ζ − π/4 − (i/2) ln 2) ∑ (−1)^k v_{2k}/ζ^{2k} + cos(ζ − π/4 − (i/2) ln 2) ∑ (−1)^k
v_{2k+1}/ζ^{2k+1})`, uniformly in `|ph z| ≤ 2π/3 − δ`. -/
theorem dlmf_9_7_14_upper {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π / z ^ (1 / 4 : ℂ) * airyBiD (z * cexp (π * I / 3)) -
        Real.sqrt 2 * cexp (-(π * I / 6)) *
          (-Complex.sin (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
              (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
            Complex.cos (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
              (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      3 / 2 * Real.exp |(airyZeta z).im| * ((airyU (2 * n + 1 + 1) +
        (6 * ((2 * n + 1 : ℕ) : ℝ) + 1) / 6 * airyU (2 * n + 1)) / (‖airyZeta z‖ ^ (2 * n + 1 + 1) *
          Real.sin (δ / 2) ^ (3 * (2 * n + 1 + 1)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAiD_pm_pi_thirds hδ hδπ n hz
  have hD := deriv_airy_comb (hasDerivAt_airyBi_mul (cexp (π * I / 3))) _ _ _ _
    airyBi_rot_pi_thirds_upper z
  set X := cexp (airyZeta z * I) with hX
  set c := cexp (π * I / 12) with hc
  set P := cexp (π / 4 * I) with hP
  set R : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hR
  set em := cexp (-(π * I / 6)) with hem
  set wp := cexp (π * I / 3) with hwp
  set wm := cexp (-(π * I / 3)) with hwm
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hem0 : em ≠ 0 := Complex.exp_ne_zero _
  have hwp0 : wp ≠ 0 := Complex.exp_ne_zero _
  have hR2 : R ^ 2 = 2 := airy_sqrt_two_sq
  have hR0 : R ≠ 0 := fun h => by rw [h] at hR2; norm_num at hR2
  have hA : cexp ((π / 4 + I / 2 * Real.log 2) * I) = P * R⁻¹ := by
    rw [show ((π : ℂ) / 4 + I / 2 * Real.log 2) * I = π / 4 * I + -((Real.log 2 : ℂ) / 2) by
      linear_combination ((Real.log 2 : ℂ) / 2) * I_sq, Complex.exp_add, Complex.exp_neg,
      cexp_half_log_two]
  have hI := Complex.exp_pi_div_two_mul_I
  have hcP : c = em * P := by rw [hc, hem, hP, ← Complex.exp_add]; congr 1; ring
  have hω : wm = wp * (-(P⁻¹ * I * c)) := by
    symm
    calc wp * (-(P⁻¹ * I * c)) = cexp (π * I / 3) * cexp (π * I) * cexp (-(π / 4 * I)) *
          cexp (π / 2 * I) * cexp (π * I / 12) := by
          rw [Complex.exp_pi_mul_I, hI, Complex.exp_neg, hwp, hP, hc]; ring
      _ = cexp (-(π * I / 3) + 2 * π * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; ring
      _ = wm := by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hBD : airyBiD (z * wp) = I * airyAiD (z * wp) +
      2 * em * (-(P⁻¹ * I * c)) * airyAiD (z * wm) := by
    refine mul_left_cancel₀ hwp0 ?_
    linear_combination hD + (2 * em * airyAiD (z * wm)) * hω
  have key : Real.sqrt π / z ^ (1 / 4 : ℂ) * airyBiD (z * wp) -
      R * em *
        (-Complex.sin (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.cos (airyZeta z - π / 4 - I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      ((-(I * c)) * X⁻¹ * rp + (2 * em * P⁻¹ * I) * X * rm) / 2 := by
    rw [hBD, Ap, Am, sub_sub, cos_sub_shift, sin_sub_shift, ← hX, hA, hcP]
    field_simp
    ring_nf
    simp only [I_sq, hR2]
    ring
  rw [key]
  refine (norm_pair_le' hX hrp hrm).trans (le_of_eq ?_)
  have nc : ‖c‖ = 1 := by
    rw [hc, show (π : ℂ) * I / 12 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have nm : ‖em‖ = 1 := by
    rw [hem, show -((π : ℂ) * I / 6) = ((-(π / 6)) : ℝ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have nP : ‖P‖ = 1 := by
    rw [hP, show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have n1 : ‖-(I * c)‖ = 1 := by rw [norm_neg, norm_mul, norm_I, nc]; norm_num
  have n2 : ‖2 * em * P⁻¹ * I‖ = 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, nm, norm_inv, nP, norm_I]; norm_num
  rw [n1, n2]; norm_num

/-- **DLMF 9.7.14** (lower signs): `Bi′(z e^{−πi/3}) ∼ √(2/π) e^{πi/6} z^{1/4}
(−sin(ζ − π/4 + (i/2) ln 2) ∑ (−1)^k v_{2k}/ζ^{2k} + cos(ζ − π/4 + (i/2) ln 2) ∑ (−1)^k
v_{2k+1}/ζ^{2k+1})`, uniformly in `|ph z| ≤ 2π/3 − δ`. -/
theorem dlmf_9_7_14_lower {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (2 * π / 3 - δ)) :
    ‖Real.sqrt π / z ^ (1 / 4 : ℂ) * airyBiD (z * cexp (-(π * I / 3))) -
        Real.sqrt 2 * cexp (π * I / 6) *
          (-Complex.sin (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
              (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
            Complex.cos (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
              (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1))‖ ≤
      3 / 2 * Real.exp |(airyZeta z).im| * ((airyU (2 * n + 1 + 1) +
        (6 * ((2 * n + 1 : ℕ) : ℝ) + 1) / 6 * airyU (2 * n + 1)) / (‖airyZeta z‖ ^ (2 * n + 1 + 1) *
          Real.sin (δ / 2) ^ (3 * (2 * n + 1 + 1)) * Real.sqrt (Real.sin (δ / 2)))) := by
  obtain ⟨hz0, -, -⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, rm, hrp, hrm, Ap, Am⟩ := airyAiD_pm_pi_thirds hδ hδπ n hz
  have hD := deriv_airy_comb (hasDerivAt_airyBi_mul (cexp (-(π * I / 3)))) _ _ _ _
    airyBi_rot_pi_thirds_lower z
  set X := cexp (airyZeta z * I) with hX
  set c := cexp (π * I / 12) with hc
  set P := cexp (π / 4 * I) with hP
  set R : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hR
  set ep := cexp (π * I / 6) with hep
  set wp := cexp (π * I / 3) with hwp
  set wm := cexp (-(π * I / 3)) with hwm
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hep0 : ep ≠ 0 := Complex.exp_ne_zero _
  have hwm0 : wm ≠ 0 := Complex.exp_ne_zero _
  have hR2 : R ^ 2 = 2 := airy_sqrt_two_sq
  have hR0 : R ≠ 0 := fun h => by rw [h] at hR2; norm_num at hR2
  have hA : cexp ((π / 4 - I / 2 * Real.log 2) * I) = P * R := by
    rw [show ((π : ℂ) / 4 - I / 2 * Real.log 2) * I = π / 4 * I + (Real.log 2 : ℂ) / 2 by
      linear_combination (-(Real.log 2 : ℂ) / 2) * I_sq, Complex.exp_add, cexp_half_log_two]
  have hI := Complex.exp_pi_div_two_mul_I
  have hcP : c = ep⁻¹ * P := by
    rw [hc, hep, hP, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have hω : wp = wm * (P * I * c⁻¹) := by
    symm
    calc wm * (P * I * c⁻¹) = cexp (-(π * I / 3)) * cexp (π / 4 * I) * cexp (π / 2 * I) *
          cexp (-(π * I / 12)) := by rw [hI, Complex.exp_neg (π * I / 12), hwm, hP, hc]; ring
      _ = wp := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hwp]; congr 1; ring
  have hBD : airyBiD (z * wm) = -I * airyAiD (z * wm) +
      2 * ep * (P * I * c⁻¹) * airyAiD (z * wp) := by
    refine mul_left_cancel₀ hwm0 ?_
    linear_combination hD + (2 * ep * airyAiD (z * wp)) * hω
  have key : Real.sqrt π / z ^ (1 / 4 : ℂ) * airyBiD (z * wm) -
      R * ep *
        (-Complex.sin (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j) : ℂ) / airyZeta z ^ (2 * j) +
          Complex.cos (airyZeta z - π / 4 + I / 2 * Real.log 2) * ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * (airyV (2 * j + 1) : ℂ) / airyZeta z ^ (2 * j + 1)) =
      ((-(2 * ep * P * I)) * X⁻¹ * rp + (I * c⁻¹) * X * rm) / 2 := by
    rw [hBD, Ap, Am, sub_add, cos_sub_shift, sin_sub_shift, ← hX, hA, hcP]
    field_simp
    ring_nf
    simp only [I_sq, hR2]
    ring
  rw [key]
  refine (norm_pair_le' hX hrp hrm).trans (le_of_eq ?_)
  have nc : ‖c‖ = 1 := by
    rw [hc, show (π : ℂ) * I / 12 = ((π / 12 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have ne : ‖ep‖ = 1 := by
    rw [hep, show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have nP : ‖P‖ = 1 := by
    rw [hP, show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_real_mul_I _
  have n1 : ‖-(2 * ep * P * I)‖ = 2 := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, ne, nP, norm_I]; norm_num
  have n2 : ‖I * c⁻¹‖ = 1 := by rw [norm_mul, norm_I, norm_inv, nc]; norm_num
  rw [n1, n2]; norm_num

end Azurite.DLMF
