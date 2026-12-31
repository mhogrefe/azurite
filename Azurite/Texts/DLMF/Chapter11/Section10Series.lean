/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section12Trig
public import Azurite.Texts.DLMF.Chapter10.Section9
public import Azurite.Texts.DLMF.Chapter11.Section9
public import Azurite.Texts.DLMF.Chapter11.Section10

@[expose] public section

/-!
# DLMF §11.10 Anger–Weber functions: power series; Lommel, Struve and Bessel functions

With `T_N = (½z)^N/(Γ(½(N+ν)+1)Γ(½(N−ν)+1))` (`angerT`), 5.12.6 gives `𝐉_ν(z) = ∑_N cos(½π(ν−N))T_N` and `𝐄_ν(z) = ∑_N sin(½π(ν−N))T_N`
(`hasSum_angerJ`, `hasSum_weberEc`). All results of this file are read off from these series:

* 11.10.8–11.10.11 with absolute convergence (`dlmf_11_10_8`, `dlmf_11_10_9`, `dlmf_11_10_10`, `dlmf_11_10_11`);
* 11.10.17, 11.10.18 for `ν ∉ ℤ`;
* 11.10.22–11.10.24, 11.10.26; 11.10.27, 11.10.28; 11.10.29.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `(½z)^N/(Γ(½(N+ν)+1)Γ(½(N−ν)+1))`. -/
noncomputable def angerT (ν z : ℂ) (N : ℕ) : ℂ := (1 / 2 * z) ^ N * ((Gamma (1 / 2 * (N + ν) + 1))⁻¹ * (Gamma (1 / 2 * (N - ν) + 1))⁻¹)

theorem integral_sin_pow_mul_cexp (N : ℕ) (b : ℂ) : ∫ t in (0 : ℝ)..π, sin (t : ℂ) ^ N * cexp (I * b * t) =
    π * cexp (I * π * b / 2) * ((N ! : ℂ) / 2 ^ N) * ((Gamma (1 / 2 * (N + b) + 1))⁻¹ * (Gamma (1 / 2 * (N - b) + 1))⁻¹) := by
  have h := dlmf_5_12_6 (a := (N : ℂ) + 1) (by simp; positivity) b
  simp only [add_sub_cancel_right, cpow_natCast, ofReal_sin] at h
  have h1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
  have hf : (N ! : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [h, dlmfBeta, show ((N : ℂ) + 1 + b + 1) / 2 = 1 / 2 * (N + b) + 1 by ring, show ((N : ℂ) + 1 - b + 1) / 2 = 1 / 2 * (N - b) + 1 by ring,
    show 1 / 2 * ((N : ℂ) + b) + 1 + (1 / 2 * (N - b) + 1) = ((N + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

/-- `∫₀^π e^{c(νθ − z sin θ)}dθ = πe^{½cπν}∑ (−c)^N T_N`, `c = ±i`. -/
theorem hasSum_angK {c : ℂ} (hc : c = I ∨ c = -I) (ν z : ℂ) : HasSum (fun N : ℕ => π * cexp (c * π * ν / 2) * ((-c) ^ N * angerT ν z N)) (angK c (ν, z)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := π)
    (F := fun (N : ℕ) (θ : ℝ) => (-c * z) ^ N / (N ! : ℂ) * (sin (θ : ℂ) ^ N * cexp (c * ν * θ))) (f := fun θ : ℝ => cexp (c * (ν * θ - z * sin θ)))
    (fun N θ => ‖z‖ ^ N / N ! * ‖cexp (c * ν * θ)‖) (fun N => (by fun_prop : Continuous _).aestronglyMeasurable) (fun N => Eventually.of_forall fun θ _ => ?_)
    (Eventually.of_forall fun θ _ => (Real.summable_pow_div_factorial ‖z‖).mul_right _) ?_ (Eventually.of_forall fun θ _ => ?_)
  · rw [angK]
    refine h.congr_fun fun N => ?_
    rw [intervalIntegral.integral_const_mul]
    have hf : (N ! : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have h2 : (2 : ℂ) ^ N ≠ 0 := by positivity
    rcases hc with rfl | rfl
    · rw [integral_sin_pow_mul_cexp, angerT, mul_pow, mul_pow, one_div, inv_pow]
      field_simp
    · have e : ∀ θ : ℝ, sin (θ : ℂ) ^ N * cexp (-I * ν * θ) = sin (θ : ℂ) ^ N * cexp (I * (-ν) * θ) := fun θ => by congr 2; ring
      simp_rw [e]
      rw [integral_sin_pow_mul_cexp, angerT, mul_pow, mul_pow, one_div, inv_pow, sub_neg_eq_add, ← sub_eq_add_neg, show I * π * -ν / 2 = -I * π * ν / 2 by ring]
      field_simp
  · have hc1 : ‖-c‖ = 1 := by rcases hc with rfl | rfl <;> simp
    have h4 : ‖sin (θ : ℂ)‖ ≤ 1 := by rw [← ofReal_sin, norm_real]; exact Real.abs_sin_le_one θ
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul, hc1, one_mul, Complex.norm_natCast]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h4)
  · refine Continuous.intervalIntegrable ?_ _ _
    simp_rw [tsum_mul_right]
    fun_prop
  · have h5 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-c * z * sin θ)).mul_right (cexp (c * ν * θ))
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, show -c * z * sin (θ : ℂ) + c * ν * θ = c * (ν * θ - z * sin θ) by ring] at h5
    refine h5.congr_fun fun N => ?_
    rw [mul_pow (-c * z)]; ring

theorem neg_I_pow_eq (N : ℕ) : (-I) ^ N = cexp (-(N * π / 2) * I) ∧ I ^ N = cexp (N * π / 2 * I) := by
  have h1 : I = cexp (π / 2 * I) := Complex.exp_pi_div_two_mul_I.symm
  have h2 : -I = cexp (-(π / 2) * I) := by rw [← Complex.exp_neg_pi_div_two_mul_I]; congr 1; ring
  constructor
  · nth_rw 1 [h2]; rw [← Complex.exp_natCast_mul]; congr 1; ring
  · nth_rw 1 [h1]; rw [← Complex.exp_natCast_mul]; congr 1; ring

/-- `𝐉_ν(z) = ∑ cos(½π(ν − N))T_N`. -/
theorem hasSum_angerJ (ν z : ℂ) : HasSum (fun N : ℕ => cos (1 / 2 * π * (ν - N)) * angerT ν z N) (angerJ ν z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [angerJ_eq_angK]
  refine (((hasSum_angK (Or.inl rfl) ν z).add (hasSum_angK (Or.inr rfl) ν z)).mul_left (1 / (2 * π : ℂ))).congr_fun fun N => ?_
  obtain ⟨h1, h2⟩ := neg_I_pow_eq N
  rw [neg_neg, h1, h2, Complex.cos, show 1 / 2 * (π : ℂ) * (ν - N) * I = I * π * ν / 2 + -(N * π / 2) * I by ring,
    show -(1 / 2 * (π : ℂ) * (ν - N)) * I = -I * π * ν / 2 + N * π / 2 * I by ring, Complex.exp_add, Complex.exp_add]
  field_simp

/-- `𝐄_ν(z) = ∑ sin(½π(ν − N))T_N`. -/
theorem hasSum_weberEc (ν z : ℂ) : HasSum (fun N : ℕ => sin (1 / 2 * π * (ν - N)) * angerT ν z N) (weberEc ν z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberEc_eq_angK]
  refine (((hasSum_angK (Or.inl rfl) ν z).sub (hasSum_angK (Or.inr rfl) ν z)).mul_left (1 / (2 * π * I : ℂ))).congr_fun fun N => ?_
  obtain ⟨h1, h2⟩ := neg_I_pow_eq N
  rw [neg_neg, h1, h2, Complex.sin, show 1 / 2 * (π : ℂ) * (ν - N) * I = I * π * ν / 2 + -(N * π / 2) * I by ring,
    show -(1 / 2 * (π : ℂ) * (ν - N)) * I = -I * π * ν / 2 + N * π / 2 * I by ring, Complex.exp_add, Complex.exp_add]
  generalize cexp (I * π * ν / 2) = E1
  generalize cexp (-I * π * ν / 2) = E2
  field_simp
  linear_combination (angerT ν z N * (E2 * cexp (N * π * I / 2) - E1 * cexp (-(N * π * I / 2)))) * I_sq

theorem summable_norm_angerT (ν z : ℂ) : Summable fun N => ‖angerT ν z N‖ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := (hasSum_angK (Or.inl rfl) ν z).summable.norm
  simp_rw [norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul] at h
  have hne : ‖(π : ℂ)‖ * ‖cexp (I * π * ν / 2)‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hπ) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
  exact (summable_mul_left_iff hne).1 h

/-! ### (iii) Maclaurin series -/

/-- **DLMF 11.10.10**. -/
noncomputable def angerS1 (ν z : ℂ) : ℂ := ∑' k : ℕ, (-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma (k + 1 / 2 * ν + 1) * Gamma (k - 1 / 2 * ν + 1))

/-- **DLMF 11.10.11**. -/
noncomputable def angerS2 (ν z : ℂ) : ℂ := ∑' k : ℕ, (-1) ^ k * (1 / 2 * z) ^ (2 * k + 1) / (Gamma (k + 1 / 2 * ν + 3 / 2) * Gamma (k - 1 / 2 * ν + 3 / 2))

theorem angerT_even (ν z : ℂ) (k : ℕ) :
    (-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma (k + 1 / 2 * ν + 1) * Gamma (k - 1 / 2 * ν + 1)) = (-1) ^ k * angerT ν z (2 * k) := by
  rw [angerT, show 1 / 2 * (((2 * k : ℕ) : ℂ) + ν) + 1 = k + 1 / 2 * ν + 1 by push_cast; ring, show 1 / 2 * (((2 * k : ℕ) : ℂ) - ν) + 1 = k - 1 / 2 * ν + 1 by push_cast; ring,
    div_eq_mul_inv, mul_inv]; ring

theorem angerT_odd (ν z : ℂ) (k : ℕ) :
    (-1) ^ k * (1 / 2 * z) ^ (2 * k + 1) / (Gamma (k + 1 / 2 * ν + 3 / 2) * Gamma (k - 1 / 2 * ν + 3 / 2)) = (-1) ^ k * angerT ν z (2 * k + 1) := by
  rw [angerT, show 1 / 2 * (((2 * k + 1 : ℕ) : ℂ) + ν) + 1 = k + 1 / 2 * ν + 3 / 2 by push_cast; ring,
    show 1 / 2 * (((2 * k + 1 : ℕ) : ℂ) - ν) + 1 = k - 1 / 2 * ν + 3 / 2 by push_cast; ring, div_eq_mul_inv, mul_inv]; ring

/-- **DLMF 11.10.10**: absolute convergence for all `z`. -/
theorem dlmf_11_10_10 (ν z : ℂ) : (Summable fun k : ℕ => ‖(-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma (k + 1 / 2 * ν + 1) * Gamma (k - 1 / 2 * ν + 1))‖) ∧
    HasSum (fun k : ℕ => (-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma (k + 1 / 2 * ν + 1) * Gamma (k - 1 / 2 * ν + 1))) (angerS1 ν z) := by
  have h : Summable fun k : ℕ => ‖(-1) ^ k * (1 / 2 * z) ^ (2 * k) / (Gamma (k + 1 / 2 * ν + 1) * Gamma (k - 1 / 2 * ν + 1))‖ := by
    simp_rw [angerT_even, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (summable_norm_angerT ν z).comp_injective (i := fun k : ℕ => 2 * k) fun a b h => by simpa using h
  exact ⟨h, h.of_norm.hasSum⟩

/-- **DLMF 11.10.11**: absolute convergence for all `z`. -/
theorem dlmf_11_10_11 (ν z : ℂ) : (Summable fun k : ℕ => ‖(-1) ^ k * (1 / 2 * z) ^ (2 * k + 1) / (Gamma (k + 1 / 2 * ν + 3 / 2) * Gamma (k - 1 / 2 * ν + 3 / 2))‖) ∧
    HasSum (fun k : ℕ => (-1) ^ k * (1 / 2 * z) ^ (2 * k + 1) / (Gamma (k + 1 / 2 * ν + 3 / 2) * Gamma (k - 1 / 2 * ν + 3 / 2))) (angerS2 ν z) := by
  have h : Summable fun k : ℕ => ‖(-1) ^ k * (1 / 2 * z) ^ (2 * k + 1) / (Gamma (k + 1 / 2 * ν + 3 / 2) * Gamma (k - 1 / 2 * ν + 3 / 2))‖ := by
    simp_rw [angerT_odd, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (summable_norm_angerT ν z).comp_injective (i := fun k : ℕ => 2 * k + 1) fun a b h => by simpa using h
  exact ⟨h, h.of_norm.hasSum⟩

theorem cos_natCast_mul_pi_complex (k : ℕ) : cos ((k : ℂ) * π) = (-1) ^ k := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.cos_nat_mul_pi k)

theorem sin_natCast_mul_pi_complex (k : ℕ) : sin ((k : ℂ) * π) = 0 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sin_nat_mul_pi k)

theorem cos_sub_nat_mul_pi' (a : ℂ) (k : ℕ) : cos (a - k * π) = (-1) ^ k * cos a ∧ sin (a - k * π) = (-1) ^ k * sin a := by
  rw [Complex.cos_sub, Complex.sin_sub, cos_natCast_mul_pi_complex, sin_natCast_mul_pi_complex]; constructor <;> ring

/-- **DLMF 11.10.8**. -/
theorem dlmf_11_10_8 (ν z : ℂ) : angerJ ν z = cos (1 / 2 * π * ν) * angerS1 ν z + sin (1 / 2 * π * ν) * angerS2 ν z := by
  refine (hasSum_angerJ ν z).unique (HasSum.even_add_odd (((dlmf_11_10_10 ν z).2.mul_left _).congr_fun fun k => ?_) (((dlmf_11_10_11 ν z).2.mul_left _).congr_fun fun k => ?_))
  · rw [angerT_even, show 1 / 2 * (π : ℂ) * (ν - (2 * k : ℕ)) = 1 / 2 * π * ν - k * π by push_cast; ring, (cos_sub_nat_mul_pi' _ _).1]; ring
  · rw [angerT_odd, show 1 / 2 * (π : ℂ) * (ν - (2 * k + 1 : ℕ)) = 1 / 2 * π * ν - k * π - π / 2 by push_cast; ring, Complex.cos_sub_pi_div_two, (cos_sub_nat_mul_pi' _ _).2]; ring

/-- **DLMF 11.10.9**. -/
theorem dlmf_11_10_9 (ν z : ℂ) : weberEc ν z = sin (1 / 2 * π * ν) * angerS1 ν z - cos (1 / 2 * π * ν) * angerS2 ν z := by
  rw [sub_eq_add_neg, ← neg_mul]
  refine (hasSum_weberEc ν z).unique (HasSum.even_add_odd (((dlmf_11_10_10 ν z).2.mul_left _).congr_fun fun k => ?_) (((dlmf_11_10_11 ν z).2.mul_left _).congr_fun fun k => ?_))
  · rw [angerT_even, show 1 / 2 * (π : ℂ) * (ν - (2 * k : ℕ)) = 1 / 2 * π * ν - k * π by push_cast; ring, (cos_sub_nat_mul_pi' _ _).2]; ring
  · rw [angerT_odd, show 1 / 2 * (π : ℂ) * (ν - (2 * k + 1 : ℕ)) = 1 / 2 * π * ν - k * π - π / 2 by push_cast; ring, Complex.sin_sub_pi_div_two, (cos_sub_nat_mul_pi' _ _).1]; ring

/-! ### (vi) Lommel functions -/

theorem lommelReg_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (m : ℤ) : LommelReg m ν := fun n =>
  ⟨fun e => hν (-(2 * n + 1) - m) (by push_cast; linear_combination e), fun e => hν (m + (2 * n + 1)) (by push_cast; linear_combination -e)⟩

theorem lommelReg_zero_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) : LommelReg 0 ν := by have := lommelReg_of_not_int hν 0; rwa [Int.cast_zero] at this

theorem lommelReg_neg_one_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) : LommelReg (-1) ν := by
  have := lommelReg_of_not_int hν (-1); push_cast at this; exact this

theorem half_sin_cos_ne {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) : sin (1 / 2 * π * ν) ≠ 0 ∧ cos (1 / 2 * π * ν) ≠ 0 := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  rw [show ν * (π : ℂ) = 2 * (1 / 2 * π * ν) by ring, Complex.sin_two_mul] at hs
  exact ⟨fun h => hs (by rw [h]; ring), fun h => hs (by rw [h]; ring)⟩

theorem lommel_gamma_zero (ν : ℂ) : Gamma (1 / 2 * 0 + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * 0 - 1 / 2 * ν + 1 / 2) = π / cos (1 / 2 * π * ν) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 * 0 + 1 / 2 * ν + 1 / 2)
  rw [show (π : ℂ) * (1 / 2 * 0 + 1 / 2 * ν + 1 / 2) = 1 / 2 * π * ν + π / 2 by ring, Complex.sin_add_pi_div_two] at h
  rw [← h]; congr 2; ring

theorem lommel_gamma_neg_one {ν : ℂ} (hν0 : ν ≠ 0) :
    ν * (Gamma (1 / 2 * -1 + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * -1 - 1 / 2 * ν + 1 / 2)) = -(2 * π / sin (1 / 2 * π * ν)) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 * ν)
  have h2 := Complex.Gamma_add_one (-(1 / 2 * ν)) (neg_ne_zero.2 (mul_ne_zero (by norm_num) hν0))
  rw [show 1 - 1 / 2 * ν = -(1 / 2 * ν) + 1 by ring, h2, show (π : ℂ) * (1 / 2 * ν) = 1 / 2 * π * ν by ring] at h
  rw [show 1 / 2 * -1 + 1 / 2 * ν + 1 / 2 = 1 / 2 * ν by ring, show 1 / 2 * -1 - 1 / 2 * ν + 1 / 2 = -(1 / 2 * ν) by ring, mul_div_assoc]
  linear_combination -2 * h

/-- `s_{0,ν} = πS₂/(2cos(½πν))`. -/
theorem lommels_zero_eq {ν : ℂ} (hR : LommelReg 0 ν) (z : ℂ) : lommels 0 ν z = π / (2 * cos (1 / 2 * π * ν)) * angerS2 ν z := by
  rw [lommels_eq, zero_add, cpow_one, qser, pseries, ← tsum_mul_left, angerS2, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lommelC_gamma hR, lommel_gamma_zero, angerT_odd, angerT, show 1 / 2 * 0 + 1 / 2 * ν + 1 / 2 + ((k + 1 : ℕ) : ℂ) = 1 / 2 * (((2 * k + 1 : ℕ) : ℂ) + ν) + 1 by push_cast; ring,
    show 1 / 2 * 0 - 1 / 2 * ν + 1 / 2 + ((k + 1 : ℕ) : ℂ) = 1 / 2 * (((2 * k + 1 : ℕ) : ℂ) - ν) + 1 by push_cast; ring, pow_succ (1 / 2 * z), pow_mul,
    show (1 / 2 * z) ^ 2 = 1 / 4 * z ^ 2 by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- `νs_{−1,ν} = −πS₁/(2sin(½πν))`. -/
theorem lommels_neg_one_eq {ν : ℂ} (hR : LommelReg (-1) ν) (z : ℂ) : ν * lommels (-1) ν z = -(π / (2 * sin (1 / 2 * π * ν))) * angerS1 ν z := by
  have hν0 : ν ≠ 0 := fun h => (hR 0).1 (by rw [h]; push_cast; ring)
  rw [lommels_eq, neg_add_cancel, cpow_zero, one_mul, qser, pseries, ← tsum_mul_left, angerS1, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lommelC_gamma hR, angerT_even, angerT, show 1 / 2 * -1 + 1 / 2 * ν + 1 / 2 + ((k + 1 : ℕ) : ℂ) = 1 / 2 * (((2 * k : ℕ) : ℂ) + ν) + 1 by push_cast; ring,
    show 1 / 2 * -1 - 1 / 2 * ν + 1 / 2 + ((k + 1 : ℕ) : ℂ) = 1 / 2 * (((2 * k : ℕ) : ℂ) - ν) + 1 by push_cast; ring, pow_mul,
    show (1 / 2 * z) ^ 2 = 1 / 4 * z ^ 2 by ring]
  generalize (Gamma (1 / 2 * (((2 * k : ℕ) : ℂ) + ν) + 1))⁻¹ * (Gamma (1 / 2 * (((2 * k : ℕ) : ℂ) - ν) + 1))⁻¹ = W
  have e : -(π / (2 * sin (1 / 2 * π * ν))) = 1 / 4 * -(2 * π / sin (1 / 2 * π * ν)) := by simp only [div_eq_mul_inv, mul_inv]; ring
  rw [e, ← lommel_gamma_neg_one hν0]; ring

/-- **DLMF 11.10.17**, `ν ∉ ℤ` (at integers `s_{0,ν}` or `s_{−1,ν}` is infinite and the right-hand side is a limit). -/
theorem dlmf_11_10_17 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) : angerJ ν z = sin (π * ν) / π * (lommels 0 ν z - ν * lommels (-1) ν z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨h1, h2⟩ := half_sin_cos_ne hν
  rw [lommels_neg_one_eq (lommelReg_neg_one_of_not_int hν), lommels_zero_eq (lommelReg_zero_of_not_int hν), dlmf_11_10_8, show (π : ℂ) * ν = 2 * (1 / 2 * π * ν) by ring, Complex.sin_two_mul]
  generalize sin (1 / 2 * π * ν) = s at *
  generalize cos (1 / 2 * π * ν) = c at *
  field_simp; ring

/-- **DLMF 11.10.18**, `ν ∉ ℤ`. -/
theorem dlmf_11_10_18 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    weberEc ν z = -(1 / π) * (1 + cos (π * ν)) * lommels 0 ν z - ν / π * (1 - cos (π * ν)) * lommels (-1) ν z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨h1, h2⟩ := half_sin_cos_ne hν
  have h3 := lommels_neg_one_eq (lommelReg_neg_one_of_not_int hν) z
  have h4 := Complex.sin_sq_add_cos_sq (1 / 2 * π * ν)
  have e1 : 1 + cos (π * ν) = 2 * cos (1 / 2 * π * ν) ^ 2 := by rw [show (π : ℂ) * ν = 2 * (1 / 2 * π * ν) by ring, Complex.cos_two_mul]; ring
  have e2 : 1 - cos (π * ν) = 2 * sin (1 / 2 * π * ν) ^ 2 := by rw [show (π : ℂ) * ν = 2 * (1 / 2 * π * ν) by ring, Complex.cos_two_mul]; linear_combination -2 * h4
  rw [show ν / π * (1 - cos (π * ν)) * lommels (-1) ν z = 1 / π * (1 - cos (π * ν)) * (ν * lommels (-1) ν z) by ring, h3, lommels_zero_eq (lommelReg_zero_of_not_int hν), dlmf_11_10_9, e1, e2]
  generalize sin (1 / 2 * π * ν) = s at *
  generalize cos (1 / 2 * π * ν) = c at *
  field_simp; ring

/-! ### Struve functions -/

/-- `1/Γ(½ − k) = (−1)^kΓ(k + ½)/π`. -/
theorem one_div_Gamma_half_sub_nat (k : ℕ) : (Gamma (1 / 2 - k))⁻¹ = (-1) ^ k * Gamma (k + 1 / 2) / π := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := Complex.Gamma_mul_Gamma_one_sub ((k : ℂ) + 1 / 2)
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h0 : (-1 : ℂ) ^ k ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [show 1 - ((k : ℂ) + 1 / 2) = 1 / 2 - k by ring, show (π : ℂ) * (k + 1 / 2) = k * π + π / 2 by ring, Complex.sin_add_pi_div_two, cos_natCast_mul_pi_complex] at h
  have hG : Gamma (1 / 2 - (k : ℂ)) ≠ 0 := fun e => by rw [e, mul_zero] at h; exact div_ne_zero hπ h0 h.symm
  rw [eq_div_iff h0] at h
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (mul_ne_zero h0 fun e => by rw [e] at h; simp at h; exact hπ h.symm)]
  linear_combination h

theorem hasSum_struveH (ν z : ℂ) : HasSum (fun k : ℕ => (1 / 2 * z) ^ (ν + 1) * (struveC ν k * (1 / 4 * z ^ 2) ^ k)) (struveH ν z) := by
  rw [struveH_eq]; exact ((struveC_entire ν).summable _).hasSum.mul_left _

theorem sin_half_pi_odd (j : ℕ) : sin (1 / 2 * π * (2 * j + 1)) = (-1) ^ j := by
  rw [show 1 / 2 * (π : ℂ) * (2 * j + 1) = j * π + π / 2 by ring, Complex.sin_add_pi_div_two, cos_natCast_mul_pi_complex]

/-- Only the indices `N = r + 2i`, `r = (n + 1) mod 2`, contribute to `𝐄_{±n}`. -/
theorem hasSum_weberEc_int {n : ℕ} {ν : ℂ} (hν : ν = n ∨ ν = -n) (z : ℂ) :
    HasSum (fun i : ℕ => sin (1 / 2 * π * (ν - ((n + 1) % 2 + 2 * i : ℕ))) * angerT ν z ((n + 1) % 2 + 2 * i)) (weberEc ν z) := by
  have hinj : Function.Injective fun i : ℕ => (n + 1) % 2 + 2 * i := fun a b h => by simp only at h; omega
  refine (hinj.hasSum_iff (f := fun N : ℕ => sin (1 / 2 * π * (ν - N)) * angerT ν z N) fun N hN => ?_).2 (hasSum_weberEc ν z)
  have h1 : (N + n) % 2 = 0 := by
    by_contra h
    exact hN ⟨N / 2, by simp only; omega⟩
  have key : ∃ m : ℤ, ν - N = 2 * m := by
    rcases hν with rfl | rfl
    · refine ⟨((n : ℤ) - N) / 2, ?_⟩
      have h2 : (2 : ℤ) * (((n : ℤ) - N) / 2) = n - N := by omega
      have h3 := congrArg (fun x : ℤ => (x : ℂ)) h2
      push_cast at h3 ⊢; exact h3.symm
    · refine ⟨(-(n : ℤ) - N) / 2, ?_⟩
      have h2 : (2 : ℤ) * ((-(n : ℤ) - N) / 2) = -n - N := by omega
      have h3 := congrArg (fun x : ℤ => (x : ℂ)) h2
      push_cast at h3 ⊢; exact h3.symm
  obtain ⟨m, hm⟩ := key
  rw [hm, show 1 / 2 * (π : ℂ) * (2 * m) = m * π by ring, Complex.sin_int_mul_pi, zero_mul]

/-- **DLMF 11.10.24**: the numbers of terms in 11.10.22 and 11.10.23, `m₁ + 1 = ⌊(n+1)/2⌋` and `m₂ + 1 = ⌊n/2⌋`. -/
theorem dlmf_11_10_24 (n : ℕ) : ⌊(1 / 2 * n - 1 / 2 : ℚ)⌋ + 1 = ((n + 1) / 2 : ℕ) ∧ ⌈(1 / 2 * n - 3 / 2 : ℚ)⌉ + 1 = (n / 2 : ℕ) := by
  have h1 : (2 : ℚ) * ((n + 1) / 2 : ℕ) + ((n + 1) % 2 : ℕ) = n + 1 := by exact_mod_cast Nat.div_add_mod (n + 1) 2
  have h2 : (2 : ℚ) * (n / 2 : ℕ) + (n % 2 : ℕ) = n := by exact_mod_cast Nat.div_add_mod n 2
  have h3 : (((n + 1) % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (by omega : (n + 1) % 2 ≤ 1)
  have h4 : ((n % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
  have h5 : (0 : ℚ) ≤ ((n + 1) % 2 : ℕ) := Nat.cast_nonneg _
  have h6 : (0 : ℚ) ≤ (n % 2 : ℕ) := Nat.cast_nonneg _
  constructor
  · rw [← eq_sub_iff_add_eq, Int.floor_eq_iff]; simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; constructor <;> linarith
  · rw [← eq_sub_iff_add_eq, Int.ceil_eq_iff]; simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; constructor <;> linarith

/-- **DLMF 11.10.22**: `𝐄_n(z) = −𝐇_n(z) + (1/π)∑_{k=0}^{m₁} Γ(k+½)/Γ(n+½−k)·(½z)^{n−2k−1}`, `m₁ = ⌊½n − ½⌋` (`dlmf_11_10_24`), `n = 0, 1, 2, …`
(empty sum for `n = 0`). -/
theorem dlmf_11_10_22 (n : ℕ) (z : ℂ) : weberEc n z = -struveH n z +
    1 / π * ∑ k ∈ Finset.range ((n + 1) / 2), Gamma (k + 1 / 2) / Gamma (n + 1 / 2 - k) * (1 / 2 * z) ^ (n - 2 * k - 1) := by
  set M := (n + 1) / 2 with hM
  set f : ℕ → ℂ := fun i => sin (1 / 2 * π * ((n : ℂ) - ((n + 1) % 2 + 2 * i : ℕ))) * angerT n z ((n + 1) % 2 + 2 * i) with hf
  have h1 := (hasSum_nat_add_iff' M).2 (hasSum_weberEc_int (Or.inl rfl) z : HasSum f _)
  have h2 : HasSum (fun j => f (j + M)) (-struveH n z) := by
    refine (hasSum_struveH n z).neg.congr_fun fun j => ?_
    have e : (n + 1) % 2 + 2 * (j + M) = n + 1 + 2 * j := by omega
    simp only [hf]
    rw [e, show 1 / 2 * (π : ℂ) * (n - (n + 1 + 2 * j : ℕ)) = -(1 / 2 * π * (2 * j + 1)) by push_cast; ring, Complex.sin_neg, sin_half_pi_odd, angerT, struveC,
      show 1 / 2 * (((n + 1 + 2 * j : ℕ) : ℂ) + n) + 1 = n + j + 3 / 2 by push_cast; ring, show 1 / 2 * (((n + 1 + 2 * j : ℕ) : ℂ) - n) + 1 = j + 3 / 2 by push_cast; ring,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast, pow_add, pow_mul, show (1 / 2 * z) ^ 2 = 1 / 4 * z ^ 2 by ring]
    ring
  have h3 : ∑ i ∈ Finset.range M, f i = 1 / π * ∑ k ∈ Finset.range M, Gamma (k + 1 / 2) / Gamma (n + 1 / 2 - k) * (1 / 2 * z) ^ (n - 2 * k - 1) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 2 * k + 1 ≤ n := by have := Finset.mem_range.1 hk; omega
    have e : (n + 1) % 2 + 2 * (M - 1 - k) = n - 2 * k - 1 := by omega
    have e2 : ((n - 2 * k - 1 : ℕ) : ℂ) = n - 2 * k - 1 := by rw [show n - 2 * k - 1 = n - (2 * k + 1) by omega, Nat.cast_sub hk']; push_cast; ring
    have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    simp only [hf]
    rw [e, angerT, e2, show 1 / 2 * (π : ℂ) * (n - (n - 2 * k - 1)) = 1 / 2 * π * (2 * k + 1) by ring, sin_half_pi_odd,
      show 1 / 2 * ((n : ℂ) - 2 * k - 1 + n) + 1 = n + 1 / 2 - k by ring, show 1 / 2 * ((n : ℂ) - 2 * k - 1 - n) + 1 = 1 / 2 - k by ring, one_div_Gamma_half_sub_nat]
    simp only [div_eq_mul_inv]
    linear_combination ((1 * 2⁻¹ * z) ^ (n - 2 * k - 1) * (Gamma (n + 1 * 2⁻¹ - k))⁻¹ * Gamma (k + 1 * 2⁻¹) * (π : ℂ)⁻¹) * h4
  have h5 := h1.unique h2
  rw [← h3]; linear_combination h5

/-- **DLMF 11.10.23**: `𝐄_{−n}(z) = −𝐇_{−n}(z) + ((−1)^{n+1}/π)∑_{k=0}^{m₂} Γ(n−k−½)/Γ(k+3/2)·(½z)^{−n+2k+1}`, `m₂ = ⌈½n − 3/2⌉` (`dlmf_11_10_24`), `z ≠ 0`. -/
theorem dlmf_11_10_23 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : weberEc (-n) z = -struveH (-n) z +
    (-1) ^ (n + 1) / π * ∑ k ∈ Finset.range (n / 2), Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (1 / 2 * z) ^ (-(n : ℂ) + 2 * k + 1) := by
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  set f : ℕ → ℂ := fun k => (1 / 2 * z) ^ (-(n : ℂ) + 1) * (struveC (-n) k * (1 / 4 * z ^ 2) ^ k) with hf
  have hpow : ∀ k : ℕ, (1 / 2 * z) ^ (-(n : ℂ) + 1) * (1 / 4 * z ^ 2) ^ k = (1 / 2 * z) ^ (-(n : ℂ) + 2 * k + 1) := fun k => by
    rw [show (1 / 4 * z ^ 2) = (1 / 2 * z) ^ 2 by ring, ← pow_mul, ← cpow_natCast, ← cpow_add _ _ hz2]; congr 1; push_cast; ring
  have h1 := (hasSum_nat_add_iff' (n / 2)).2 (hasSum_struveH (-n) z : HasSum f _)
  have h2 : HasSum (fun j => f (j + n / 2)) (-weberEc (-n) z) := by
    refine (hasSum_weberEc_int (Or.inr rfl) z).neg.congr_fun fun i => ?_
    have e : (((n + 1) % 2 + 2 * i : ℕ) : ℂ) = -n + 2 * (i + n / 2 : ℕ) + 1 := by
      have h := (by omega : (n + 1) % 2 + 2 * i + n = 2 * (i + n / 2) + 1)
      have h' := congrArg (fun x : ℕ => (x : ℂ)) h
      simp only [Nat.cast_add _ n] at h'
      push_cast at h' ⊢; linear_combination h'
    simp only [hf]
    rw [mul_left_comm, hpow, angerT, ← cpow_natCast, e, show 1 / 2 * (π : ℂ) * (-n - (-n + 2 * (i + n / 2 : ℕ) + 1)) = -(1 / 2 * π * (2 * (i + n / 2 : ℕ) + 1)) by ring,
      Complex.sin_neg, sin_half_pi_odd, struveC, show 1 / 2 * (-(n : ℂ) + 2 * (i + n / 2 : ℕ) + 1 + -n) + 1 = -n + (i + n / 2 : ℕ) + 3 / 2 by ring,
      show 1 / 2 * (-(n : ℂ) + 2 * (i + n / 2 : ℕ) + 1 - -n) + 1 = (i + n / 2 : ℕ) + 3 / 2 by ring]
    ring
  have h3 : ∑ i ∈ Finset.range (n / 2), f i =
      (-1) ^ (n + 1) / π * ∑ k ∈ Finset.range (n / 2), Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (1 / 2 * z) ^ (-(n : ℂ) + 2 * k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by have := Finset.mem_range.1 hk; omega : k + 1 ≤ n)
    have hjc : (n : ℂ) = k + 1 + j := by rw [hj]; push_cast; ring
    have h4 : ((-1 : ℂ) ^ (n + 1)) = (-1) ^ k * (-1) ^ j := by rw [hj, show k + 1 + j + 1 = k + j + 2 by ring, pow_add, pow_add]; norm_num
    simp only [hf]
    rw [mul_left_comm, hpow, struveC, show -(n : ℂ) + k + 3 / 2 = 1 / 2 - j by rw [hjc]; ring, one_div_Gamma_half_sub_nat, h4, show (n : ℂ) - k - 1 / 2 = j + 1 / 2 by rw [hjc]; ring]
    simp only [div_eq_mul_inv]; ring
  have h5 := h1.unique h2
  rw [← h3]; linear_combination h5

/-- **DLMF 11.10.26**: `𝐄₀ = −𝐇₀`, `𝐄₁ = 2/π − 𝐇₁`. -/
theorem dlmf_11_10_26 (z : ℂ) : weberEc 0 z = -struveH 0 z ∧ weberEc 1 z = 2 / π - struveH 1 z := by
  constructor
  · have h := dlmf_11_10_22 0 z
    simpa using h
  · have h := dlmf_11_10_22 1 z
    have h1 : Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have h2 := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    rw [show (1 + 1) / 2 = 1 by norm_num, Finset.sum_range_one, Nat.cast_zero, zero_add, sub_zero, Nat.cast_one, add_comm (1 : ℂ) (1 / 2), h2] at h
    rw [h]
    simp only [mul_zero, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    generalize Gamma (1 / 2 : ℂ) = G at *
    field_simp; ring

/-- **DLMF 11.10.29**: `𝐉_n = J_n`, `n ∈ ℤ`. -/
theorem dlmf_11_10_29 (n : ℤ) (z : ℂ) : angerJ n z = besselJ n z := by
  rw [(dlmf_10_9_2 n z).1, angerJ]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [← Complex.cos_neg]; congr 1; push_cast; ring

/-- **DLMF 11.10.27**: `∂𝐉_ν(z)/∂ν = ½π𝐇₀(z)` at `ν = 0`; differentiate 11.10.14. -/
theorem dlmf_11_10_27 (z : ℂ) : HasDerivAt (fun ν => angerJ ν z) (1 / 2 * π * struveH 0 z) 0 := by
  have hJ := (differentiable_angerJ_nu z 0).hasDerivAt
  have hE := (differentiable_weberEc_nu z 0).hasDerivAt
  set d := deriv (fun ν => angerJ ν z) 0
  have hlin : HasDerivAt (fun ν : ℂ => (π : ℂ) * ν) π 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hs := hlin.csin.mul hE
  have hJn : HasDerivAt (fun ν : ℂ => angerJ (-ν) z) (-d) 0 := by
    have h1 : HasDerivAt (fun ν => angerJ ν z) d (-(0 : ℂ)) := by rw [neg_zero]; exact hJ
    exact (h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))).congr_deriv (by ring)
  have hr := hJn.sub (hlin.ccos.mul hJ)
  have h2 := hs.unique (hr.congr_of_eventuallyEq (Eventually.of_forall fun ν => dlmf_11_10_14 ν z))
  simp only [mul_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, add_zero, one_mul, neg_zero, zero_add] at h2
  rw [(dlmf_11_10_26 z).1] at h2
  exact hJ.congr_deriv (by linear_combination (1 / 2) * h2)

/-- **DLMF 11.10.28**: `∂𝐄_ν(z)/∂ν = ½πJ₀(z)` at `ν = 0`; differentiate 11.10.13. -/
theorem dlmf_11_10_28 (z : ℂ) : HasDerivAt (fun ν => weberEc ν z) (1 / 2 * π * besselJ 0 z) 0 := by
  have hJ := (differentiable_angerJ_nu z 0).hasDerivAt
  have hE := (differentiable_weberEc_nu z 0).hasDerivAt
  set d := deriv (fun ν => weberEc ν z) 0
  have hlin : HasDerivAt (fun ν : ℂ => (π : ℂ) * ν) π 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hs := hlin.csin.mul hJ
  have hEn : HasDerivAt (fun ν : ℂ => weberEc (-ν) z) (-d) 0 := by
    have h1 : HasDerivAt (fun ν => weberEc ν z) d (-(0 : ℂ)) := by rw [neg_zero]; exact hE
    exact (h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))).congr_deriv (by ring)
  have hr := (hlin.ccos.mul hE).sub hEn
  have h2 := hs.unique (hr.congr_of_eventuallyEq (Eventually.of_forall fun ν => dlmf_11_10_13 ν z))
  have h3 := dlmf_11_10_29 0 z
  rw [Int.cast_zero] at h3
  simp only [mul_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, add_zero, one_mul, neg_zero, zero_add, h3] at h2
  exact hE.congr_deriv (by linear_combination -(1 / 2) * h2)

end Azurite.DLMF
