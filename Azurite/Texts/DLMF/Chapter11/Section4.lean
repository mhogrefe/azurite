/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section39
public import Azurite.Texts.DLMF.Chapter11.Section2Surface
public import Azurite.Texts.DLMF.Chapter11.Section3

@[expose] public section

/-!
# DLMF §11.4 Basic Properties (of the Struve functions)

Source: <https://dlmf.nist.gov/11.4>. This file: (i) half-integer orders, (ii) inequalities, (iii) analytic continuation, (v) recurrence
relations and derivatives. The expansions in series of Bessel functions, (iv), are in `Section4Series.lean`.

* (i) `I_{−n−½}` and `J_{−n−½}` begin with `n + 1` terms of negative index in the Struve series; what follows is `𝐋_{n+½}` or `±𝐇_{n+½}`.
* (ii) 11.4.15: the numbers `|ν + 3/2|, |ν + 5/2|, |ν + 9/2|, …` on the page skip `|ν + 7/2|`. The theorem takes the smallest of all `|ν + 3/2 + j|`;
  without `7/2` the bound is false (`dlmf_11_4_15_erratum`). At `z = 0` both sides are `0`, so the strict inequality needs `z ≠ 0`.
* (iii) on the surface of `ln z`, with `struveHL ν (ln z) = 𝐇_ν(z)`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### (i) Half-integer orders -/

/-- `1/Γ(½ − m) = (−1)^m(2m)!/(4^m m! √π)`. -/
theorem inv_Gamma_half_sub_nat (m : ℕ) :
    (Gamma (1 / 2 - (m : ℂ)))⁻¹ = (-1) ^ m * ((2 * m)! : ℂ) / (4 ^ m * (m ! : ℂ) * √π) := by
  induction m with
  | zero =>
    have h : Gamma (1 / 2 : ℂ) = √π := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    rw [Nat.cast_zero, sub_zero, h]; simp
  | succ m ih =>
    have h := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 2 - ((m + 1 : ℕ) : ℂ))
    rw [show 1 / 2 - ((m + 1 : ℕ) : ℂ) + 1 = 1 / 2 - (m : ℂ) by push_cast; ring, ih] at h
    have hπ : (√π : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 Real.pi_pos
      exact_mod_cast this.ne'
    have hm : ((m ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    rw [h, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    generalize ((m ! : ℕ) : ℂ) = f at *
    generalize (((2 * m)! : ℕ) : ℂ) = g at *
    field_simp
    ring

/-- The coefficients of `J_{−n−½}`: `n + 1` terms, then those of `𝐇_{n+½}`. -/
theorem besselC_neg_half_odd (n : ℕ) :
    (∀ m ≤ n, besselC (-(n : ℂ) - 1 / 2) (n - m) = (-1) ^ n * (((2 * m)! : ℂ) / (4 ^ m * (m ! : ℂ) * ((n - m)! : ℂ) * √π))) ∧
      ∀ j, besselC (-(n : ℂ) - 1 / 2) (j + (n + 1)) = (-1) ^ (n + 1) * struveC (n + 1 / 2) j := by
  constructor
  · intro m hm
    have h1 : (-1 : ℂ) ^ (n - m) * (-1) ^ m = (-1) ^ n := by rw [← pow_add, Nat.sub_add_cancel hm]
    rw [besselC, show -(n : ℂ) - 1 / 2 + ((n - m : ℕ) : ℂ) + 1 = 1 / 2 - m by rw [Nat.cast_sub hm]; ring, div_eq_mul_inv, mul_inv,
      inv_Gamma_half_sub_nat, ← h1]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · intro j
    rw [besselC, struveC, show -(n : ℂ) - 1 / 2 + ((j + (n + 1) : ℕ) : ℂ) + 1 = (j : ℂ) + 3 / 2 by push_cast; ring,
      show (n : ℂ) + 1 / 2 + j + 3 / 2 = ((j + (n + 1) : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial, pow_add,
      div_eq_mul_inv, mul_inv]
    ring

/-- The finite sum of 11.4.1 (`s = 1`) and 11.4.2 (`s = −1`). -/
noncomputable def struveFin (s : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), s ^ m * ((2 * m)! : ℂ) * 2 ^ (-2 * (m : ℤ)) / ((m ! : ℂ) * ((n - m)! : ℂ)) * (1 / 2 * z) ^ ((n : ℤ) - 2 * m)

theorem half_cpow_neg_half_odd (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2) = √π * (2 / (π * z)) ^ (1 / 2 : ℂ) * ((1 / 2 * z) ^ n)⁻¹ := by
  have hz0 := slitPlane_ne_zero hz
  have hq := half_mul_ne_zero hz0
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have h1 : (1 / 2 * z) ^ (-(1 / 2 : ℂ)) = √π * (2 / (π * z)) ^ (1 / 2 : ℂ) := by
    have h2 : 2 / (π * z) = (((√π)⁻¹ ^ 2 : ℝ) : ℂ) * (1 / 2 * z)⁻¹ := by
      push_cast; rw [inv_pow, sq, hππ]; field_simp
    have hs : 1 / 2 * z ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hz ⊢
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, im_ofReal_mul]
      exact hz.imp (fun h => by positivity) fun h => mul_ne_zero (by norm_num) h
    have h3 : (((√π)⁻¹ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√π : ℂ)⁻¹ := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity), ofReal_inv]
    rw [h2, ofReal_pos_mul_cpow (by positivity), h3, inv_cpow _ _ (mem_slitPlane_iff_arg.1 hs).1, cpow_neg, mul_inv_cancel_left₀ hπ]
  rw [sub_eq_add_neg, cpow_add _ _ hq, h1, cpow_neg, cpow_natCast]; ring

/-- The first `n + 1` terms of `J_{−n−½}` (`s = 1`) or `I_{−n−½}` (`s = −1`). -/
theorem sum_besselC_neg_half_odd (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (s : ℂ) (hs : s * s = 1) :
    (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2) * ∑ k ∈ Finset.range (n + 1), besselC (-(n : ℂ) - 1 / 2) k * (s * (1 / 4 * z ^ 2)) ^ k =
      (-s) ^ n * ((2 / (π * z)) ^ (1 / 2 : ℂ) * struveFin s n z) := by
  have hq := half_mul_ne_zero (slitPlane_ne_zero hz)
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  rw [half_cpow_neg_half_odd n hz, ← Finset.sum_range_reflect, struveFin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have e1 : (1 / 2 * z) ^ ((n : ℤ) - 2 * m) = ((1 / 2 * z) ^ n)⁻¹ * ((1 / 4 * z ^ 2) ^ (n - m)) := by
    rw [show (1 / 4 * z ^ 2) = (1 / 2 * z) ^ 2 by ring, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; rw [Nat.cast_mul, Nat.cast_sub hm']; push_cast; ring
  have e2 : s ^ (n - m) = s ^ n * s ^ m := by
    have h3 : s ^ m * s ^ m = 1 := by rw [← mul_pow, hs, one_pow]
    calc s ^ (n - m) = s ^ (n - m) * (s ^ m * s ^ m) := by rw [h3, mul_one]
      _ = s ^ n * s ^ m := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm']
  have e3 : (2 : ℂ) ^ (-2 * (m : ℤ)) = (4 ^ m)⁻¹ := by
    rw [neg_mul, zpow_neg, zpow_mul]; norm_num
  rw [show n + 1 - 1 - m = n - m by omega, (besselC_neg_half_odd n).1 m hm', e1, e3, mul_pow s, e2, neg_pow s]
  generalize (2 / (π * z)) ^ (1 / 2 : ℂ) = p
  field_simp

theorem struve_half_odd_aux (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (s : ℂ) (hs : s * s = 1) :
    (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2) * pseries (besselC (-(n : ℂ) - 1 / 2)) (s * (1 / 4 * z ^ 2)) =
      (-s) ^ n * ((2 / (π * z)) ^ (1 / 2 : ℂ) * struveFin s n z) +
        (-s) ^ (n + 1) * ((1 / 2 * z) ^ ((n : ℂ) + 1 / 2 + 1) * pseries (struveC (n + 1 / 2)) (s * (1 / 4 * z ^ 2))) := by
  have hq := half_mul_ne_zero (slitPlane_ne_zero hz)
  have hsum := (besselC_entire (-(n : ℂ) - 1 / 2)).summable (s * (1 / 4 * z ^ 2))
  rw [← sum_besselC_neg_half_odd n hz s hs, pseries, ← hsum.sum_add_tsum_nat_add (n + 1), mul_add]
  congr 1
  have e : (1 / 2 * z) ^ ((n : ℂ) + 1 / 2 + 1) = (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2) * (1 / 4 * z ^ 2) ^ (n + 1) := by
    rw [show (1 / 4 * z ^ 2) ^ (n + 1) = (1 / 2 * z) ^ (2 * (n + 1)) by rw [pow_mul]; congr 1; ring, ← cpow_natCast, ← cpow_add _ _ hq]
    congr 1; push_cast; ring
  have e2 : ∀ j, besselC (-(n : ℂ) - 1 / 2) (j + (n + 1)) * (s * (1 / 4 * z ^ 2)) ^ (j + (n + 1)) =
      (-1) ^ (n + 1) * (s * (1 / 4 * z ^ 2)) ^ (n + 1) * (struveC (n + 1 / 2) j * (s * (1 / 4 * z ^ 2)) ^ j) := fun j => by
    rw [(besselC_neg_half_odd n).2, pow_add (s * (1 / 4 * z ^ 2))]; ring
  rw [tsum_congr e2, tsum_mul_left, e, neg_pow s, mul_pow s]
  simp only [pseries]; ring

/-- **DLMF 11.4.1**: `𝐊_{n+½}(z) = (2/(πz))^½ ∑_{m≤n} (2m)!2^{−2m}/(m!(n−m)!) (½z)^{n−2m}`. -/
theorem dlmf_11_4_1 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveK (n + 1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) *
      ∑ m ∈ Finset.range (n + 1), ((2 * m)! : ℂ) * 2 ^ (-2 * (m : ℤ)) / ((m ! : ℂ) * ((n - m)! : ℂ)) * (1 / 2 * z) ^ ((n : ℤ) - 2 * m) := by
  have h := struve_half_odd_aux n hz 1 (by norm_num)
  have hY : besselY (n + 1 / 2) z = (-1) ^ (n + 1) * besselJ (-(n : ℂ) - 1 / 2) z := by
    obtain ⟨hs, hc⟩ := sin_nat_half n
    rw [dlmf_10_2_3 (nat_half_not_int n), hs, hc, show -((n : ℂ) + 1 / 2) = -(n : ℂ) - 1 / 2 by ring, pow_succ]
    have h1 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    have h2 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize besselJ (-(n : ℂ) - 1 / 2) z = J
    generalize (-1 : ℂ) ^ n = e at *
    field_simp
    linear_combination J * h1
  have hJ : besselJ (-(n : ℂ) - 1 / 2) z = (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2) * pseries (besselC (-(n : ℂ) - 1 / 2)) (1 / 4 * z ^ 2) :=
    besselJ_eq_mul_besselE _ _
  have hf : struveFin 1 n z = ∑ m ∈ Finset.range (n + 1),
      ((2 * m)! : ℂ) * 2 ^ (-2 * (m : ℤ)) / ((m ! : ℂ) * ((n - m)! : ℂ)) * (1 / 2 * z) ^ ((n : ℤ) - 2 * m) := by
    simp only [struveFin, one_pow, one_mul]
  rw [one_mul, ← hJ] at h
  have h1 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [pow_succ (-1 : ℂ) n] at h
  rw [struveK, hY, h, struveH_eq, qser, ← hf, pow_succ (-1 : ℂ) n]
  generalize (-1 : ℂ) ^ n = e at *
  generalize (2 / (π * z)) ^ (1 / 2 : ℂ) * struveFin 1 n z = F
  generalize (1 / 2 * z) ^ ((n : ℂ) + 1 / 2 + 1) * pseries (struveC (n + 1 / 2)) (1 / 4 * z ^ 2) = H
  linear_combination (F - H) * h1

/-- **DLMF 11.4.2**: `𝐋_{n+½}(z) = I_{−n−½}(z) − (2/(πz))^½ ∑_{m≤n} (−1)^m(2m)!2^{−2m}/(m!(n−m)!) (½z)^{n−2m}`. -/
theorem dlmf_11_4_2 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (n + 1 / 2) z = besselI (-(n : ℂ) - 1 / 2) z - (2 / (π * z)) ^ (1 / 2 : ℂ) * ∑ m ∈ Finset.range (n + 1),
      (-1) ^ m * ((2 * m)! : ℂ) * 2 ^ (-2 * (m : ℤ)) / ((m ! : ℂ) * ((n - m)! : ℂ)) * (1 / 2 * z) ^ ((n : ℤ) - 2 * m) := by
  have h := struve_half_odd_aux n hz (-1) (by norm_num)
  have hI : besselI (-(n : ℂ) - 1 / 2) z =
      (1 / 2 * z) ^ (-(n : ℂ) - 1 / 2) * pseries (besselC (-(n : ℂ) - 1 / 2)) (-1 * (1 / 4 * z ^ 2)) := by
    rw [besselI_eq_mul_besselE, show -1 * (1 / 4 * z ^ 2) = 1 / 4 * (I * z) ^ 2 by rw [mul_pow, I_sq]; ring]; rfl
  rw [← hI, neg_neg, one_pow, one_pow, one_mul, one_mul] at h
  rw [struveL_eq, h, show -(1 / 4 * z ^ 2) = -1 * (1 / 4 * z ^ 2) by ring]
  simp only [struveFin]; ring

/-- **DLMF 11.4.3, 11.4.4**: `𝐇_{−n−½}(z) = (−1)ⁿJ_{n+½}(z)`, `𝐋_{−n−½}(z) = I_{n+½}(z)`. -/
theorem dlmf_11_4_3 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    struveH (-(n : ℂ) - 1 / 2) z = (-1) ^ n * besselJ (n + 1 / 2) z ∧ struveL (-(n : ℂ) - 1 / 2) z = besselI (n + 1 / 2) z :=
  struve_neg_half_odd n hz

/-! ### (v) Recurrence relations and derivatives -/

/-- `(½z)^{ν−1}/(√πΓ(ν+½)) = (2ν+1)/z · (½z)^ν/(√πΓ(ν+3/2))`. -/
theorem struveRhs_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (1 / 2 * z) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) = (2 * ν + 1) / z * ((1 / 2 * z) ^ ν / (√π * Gamma (ν + 3 / 2))) := by
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 1 / 2)
  rw [show ν + 1 / 2 + 1 = ν + 3 / 2 by ring] at h
  have e : (1 / 2 * z) ^ ν = (1 / 2 * z) ^ (ν - 1) * (1 / 2 * z) := by rw [← half_cpow_add_one hz, sub_add_cancel]
  rw [div_eq_mul_inv, div_eq_mul_inv _ (_ * _), mul_inv, mul_inv, h, e]
  generalize (Gamma (ν + 3 / 2))⁻¹ = g
  field_simp

/-- **DLMF 11.4.24**: `𝐇_{ν−1}(z) − 𝐇_{ν+1}(z) = 2𝐇_ν′(z) − (½z)^ν/(√πΓ(ν+3/2))`; the derivative exists. -/
theorem dlmf_11_4_24 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ (struveH ν) z ∧
    struveH (ν - 1) z - struveH (ν + 1) z = 2 * deriv (struveH ν) z - (1 / 2 * z) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have h1 := hasDerivAt_struveH_sub ν hz
  have h2 := hasDerivAt_struveH_pred (ν + 1) hz
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 / 2 = ν + 3 / 2 by ring] at h2
  have h3 := h1.unique h2
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.deriv]; linear_combination -h3

/-- **DLMF 11.4.23**: `𝐇_{ν−1}(z) + 𝐇_{ν+1}(z) = (2ν/z)𝐇_ν(z) + (½z)^ν/(√πΓ(ν+3/2))`. -/
theorem dlmf_11_4_23 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (ν - 1) z + struveH (ν + 1) z = 2 * ν / z * struveH ν z + (1 / 2 * z) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have h1 := hasDerivAt_struveH_sub ν hz
  have h2 := hasDerivAt_struveH_pred (ν + 1) hz
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 / 2 = ν + 3 / 2 by ring] at h2
  linear_combination h1.unique h2

/-- **DLMF 11.4.25**: `𝐋_{ν−1}(z) − 𝐋_{ν+1}(z) = (2ν/z)𝐋_ν(z) + (½z)^ν/(√πΓ(ν+3/2))`. -/
theorem dlmf_11_4_25 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (ν - 1) z - struveL (ν + 1) z = 2 * ν / z * struveL ν z + (1 / 2 * z) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have h1 := hasDerivAt_struveL_sub ν hz
  have h2 := hasDerivAt_struveL_pred (ν + 1) hz
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 / 2 = ν + 3 / 2 by ring] at h2
  linear_combination h1.unique h2

/-- **DLMF 11.4.26**: `𝐋_{ν−1}(z) + 𝐋_{ν+1}(z) = 2𝐋_ν′(z) − (½z)^ν/(√πΓ(ν+3/2))`; the derivative exists. -/
theorem dlmf_11_4_26 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ (struveL ν) z ∧
    struveL (ν - 1) z + struveL (ν + 1) z = 2 * deriv (struveL ν) z - (1 / 2 * z) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have h1 := hasDerivAt_struveL_sub ν hz
  have h3 := dlmf_11_4_25 ν hz
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.deriv]; linear_combination -h3

theorem hasDerivAt_cpow_slit (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : HasDerivAt (fun z : ℂ => z ^ a) (a / z * z ^ a) z := by
  have h := (hasDerivAt_id z).cpow_const (c := a) hz
  refine h.congr_deriv ?_
  simp only [id]
  rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]; ring

/-- **DLMF 11.4.27, 11.4.29**: `(z^ν𝐇_ν(z))′ = z^ν𝐇_{ν−1}(z)`, `(z^ν𝐋_ν(z))′ = z^ν𝐋_{ν−1}(z)`. -/
theorem dlmf_11_4_27 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => z ^ ν * struveH ν z) (z ^ ν * struveH (ν - 1) z) z ∧
      HasDerivAt (fun z => z ^ ν * struveL ν z) (z ^ ν * struveL (ν - 1) z) z :=
  ⟨((hasDerivAt_cpow_slit ν hz).mul (hasDerivAt_struveH_sub ν hz)).congr_deriv (by ring),
    ((hasDerivAt_cpow_slit ν hz).mul (hasDerivAt_struveL_sub ν hz)).congr_deriv (by ring)⟩

/-- **DLMF 11.4.28, 11.4.30**: `(z^{−ν}𝐇_ν(z))′ = 2^{−ν}/(√πΓ(ν+3/2)) − z^{−ν}𝐇_{ν+1}(z)`,
`(z^{−ν}𝐋_ν(z))′ = 2^{−ν}/(√πΓ(ν+3/2)) + z^{−ν}𝐋_{ν+1}(z)`. -/
theorem dlmf_11_4_28 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => z ^ (-ν) * struveH ν z) (2 ^ (-ν) / (√π * Gamma (ν + 3 / 2)) - z ^ (-ν) * struveH (ν + 1) z) z ∧
      HasDerivAt (fun z => z ^ (-ν) * struveL ν z) (2 ^ (-ν) / (√π * Gamma (ν + 3 / 2)) + z ^ (-ν) * struveL (ν + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have e : z ^ (-ν) * (1 / 2 * z) ^ ν = 2 ^ (-ν) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), mul_left_comm, ← cpow_add _ _ hz0,
      neg_add_cancel, cpow_zero, mul_one, show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg]
  have h1 := dlmf_11_4_23 ν hz
  have h2 := dlmf_11_4_25 ν hz
  rw [div_eq_mul_inv ((1 / 2 * z) ^ ν)] at h1 h2
  rw [div_eq_mul_inv (2 ^ (-ν)), ← e]
  exact ⟨((hasDerivAt_cpow_slit (-ν) hz).mul (hasDerivAt_struveH_sub ν hz)).congr_deriv (by linear_combination z ^ (-ν) * h1),
    ((hasDerivAt_cpow_slit (-ν) hz).mul (hasDerivAt_struveL_sub ν hz)).congr_deriv (by linear_combination z ^ (-ν) * h2)⟩

/-- **DLMF 11.4.31**: `ℋ_{ν−m}(z) = z^{m−ν}((1/z)d/dz)^m(z^νℋ_ν(z))`, `ℋ = 𝐇` or `𝐋`; also for `m = 0`. -/
theorem dlmf_11_4_31 (ν : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (ν - m) z = z ^ (m - ν) * zdOp^[m] (fun z => z ^ ν * struveH ν z) z ∧
      struveL (ν - m) z = z ^ (m - ν) * zdOp^[m] (fun z => z ^ ν * struveL ν z) z := by
  have key : ∀ F : ℂ → ℂ → ℂ, (∀ μ, ∀ z ∈ slitPlane, HasDerivAt (F μ) (F (μ - 1) z - μ / z * F μ z) z) →
      F (ν - m) z = z ^ (m - ν) * zdOp^[m] (fun z => z ^ ν * F ν z) z := fun F hF => by
    have h := iterate_zdOp_of_eq (g := fun k => zdOp^[k] (fun z => z ^ ν * F ν z)) (h := fun k z => z ^ (ν - k) * F (ν - k) z)
      (fun z _ => by simp) (fun k z hz => ?_) (fun k => Function.iterate_succ_apply' _ _ _) m z hz
    · rw [h, ← mul_assoc, ← cpow_add _ _ (slitPlane_ne_zero hz), show (m : ℂ) - ν + (ν - m) = 0 by ring, cpow_zero, one_mul]
    · refine ((hasDerivAt_cpow_slit (ν - k) hz).mul (hF (ν - k) z hz)).congr_deriv ?_
      have hz0 := slitPlane_ne_zero hz
      rw [show ν - ((k + 1 : ℕ) : ℂ) = ν - k - 1 by push_cast; ring, cpow_sub _ 1 hz0, cpow_one]
      field_simp; ring
  exact ⟨key struveH fun μ z hz => (hasDerivAt_struveH_sub μ hz).congr_deriv (by ring),
    key struveL fun μ z hz => (hasDerivAt_struveL_sub μ hz).congr_deriv (by ring)⟩

/-- A derivative relation between continuous functions on `ℂ`, one of them entire, extends from the cut plane to `ℂ`. -/
theorem hasDerivAt_of_slitPlane {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Continuous g)
    (h : ∀ z ∈ slitPlane, HasDerivAt f (g z) z) (z : ℂ) : HasDerivAt f (g z) z := by
  have hd : Dense slitPlane := by
    have h1 : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    intro w
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => w + (if 0 ≤ w.im then 1 else -1) * (1 / ((n : ℝ) + 1) : ℝ) * I, fun n => ?_, ?_⟩
    · have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      refine mem_slitPlane_iff.2 (Or.inr ?_)
      split_ifs with h0 <;> simp only [add_im, mul_im, mul_re, neg_im, neg_re, one_re, one_im, ofReal_re, ofReal_im, I_re, I_im] <;>
        ring_nf <;> ring_nf at hn <;> [linarith; (push Not at h0; linarith)] 
    · have h2 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def] using this
      simpa using ((h2.const_mul (if 0 ≤ w.im then (1 : ℂ) else -1)).mul_const I).const_add w
  have hc : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
  have he : deriv f = g := hc.ext_on hd hg fun w hw => (h w hw).deriv
  rw [← he]; exact (hf z).hasDerivAt

theorem differentiable_struve_nat (n : ℕ) : Differentiable ℂ (struveH n) ∧ Differentiable ℂ (struveL n) := by
  have hc := differentiable_pseries_struveC_z n
  constructor
  · rw [show struveH n = fun z => (1 / 2 * z) ^ (n + 1) * pseries (struveC n) (1 / 4 * z ^ 2) from funext fun z => (struveH_nat_eq n z).1]
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => (1 / 2 * z) ^ (n + 1)).mul (hc.comp (by fun_prop))
  · rw [show struveL n = fun z => (1 / 2 * z) ^ (n + 1) * pseries (struveC n) (-(1 / 4 * z ^ 2)) from funext fun z => (struveH_nat_eq n z).2]
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => (1 / 2 * z) ^ (n + 1)).mul (hc.comp (by fun_prop))

/-- `1/(√πΓ(3/2)) = 2/π`. -/
theorem inv_sqrt_pi_Gamma_three_halves : 1 / ((√π : ℂ) * Gamma (3 / 2)) = 2 / π := by
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  rw [Gamma_three_halves, ← hππ]; field_simp

/-- **DLMF 11.4.32**, for every `z ∈ ℂ`: `𝐇₀′(z) = 2/π − 𝐇₁(z)`, `(z𝐇₁(z))′ = z𝐇₀(z)`. -/
theorem dlmf_11_4_32 (z : ℂ) :
    HasDerivAt (struveH 0) (2 / π - struveH 1 z) z ∧ HasDerivAt (fun z => z * struveH 1 z) (z * struveH 0 z) z := by
  have d0 := (differentiable_struve_nat 0).1
  have d1 := (differentiable_struve_nat 1).1
  rw [Nat.cast_zero] at d0
  rw [Nat.cast_one] at d1
  constructor
  · refine hasDerivAt_of_slitPlane d0 (continuous_const.sub d1.continuous) (fun z hz => ?_) z
    have h := (dlmf_11_4_28 0 hz).1
    simp only [neg_zero, cpow_zero, one_mul, zero_add] at h
    rwa [inv_sqrt_pi_Gamma_three_halves] at h
  · refine hasDerivAt_of_slitPlane (f := fun z => z * struveH 1 z) (g := fun z => z * struveH 0 z) (differentiable_id.mul d1) (continuous_id.mul d0.continuous) (fun z hz => ?_) z
    have h := (dlmf_11_4_27 1 hz).1
    simpa only [cpow_one, sub_self] using h

/-- **DLMF 11.4.33**, for every `z ∈ ℂ`: `𝐋₀′(z) = 2/π + 𝐋₁(z)`, `(z𝐋₁(z))′ = z𝐋₀(z)`. -/
theorem dlmf_11_4_33 (z : ℂ) :
    HasDerivAt (struveL 0) (2 / π + struveL 1 z) z ∧ HasDerivAt (fun z => z * struveL 1 z) (z * struveL 0 z) z := by
  have d0 := (differentiable_struve_nat 0).2
  have d1 := (differentiable_struve_nat 1).2
  rw [Nat.cast_zero] at d0
  rw [Nat.cast_one] at d1
  constructor
  · refine hasDerivAt_of_slitPlane d0 (continuous_const.add d1.continuous) (fun z hz => ?_) z
    have h := (dlmf_11_4_28 0 hz).2
    simp only [neg_zero, cpow_zero, one_mul, zero_add] at h
    rwa [inv_sqrt_pi_Gamma_three_halves] at h
  · refine hasDerivAt_of_slitPlane (f := fun z => z * struveL 1 z) (g := fun z => z * struveL 0 z) (differentiable_id.mul d1) (continuous_id.mul d0.continuous) (fun z hz => ?_) z
    have h := (dlmf_11_4_27 1 hz).2
    simpa only [cpow_one, sub_self] using h

/-! ### (i) The explicit cases -/

/-- **DLMF 11.4.5, 11.4.7**: `𝐇_½(z) = (2/(πz))^½(1 − cos z)`, `𝐋_½(z) = (2/(πz))^½(cosh z − 1)`. -/
theorem dlmf_11_4_5 {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (1 - cos z) ∧ struveL (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (cosh z - 1) := by
  have h1 := dlmf_11_4_1 0 hz
  have h2 := dlmf_11_4_2 0 hz
  have hY := (dlmf_10_16_1 hz).2.2
  have hI := (dlmf_10_39_1 hz).2
  simp only [zero_add, Finset.sum_range_one, struveK, CharP.cast_eq_zero, neg_zero, zero_sub, mul_zero, Nat.factorial_zero,
    Nat.cast_one, zpow_zero, pow_zero, Nat.sub_zero, mul_one, div_one] at h1 h2
  rw [show (-(1 / 2) : ℂ) = -1 / 2 by ring, hI] at h2
  exact ⟨by linear_combination h1 - hY, by rw [h2]; ring⟩

/-- **DLMF 11.4.6, 11.4.8**: `𝐇_{−½}(z) = (2/(πz))^½ sin z`, `𝐋_{−½}(z) = (2/(πz))^½ sinh z`. -/
theorem dlmf_11_4_6 {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (-1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * sin z ∧ struveL (-1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * sinh z := by
  have h := struve_neg_half_odd 0 (slitPlane_ne_zero hz)
  simp only [Nat.cast_zero, neg_zero, zero_sub, pow_zero, one_mul, zero_add] at h
  rw [show (-(1 / 2) : ℂ) = -1 / 2 by ring] at h
  have h1 := (dlmf_10_16_1 hz).1
  exact ⟨h.1.trans (h1.1.trans h1.2), h.2.trans (dlmf_10_39_1 hz).1⟩

/-- `(z/(2π))^½ = ½z(2/(πz))^½`. -/
theorem div_two_pi_cpow_half {z : ℂ} (hz : z ∈ slitPlane) : (z / (2 * π)) ^ (1 / 2 : ℂ) = 1 / 2 * z * (2 / (π * z)) ^ (1 / 2 : ℂ) := by
  have hz0 := slitPlane_ne_zero hz
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hππ : (√π : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have h := half_cpow_neg_half_odd 0 hz
  simp only [Nat.cast_zero, neg_zero, zero_sub, pow_zero, inv_one, mul_one] at h
  have h3 : (((√π)⁻¹ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (√π : ℂ)⁻¹ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity), ofReal_inv]
  have e : (1 / 2 * z) ^ (1 / 2 : ℂ) = (1 / 2 * z) ^ (-(1 / 2) : ℂ) * (1 / 2 * z) := by
    rw [← half_cpow_add_one hz0]; congr 1; norm_num
  rw [show z / (2 * π) = (((√π)⁻¹ ^ 2 : ℝ) : ℂ) * (1 / 2 * z) by push_cast; rw [inv_pow, sq, hππ]; field_simp,
    ofReal_pos_mul_cpow (by positivity), h3, e, h]
  field_simp

theorem half_cpow_half_div {z : ℂ} (hz : z ∈ slitPlane) :
    (1 / 2 * z) ^ (1 / 2 : ℂ) / √π = 1 / 2 * z * (2 / (π * z)) ^ (1 / 2 : ℂ) ∧
      (1 / 2 * z) ^ (-1 / 2 : ℂ) / √π = (2 / (π * z)) ^ (1 / 2 : ℂ) := by
  have hz0 := slitPlane_ne_zero hz
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have h := half_cpow_neg_half_odd 0 hz
  simp only [Nat.cast_zero, neg_zero, zero_sub, pow_zero, inv_one, mul_one] at h
  have e : (1 / 2 * z) ^ (1 / 2 : ℂ) = (1 / 2 * z) ^ (-(1 / 2) : ℂ) * (1 / 2 * z) := by
    rw [← half_cpow_add_one hz0]; congr 1; norm_num
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, e, h]
  constructor <;> field_simp

/-- **DLMF 11.4.9, 11.4.11**: `𝐇_{3/2}(z) = (z/(2π))^½(1 + 2/z²) − (2/(πz))^½(sin z + cos z/z)`,
`𝐋_{3/2}(z) = −(z/(2π))^½(1 − 2/z²) + (2/(πz))^½(sinh z − cosh z/z)`. -/
theorem dlmf_11_4_9 {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (3 / 2) z = (z / (2 * π)) ^ (1 / 2 : ℂ) * (1 + 2 / z ^ 2) - (2 / (π * z)) ^ (1 / 2 : ℂ) * (sin z + cos z / z) ∧
      struveL (3 / 2) z = -(z / (2 * π)) ^ (1 / 2 : ℂ) * (1 - 2 / z ^ 2) + (2 / (π * z)) ^ (1 / 2 : ℂ) * (sinh z - cosh z / z) := by
  have hz0 := slitPlane_ne_zero hz
  have g2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one, mul_one]
  have hH := dlmf_11_4_23 (1 / 2) hz
  have hL := dlmf_11_4_25 (1 / 2) hz
  rw [show (1 / 2 - 1 : ℂ) = -1 / 2 by norm_num, show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num, show (1 / 2 + 3 / 2 : ℂ) = 2 by norm_num, g2,
    mul_one, (half_cpow_half_div hz).1] at hH hL
  rw [(dlmf_11_4_5 hz).1, (dlmf_11_4_6 hz).1] at hH
  rw [(dlmf_11_4_5 hz).2, (dlmf_11_4_6 hz).2] at hL
  rw [div_two_pi_cpow_half hz]
  generalize (2 / (π * z)) ^ (1 / 2 : ℂ) = p at *
  constructor
  · rw [eq_sub_of_add_eq' hH]; field_simp; ring
  · rw [show struveL (3 / 2) z = p * sinh z - (2 * (1 / 2) / z * (p * (cosh z - 1)) + 1 / 2 * z * p) by linear_combination -hL]
    field_simp; ring

/-- **DLMF 11.4.10, 11.4.12**: `𝐇_{−3/2}(z) = (2/(πz))^½(cos z − sin z/z)`, `𝐋_{−3/2}(z) = (2/(πz))^½(cosh z − sinh z/z)`. -/
theorem dlmf_11_4_10 {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (-3 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (cos z - sin z / z) ∧
      struveL (-3 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (cosh z - sinh z / z) := by
  have hz0 := slitPlane_ne_zero hz
  have hH := dlmf_11_4_23 (-1 / 2) hz
  have hL := dlmf_11_4_25 (-1 / 2) hz
  rw [show (-1 / 2 - 1 : ℂ) = -3 / 2 by norm_num, show (-1 / 2 + 1 : ℂ) = 1 / 2 by norm_num, show (-1 / 2 + 3 / 2 : ℂ) = 1 by norm_num,
    Complex.Gamma_one, mul_one, (half_cpow_half_div hz).2] at hH hL
  rw [(dlmf_11_4_5 hz).1, (dlmf_11_4_6 hz).1] at hH
  rw [(dlmf_11_4_5 hz).2, (dlmf_11_4_6 hz).2] at hL
  generalize (2 / (π * z)) ^ (1 / 2 : ℂ) = p at *
  constructor
  · rw [eq_sub_of_add_eq hH]; field_simp; ring
  · rw [sub_eq_iff_eq_add.1 hL]; field_simp; ring

/-! ### (iii) Analytic continuation -/

/-- **DLMF 11.4.16, 11.4.17**: `𝐇_ν(ze^{mπi}) = e^{mπi(ν+1)}𝐇_ν(z)`, `𝐋_ν(ze^{mπi}) = e^{mπi(ν+1)}𝐋_ν(z)`, `z = e^w`. -/
theorem dlmf_11_4_16 (ν w : ℂ) (m : ℤ) :
    struveHL ν (w + m * π * I) = cexp (m * π * I * (ν + 1)) * struveHL ν w ∧
      struveLL ν (w + m * π * I) = cexp (m * π * I * (ν + 1)) * struveLL ν w := by
  have h1 : cexp (w + m * π * I) ^ 2 = cexp w ^ 2 := by
    have h : cexp (m * π * I) ^ 2 = 1 := by
      rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (m * π * I) = m * (2 * π * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [Complex.exp_add, mul_pow, h, mul_one]
  have h2 : cexp ((ν + 1) * (w + m * π * I - Real.log 2)) = cexp (m * π * I * (ν + 1)) * cexp ((ν + 1) * (w - Real.log 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [struveHL, struveLL, h1, h2]
  exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

/-! ### (ii) Inequalities -/

/-- **DLMF 11.4.13**: `𝐇_ν(x) ≥ 0`, `x > 0`, `ν ≥ ½`. -/
theorem dlmf_11_4_13 {ν : ℝ} (hν : 1 / 2 ≤ ν) {x : ℝ} (hx : 0 < x) : 0 ≤ struveHr ν x := by
  rcases hν.eq_or_lt with rfl | h
  · exact (struveH_half_ofReal hx).2
  · exact (struveHr_pos h hx).le

/-- `ϑ` of 11.4.14, a function of `u = ¼z²`. -/
noncomputable def struveTheta (ν u : ℂ) : ℂ := √π * Gamma (ν + 3 / 2) / 2 * pseries (struveC ν) u - 1

/-- **DLMF 11.4.14**: `𝐇_ν(z) = 2(½z)^{ν+1}/(√πΓ(ν+3/2)) (1 + ϑ)`, `ν ≠ −3/2, −5/2, …`; `ϑ` is `struveTheta ν (¼z²)`. -/
theorem dlmf_11_4_14 {ν : ℂ} (hν : ∀ j : ℕ, ν + 3 / 2 ≠ -j) (z : ℂ) :
    struveH ν z = 2 * (1 / 2 * z) ^ (ν + 1) / (√π * Gamma (ν + 3 / 2)) * (1 + struveTheta ν (1 / 4 * z ^ 2)) := by
  have hG := Complex.Gamma_ne_zero hν
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  rw [struveH_eq, qser, struveTheta]
  generalize Gamma (ν + 3 / 2) = G at *
  field_simp; ring

/-- `½√πΓ(ν+3/2)·c_k(ν)` is at most `(2/3)(1/m)^k/k!` in absolute value for `k ≥ 1`. -/
theorem norm_struveC_normalized_le {ν : ℂ} (hν : ∀ j : ℕ, ν + 3 / 2 ≠ -j) {m : ℝ} (hm : 0 < m) (hmin : ∀ j : ℕ, m ≤ ‖ν + 3 / 2 + j‖) (k : ℕ) :
    ‖√π * Gamma (ν + 3 / 2) / 2 * struveC ν (k + 1)‖ ≤ 2 / 3 * ((m⁻¹) ^ (k + 1) / ((k + 1)! : ℝ)) := by
  have hG := Complex.Gamma_ne_zero hν
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have step : ∀ k : ℕ, struveC ν (k + 1) = -struveC ν k * (((k : ℂ) + 3 / 2) * (ν + 3 / 2 + k))⁻¹ := fun k => by
    have n1 : (k : ℂ) + 3 / 2 ≠ 0 := by
      rw [show (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_ne_zero.2 (by positivity)
    have n2 : ν + 3 / 2 + k ≠ 0 := fun h => hν k (by linear_combination h)
    have e1 := inv_Gamma_eq_mul_inv_Gamma_add_one ((k : ℂ) + 3 / 2)
    have e2 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 3 / 2 + k)
    rw [struveC, struveC, show ν + (k : ℂ) + 3 / 2 = ν + 3 / 2 + k by ring, e1, e2, pow_succ,
      show ((k + 1 : ℕ) : ℂ) + 3 / 2 = (k : ℂ) + 3 / 2 + 1 by push_cast; ring,
      show ν + ((k + 1 : ℕ) : ℂ) + 3 / 2 = ν + 3 / 2 + k + 1 by push_cast; ring]
    generalize (Gamma ((k : ℂ) + 3 / 2 + 1))⁻¹ = g1
    generalize (Gamma (ν + 3 / 2 + k + 1))⁻¹ = g2
    generalize (k : ℂ) + 3 / 2 = a at *
    generalize ν + 3 / 2 + (k : ℂ) = b at *
    field_simp
  have n3 : ∀ k : ℕ, ‖(k : ℂ) + 3 / 2‖ = k + 3 / 2 := fun k => by
    rw [show (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm : ∀ k : ℕ, ‖√π * Gamma (ν + 3 / 2) / 2 * struveC ν (k + 1)‖ ≤
      ‖√π * Gamma (ν + 3 / 2) / 2 * struveC ν k‖ * (((k : ℝ) + 3 / 2)⁻¹ * m⁻¹) := fun k => by
    rw [step, show √π * Gamma (ν + 3 / 2) / 2 * (-struveC ν k * (((k : ℂ) + 3 / 2) * (ν + 3 / 2 + k))⁻¹) =
      -(√π * Gamma (ν + 3 / 2) / 2 * struveC ν k) * (((k : ℂ) + 3 / 2) * (ν + 3 / 2 + k))⁻¹ by ring, norm_mul, norm_neg, norm_inv,
      norm_mul ((k : ℂ) + 3 / 2), n3, mul_inv]
    gcongr
    exact hmin k
  have h0 : ‖√π * Gamma (ν + 3 / 2) / 2 * struveC ν 0‖ = 1 := by
    have h1 := struveC_zero ν
    rw [show √π * Gamma (ν + 3 / 2) / 2 * struveC ν 0 = √π * Gamma (ν + 3 / 2) * (1 / 2 * struveC ν 0) by ring, h1,
      mul_one_div_cancel (mul_ne_zero hπ hG), norm_one]
  induction k with
  | zero =>
    refine (hnorm 0).trans (le_of_eq ?_)
    rw [h0]; simp
  | succ k ih =>
    refine (hnorm (k + 1)).trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_)
    have h2 : (((k + 1 : ℕ) : ℝ) + 3 / 2)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by gcongr; norm_num
    calc 2 / 3 * (m⁻¹ ^ (k + 1) / ((k + 1)! : ℝ)) * ((((k + 1 : ℕ) : ℝ) + 3 / 2)⁻¹ * m⁻¹)
        ≤ 2 / 3 * (m⁻¹ ^ (k + 1) / ((k + 1)! : ℝ)) * ((((k + 1 : ℕ) : ℝ) + 1)⁻¹ * m⁻¹) := by gcongr
      _ = 2 / 3 * (m⁻¹ ^ (k + 1 + 1) / ((k + 1 + 1)! : ℝ)) := by
        rw [Nat.factorial_succ (k + 1), pow_succ m⁻¹ (k + 1)]; push_cast; field_simp

/-- 11.4.15 with any `m > 0` not above any `|ν + 3/2 + j|`. -/
theorem norm_struveTheta_lt {ν : ℂ} {m : ℝ} (hm : 0 < m) (hmin : ∀ j : ℕ, m ≤ ‖ν + 3 / 2 + j‖) {u : ℂ} (hu : u ≠ 0) :
    ‖struveTheta ν u‖ < 2 / 3 * (Real.exp (‖u‖ / m) - 1) := by
  have hν : ∀ j : ℕ, ν + 3 / 2 ≠ -j := fun j h => by
    have h1 := hmin j
    rw [h, neg_add_cancel, norm_zero] at h1; linarith
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hG := Complex.Gamma_ne_zero hν
  have hu' := norm_pos_iff.2 hu
  set c : ℂ := √π * Gamma (ν + 3 / 2) / 2 with hc
  set x : ℝ := ‖u‖ / m with hx
  have hx0 : 0 < x := div_pos hu' hm
  have hsum := (struveC_entire ν).summable u
  have h0 : c * struveC ν 0 = 1 := by
    rw [hc, show √π * Gamma (ν + 3 / 2) / 2 * struveC ν 0 = √π * Gamma (ν + 3 / 2) * (1 / 2 * struveC ν 0) by ring, struveC_zero,
      mul_one_div_cancel (mul_ne_zero hπ hG)]
  have e1 : struveTheta ν u = ∑' k : ℕ, c * struveC ν (k + 1) * u ^ (k + 1) := by
    rw [struveTheta, pseries, hsum.tsum_eq_zero_add, mul_add, pow_zero, mul_one, ← hc, h0, add_sub_cancel_left, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  have hexp : HasSum (fun k : ℕ => 2 / 3 * (x ^ (k + 1) / ((k + 1)! : ℝ))) (2 / 3 * (Real.exp x - 1)) := by
    have h1 : HasSum (fun k : ℕ => x ^ k / (k ! : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
    have h2 := ((hasSum_nat_add_iff' 1).2 h1).mul_left (2 / 3)
    simpa using h2
  have hb : ∀ k : ℕ, ‖c * struveC ν (k + 1) * u ^ (k + 1)‖ ≤ 2 / 3 * (x ^ (k + 1) / ((k + 1)! : ℝ)) := fun k => by
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (norm_struveC_normalized_le hν hm hmin k) (by positivity)).trans (le_of_eq ?_)
    rw [hx, div_eq_mul_inv ‖u‖, mul_pow]; ring
  have hns : Summable fun k : ℕ => ‖c * struveC ν (k + 1) * u ^ (k + 1)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hexp.summable
  rw [e1, ← hexp.tsum_eq]
  refine (norm_tsum_le_tsum_norm hns).trans_lt (Summable.tsum_lt_tsum (i := 1) hb ?_ hns hexp.summable)
  -- strict at `k = 1`: `1/((3/2)(5/2)) < (2/3)/2`
  have n1 : ‖c * struveC ν (0 + 1)‖ ≤ 2 / 3 * ((m⁻¹) ^ (0 + 1) / ((0 + 1)! : ℝ)) := norm_struveC_normalized_le hν hm hmin 0
  have step : c * struveC ν (1 + 1) = -(c * struveC ν (0 + 1)) * ((5 / 2 : ℂ) * (ν + 3 / 2 + 1))⁻¹ := by
    have n2 : ν + 3 / 2 + 1 ≠ 0 := fun h => hν 1 (by push_cast; linear_combination h)
    have e2 := inv_Gamma_eq_mul_inv_Gamma_add_one (5 / 2 : ℂ)
    have e3 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 3 / 2 + 1)
    rw [struveC, struveC, show ((1 + 1 : ℕ) : ℂ) + 3 / 2 = 5 / 2 + 1 by norm_num, show ((0 + 1 : ℕ) : ℂ) + 3 / 2 = 5 / 2 by norm_num,
      show ν + ((1 + 1 : ℕ) : ℂ) + 3 / 2 = ν + 3 / 2 + 1 + 1 by push_cast; ring,
      show ν + ((0 + 1 : ℕ) : ℂ) + 3 / 2 = ν + 3 / 2 + 1 by push_cast; ring, e2, e3]
    generalize (Gamma ((5 / 2 : ℂ) + 1))⁻¹ = g1
    generalize (Gamma (ν + 3 / 2 + 1 + 1))⁻¹ = g2
    generalize ν + 3 / 2 + 1 = b at *
    field_simp
    ring
  have hm1 := hmin 1
  rw [Nat.cast_one] at hm1
  have h5 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by norm_num)]
  have h6 : ‖c * struveC ν (1 + 1)‖ ≤ 2 / 3 * m⁻¹ * ((5 / 2)⁻¹ * m⁻¹) := by
    rw [step, norm_mul, norm_neg, norm_inv, norm_mul (5 / 2 : ℂ), h5, mul_inv]
    gcongr
    simpa using n1
  have h7 : 2 / 3 * (x ^ (1 + 1) / ((1 + 1)! : ℝ)) = 2 / 3 * m⁻¹ * (2⁻¹ * m⁻¹) * ‖u‖ ^ (1 + 1) := by
    rw [hx, div_eq_mul_inv ‖u‖, mul_pow, show ((1 + 1)! : ℕ) = 2 from rfl]; push_cast; ring
  rw [h7, norm_mul, norm_pow]
  refine mul_lt_mul_of_pos_right (h6.trans_lt ?_) (by positivity)
  gcongr
  norm_num

/-- **DLMF 11.4.15**: `|ϑ| < (2/3)(exp(¼|z|²/|ν₀ + 3/2|) − 1)`, `|ν₀ + 3/2|` the smallest of the numbers `|ν + 3/2|, |ν + 5/2|, |ν + 7/2|, …`,
which exists and is positive (`ν ≠ −3/2, −5/2, …`), `z ≠ 0`. -/
theorem dlmf_11_4_15 {ν : ℂ} (hν : ∀ j : ℕ, ν + 3 / 2 ≠ -j) : ∃ j₀ : ℕ, (∀ j : ℕ, ‖ν + 3 / 2 + j₀‖ ≤ ‖ν + 3 / 2 + j‖) ∧ 0 < ‖ν + 3 / 2 + j₀‖ ∧
    ∀ z : ℂ, z ≠ 0 → ‖struveTheta ν (1 / 4 * z ^ 2)‖ < 2 / 3 * (Real.exp (1 / 4 * ‖z‖ ^ 2 / ‖ν + 3 / 2 + j₀‖) - 1) := by
  have ht : Tendsto (fun j : ℕ => ‖ν + 3 / 2 + j‖) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ) - ‖ν + 3 / 2‖) (fun j => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h := norm_sub_le (ν + 3 / 2 + j) (ν + 3 / 2)
    rw [add_sub_cancel_left, norm_natCast] at h
    linarith
  obtain ⟨j₀, hj⟩ := ht.exists_forall_le
  have hpos : 0 < ‖ν + 3 / 2 + j₀‖ := norm_pos_iff.2 fun h => hν j₀ (by linear_combination h)
  refine ⟨j₀, hj, hpos, fun z hz => ?_⟩
  have h := norm_struveTheta_lt hpos hj (u := 1 / 4 * z ^ 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
  rwa [norm_mul, norm_pow, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h

/-- **Erratum to DLMF 11.4.15**: with the list as printed, `|ν + 3/2|, |ν + 5/2|, |ν + 9/2|, …` (without `|ν + 7/2|`, `j = 2`), the bound fails:
for some `z ≠ 0` and all `ν` close enough to `−7/2` from the right, where the smallest printed number is `|ν + 5/2|` (`j = 1`). -/
theorem dlmf_11_4_15_erratum : ∃ ν : ℝ, ∃ z : ℂ, z ≠ 0 ∧ (∀ j : ℕ, (ν : ℂ) + 3 / 2 ≠ -j) ∧
    (∀ j : ℕ, j ≠ 2 → ‖(ν : ℂ) + 3 / 2 + (1 : ℕ)‖ ≤ ‖(ν : ℂ) + 3 / 2 + j‖) ∧
    2 / 3 * (Real.exp (1 / 4 * ‖z‖ ^ 2 / ‖(ν : ℂ) + 3 / 2 + (1 : ℕ)‖) - 1) ≤ ‖struveTheta ν (1 / 4 * z ^ 2)‖ := by
  -- a point where `𝐇_{−7/2}` does not vanish
  obtain ⟨z, hz, hP⟩ : ∃ z : ℂ, z ≠ 0 ∧ pseries (struveC (-(3 : ℕ) - 1 / 2)) (1 / 4 * z ^ 2) ≠ 0 := by
    have hc : ContinuousAt (fun z : ℂ => pseries (besselC ((3 : ℕ) + 1 / 2)) (1 / 4 * z ^ 2)) 0 :=
      ContinuousAt.comp (g := pseries (besselC ((3 : ℕ) + 1 / 2))) (f := fun z : ℂ => 1 / 4 * z ^ 2)
        ((besselC_entire _).hasDerivAt _).continuousAt (by fun_prop)
    have h0 : pseries (besselC ((3 : ℕ) + 1 / 2)) (1 / 4 * (0 : ℂ) ^ 2) ≠ 0 := by
      have hG : Gamma (((3 : ℕ) : ℂ) + 1 / 2 + ((0 : ℕ) : ℂ) + 1) ≠ 0 := by
        refine Complex.Gamma_ne_zero_of_re_pos ?_
        norm_num
      rw [pseries, tsum_eq_single 0 fun k hk => by simp [hk]]
      simp only [besselC, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul]
      exact one_div_ne_zero hG
    have h1 := (hc.eventually_ne h0).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨z, hz1, hz2⟩ := (h1.and self_mem_nhdsWithin).exists
    refine ⟨z, hz2, ?_⟩
    rw [pseries_struveC_neg_half_odd]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hz2)))) hz1
  set u : ℂ := 1 / 4 * z ^ 2 with hu
  set B : ℝ := 2 / 3 * (Real.exp (1 / 4 * ‖z‖ ^ 2 / (1 / 2)) - 1) with hB
  by_contra hcon
  push Not at hcon
  have hπ : (√π : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 Real.pi_pos
    exact_mod_cast this.ne'
  have hv : ∀ ε : ℝ, ((-7 / 2 + ε : ℝ) : ℂ) + 3 / 2 = ((ε - 2 : ℝ) : ℂ) := fun ε => by push_cast; ring
  have hlist : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ j : ℕ, ‖((-7 / 2 + ε : ℝ) : ℂ) + 3 / 2 + j‖ = |ε - 2 + j| := fun ε _ j => by
    rw [hv, ← ofReal_natCast, ← ofReal_add, norm_real, Real.norm_eq_abs]
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖√π / 2 * pseries (struveC ((-7 / 2 + ε : ℝ) : ℂ)) u‖ ≤ (B + 1) * ‖(Gamma ((ε - 2 : ℝ) : ℂ))⁻¹‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hne : ∀ j : ℕ, ((-7 / 2 + ε : ℝ) : ℂ) + 3 / 2 ≠ -j := fun j h => by
      rw [hv, ← ofReal_natCast, ← ofReal_neg, ofReal_inj] at h
      have h1 : (1 : ℝ) < j ∧ (j : ℝ) < 2 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have h2 : 1 < j ∧ j < 2 := by exact_mod_cast h1
      omega
    have h1 : ‖((-7 / 2 + ε : ℝ) : ℂ) + 3 / 2 + (1 : ℕ)‖ = 1 - ε := by
      rw [hlist ε hε, Nat.cast_one, abs_of_neg (by linarith [hε.2])]; ring
    have h := hcon (-7 / 2 + ε) z hz hne (fun j hj => by
      rw [h1, hlist ε hε]
      rcases Nat.lt_or_gt_of_ne hj with h2 | h2
      · have h3 : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h2
        rw [abs_of_neg (by linarith [hε.2])]; linarith
      · have h3 : (3 : ℝ) ≤ j := by exact_mod_cast h2
        exact le_trans (by linarith [hε.1]) (le_abs_self _))
    rw [h1] at h
    have h4 : Real.exp (1 / 4 * ‖z‖ ^ 2 / (1 - ε)) ≤ Real.exp (1 / 4 * ‖z‖ ^ 2 / (1 / 2)) := by
      gcongr; linarith [hε.2]
    have h5 : ‖struveTheta ((-7 / 2 + ε : ℝ) : ℂ) u + 1‖ ≤ B + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; linarith
    have hG := Complex.Gamma_ne_zero hne
    rw [hv] at hG
    have e : √π / 2 * pseries (struveC ((-7 / 2 + ε : ℝ) : ℂ)) u =
        (struveTheta ((-7 / 2 + ε : ℝ) : ℂ) u + 1) * (Gamma ((ε - 2 : ℝ) : ℂ))⁻¹ := by
      rw [struveTheta, hv]; field_simp; ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  have t1 : Tendsto (fun ε : ℝ => ‖√π / 2 * pseries (struveC ((-7 / 2 + ε : ℝ) : ℂ)) u‖) (𝓝[>] 0)
      (𝓝 ‖√π / 2 * pseries (struveC (-(3 : ℕ) - 1 / 2)) u‖) := by
    have hc : Continuous fun ε : ℝ => pseries (struveC ((-7 / 2 + ε : ℝ) : ℂ)) u :=
      differentiable_pseries_struveC.continuous.comp (f := fun ε : ℝ => (((-7 / 2 + ε : ℝ) : ℂ), u)) (by fun_prop)
    have h := ((hc.const_mul (√π / 2 : ℂ)).norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show ((-7 / 2 + 0 : ℝ) : ℂ) = -(3 : ℕ) - 1 / 2 by push_cast; norm_num] at h
  have t2 : Tendsto (fun ε : ℝ => (B + 1) * ‖(Gamma ((ε - 2 : ℝ) : ℂ))⁻¹‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ => (B + 1) * ‖(Gamma ((ε - 2 : ℝ) : ℂ))⁻¹‖ :=
      continuous_const.mul (Complex.differentiable_one_div_Gamma.continuous.comp (f := fun ε : ℝ => ((ε - 2 : ℝ) : ℂ)) (by fun_prop)).norm
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show ((0 - 2 : ℝ) : ℂ) = -(2 : ℕ) by push_cast; norm_num, Complex.Gamma_neg_nat_eq_zero, inv_zero, norm_zero, mul_zero] at h
  have h6 := le_of_tendsto_of_tendsto t1 t2 hle
  exact mul_ne_zero (div_ne_zero hπ two_ne_zero) hP (norm_le_zero_iff.1 h6)

end Azurite.DLMF
