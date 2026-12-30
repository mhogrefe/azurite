/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Gegenbauer
public import Azurite.Texts.DLMF.Chapter10.Section27
public import Azurite.Texts.DLMF.Chapter10.Section34

@[expose] public section

/-!
# DLMF §10.44(i), (ii): multiplication and addition theorems for modified Bessel functions

`𝒵_ν = AI_ν + Be^{νπi}K_ν`. On the logarithmic surface `𝒵_{ν+k}(z) = e^{−(ν+k)h}𝒞_{ν+k}(ze^h)`, `h = ±½πi`,
with the constants of `𝒞` independent of `k ∈ ℤ` (`exists_modZL_eq_cylL`; 10.27.6, 10.27.8), and one of
the two signs keeps `ze^h` on the principal branch. So 10.23.1, 10.23.2, 10.23.7, and 10.23.8 give
**10.44.1**, **10.44.3**, and the analogues of Graf's and Gegenbauer's theorems that DLMF cites from
Watson. **10.44.2** is 10.23.1 at `λ = i`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `𝒵_ν` on the logarithmic surface -/

/-- `𝒵_ν = AI_ν + Be^{νπi}K_ν` in the coordinate `w = ln z`. -/
noncomputable def modZL (A B ν w : ℂ) : ℂ :=
  A * besselIL ν w + B * (cexp (ν * π * I) * besselKL ν w)

theorem modZL_log (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) : modZL A B ν (log z) = modBesselZ A B ν z := by
  rw [modZL, besselIL_log _ hz, besselKL_log _ hz, modBesselZ]

theorem modBesselZ_one_zero (ν z : ℂ) : modBesselZ 1 0 ν z = besselI ν z := by simp [modBesselZ]

theorem modBesselZ_zero_one (ν z : ℂ) : modBesselZ 0 1 ν z = cexp (ν * π * I) * besselK ν z := by
  simp [modBesselZ]

/-- `𝒵_{ν+k}(z) = e^{−(ν+k)h}𝒞_{ν+k}(ze^h)`, `h = ½πi` or `−½πi`, chosen so that `ln(ze^h) = ln z + h`
for the given `z`; the constants of `𝒞` do not depend on `k`. -/
theorem exists_modZL_eq_cylL (A B ν : ℂ) {z : ℂ} (hz : z ≠ 0) : ∃ c h A' B' : ℂ, (c = I ∨ c = -I) ∧
    cexp h = c ∧ log (c * z) = log z + h ∧ ∀ (k : ℤ) (w : ℂ),
      cylL A' B' (ν + k) (w + h) = cexp (ν * h) * c ^ k * modZL A B (ν + k) w := by
  have hc : ∀ {c h : ℂ}, cexp h = c → ∀ k : ℤ,
      cexp (ν * h) * c ^ k = cexp ((ν + k) * h) := fun {c h} e k => by
    rw [← e, ← Complex.exp_intCast_mul, ← Complex.exp_add]; congr 1; ring
  rcases le_or_gt (arg z) (π / 2) with ha | ha
  · have e0 : cexp (π / 2 * I) = I := Complex.exp_pi_div_two_mul_I
    refine ⟨I, π / 2 * I, A + B * cexp (2 * ν * π * I) * (π * I / 2),
      B * cexp (2 * ν * π * I) * (π * I / 2) * I, Or.inl rfl, e0, log_I_mul_of_arg hz ha, fun k w => ?_⟩
    rw [hc e0, modZL, cylL, (dlmf_10_27_6_L _ w).1, (dlmf_10_27_8_L _ w).1, hankelH1L]
    have e1 : cexp ((ν + k) * (π / 2 * I)) * cexp (-((ν + k) * π * I / 2)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    have e2 : cexp ((ν + k) * (π / 2 * I)) * (cexp ((ν + k) * π * I) * cexp ((ν + k) * π * I / 2)) =
        cexp (2 * ν * π * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add,
        show (ν + k) * (π / 2 * I) + ((ν + k) * π * I + (ν + k) * π * I / 2) =
          2 * ν * π * I + k * (2 * π * I) by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        mul_one]
    generalize besselJL (ν + k) (w + π / 2 * I) = J
    generalize besselYL (ν + k) (w + π / 2 * I) = Y
    linear_combination (-(A * J)) * e1 - (B * (π * I / 2) * (J + I * Y)) * e2
  · have ha' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have e0 : cexp (-(π / 2 * I)) = -I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    refine ⟨-I, -(π / 2 * I), A - B * (π * I / 2), B * (π * I / 2) * I, Or.inr rfl, e0,
      by rw [log_neg_I_mul_of_arg hz ha']; ring, fun k w => ?_⟩
    rw [hc e0, modZL, cylL, (dlmf_10_27_6_L _ w).2, (dlmf_10_27_8_L _ w).2, hankelH2L, ← sub_eq_add_neg]
    have e1 : cexp ((ν + k) * -(π / 2 * I)) * cexp ((ν + k) * π * I / 2) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    have e2 : cexp ((ν + k) * -(π / 2 * I)) * (cexp ((ν + k) * π * I) *
        cexp (-((ν + k) * π * I / 2))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    generalize besselJL (ν + k) (w - π / 2 * I) = J
    generalize besselYL (ν + k) (w - π / 2 * I) = Y
    linear_combination (-(A * J)) * e1 + (B * (π * I / 2) * (J - I * Y)) * e2

theorem sq_eq_neg_one_of {c : ℂ} (hc : c = I ∨ c = -I) : c ^ 2 = -1 := by
  rcases hc with rfl | rfl <;> simp

theorem ne_zero_of_I {c : ℂ} (hc : c = I ∨ c = -I) : c ≠ 0 := by
  rcases hc with rfl | rfl <;> simp

theorem zpow_mul_self_of {c : ℂ} (hc : c = I ∨ c = -I) (k : ℤ) : c ^ k * c ^ k = (-1) ^ k := by
  rw [← mul_zpow, ← sq, sq_eq_neg_one_of hc]

/-- `J_k(cz) = c^kI_k(z)`, `c = ±i`, `k ∈ ℤ`. -/
theorem besselJ_int_mul_of {c : ℂ} (hc : c = I ∨ c = -I) (k : ℤ) (z : ℂ) :
    besselJ k (c * z) = c ^ k * besselI k z := by
  have h : besselJ k (I * z) = I ^ k * besselI k z := by
    rw [besselI_int_eq, mul_inv_cancel_left₀ (zpow_ne_zero _ I_ne_zero)]
  rcases hc with rfl | rfl
  · exact h
  · rw [neg_mul, besselJ_int_neg, h, neg_eq_neg_one_mul I, mul_zpow, mul_assoc]

theorem besselE_mul_of {c : ℂ} (hc : c = I ∨ c = -I) (ν z : ℂ) :
    besselE ν (c * z) = besselE ν (I * z) := by
  unfold besselE
  rw [mul_pow c, mul_pow I, sq_eq_neg_one_of hc, I_sq]

theorem besselI_int_neg (k : ℤ) (z : ℂ) : besselI k (-z) = (-1) ^ k * besselI k z := by
  rw [besselI_int_eq, besselI_int_eq, mul_neg, besselJ_int_neg]; ring

/-! ### The multiplication theorem -/

theorem log_mult {z lam : ℂ} (hz : z ≠ 0) (hre : 0 < lam.re) (harg : arg z + arg lam ∈ Ioc (-π) π) :
    log (lam ^ 2) / 2 = log lam ∧ log (lam * z) = log z + log lam := by
  have hl0 : lam ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  constructor
  · rw [sq, Complex.log_mul hl0 hl0 ⟨by linarith, by linarith⟩]; ring
  · rw [Complex.log_mul hl0 hz (by rwa [add_comm]), add_comm]

/-- **DLMF 10.44.1**, upper signs (`|λ² − 1| < 1`): `𝒵_ν(λz) = λ^ν∑ (λ²−1)^k(½z)^k/k!·𝒵_{ν+k}(z)`, for
`ℜλ > 0` (the branch with `λ^ν = 1` at `λ = 1`) and `ph z + ph λ ∈ (−π, π]`, where `𝒵_ν(λz)` is the
principal value. -/
theorem dlmf_10_44_1_upper (A B ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (h : ‖lam ^ 2 - 1‖ < 1)
    (hre : 0 < lam.re) (harg : arg z + arg lam ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => lam ^ ν * ((lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      modBesselZ A B (ν + k) z)) (modBesselZ A B ν (lam * z)) := by
  have hl0 : lam ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  obtain ⟨c, s, A', B', hc, hs, -, hZ⟩ := exists_modZL_eq_cylL A B ν hz
  obtain ⟨l1, l2⟩ := log_mult hz hre harg
  have hs' := (ladder_taylor (F := fun k => multG A' B' (ν + k) (log z + s))
    (c := -(c * z / 2)) (R := 1) (z₀ := 1) (fun k t ht => by
      have h1 := (hasDerivAt_multG A' B' (ν + k) (log z + s) ht).1
      rwa [add_assoc, ← Nat.cast_succ, Complex.exp_add, Complex.exp_log hz, hs, mul_comm z] at h1)).1
    (lam ^ 2) (by rwa [mem_ball_iff_norm])
  have e1 : ∀ k : ℕ, multG A' B' (ν + k) (log z + s) 1 =
      cexp (ν * s) * c ^ k * modBesselZ A B (ν + k) z := fun k => by
    have h1 := hZ k (log z)
    rw [modZL_log _ _ _ hz] at h1
    push_cast at h1
    simp only [multG, log_one, zero_div, mul_zero, neg_zero, Complex.exp_zero, one_mul, add_zero]
    rw [h1, zpow_natCast]
  have e2 : multG A' B' (ν + (0 : ℕ)) (log z + s) (lam ^ 2) =
      lam ^ (-ν) * (cexp (ν * s) * modBesselZ A B ν (lam * z)) := by
    have h1 := hZ 0 (log (lam * z))
    rw [modZL_log _ _ _ (mul_ne_zero hl0 hz)] at h1
    simp only [Int.cast_zero, add_zero, zpow_zero, mul_one] at h1
    rw [Nat.cast_zero, add_zero, multG, l1, show log z + s + log lam = log (lam * z) + s by rw [l2]; ring,
      h1, cpow_def_of_ne_zero hl0]
    congr 2; ring
  simp only [e1] at hs'
  rw [e2] at hs'
  have hE := Complex.exp_ne_zero (ν * s)
  have h2 := hs'.mul_left (lam ^ ν * (cexp (ν * s))⁻¹)
  have e3 : lam ^ ν * (cexp (ν * s))⁻¹ * (lam ^ (-ν) * (cexp (ν * s) * modBesselZ A B ν (lam * z))) =
      modBesselZ A B ν (lam * z) := by
    have : lam ^ ν * lam ^ (-ν) = 1 := by rw [← cpow_add _ _ hl0, add_neg_cancel, cpow_zero]
    linear_combination (lam ^ ν * lam ^ (-ν) * modBesselZ A B ν (lam * z)) * inv_mul_cancel₀ hE +
      modBesselZ A B ν (lam * z) * this
  rw [e3] at h2
  refine h2.congr_fun fun k => ?_
  have e4 : (-(c * z / 2)) ^ k * c ^ k = (1 / 2 * z) ^ k := by
    rw [← mul_pow]; congr 1; linear_combination (-(z / 2)) * sq_eq_neg_one_of hc
  linear_combination (-(lam ^ ν * (lam ^ 2 - 1) ^ k / (k ! : ℂ) * modBesselZ A B (ν + k) z)) * e4 -
    (lam ^ ν * (lam ^ 2 - 1) ^ k / (k ! : ℂ) * modBesselZ A B (ν + k) z *
      ((-(c * z / 2)) ^ k * c ^ k)) * inv_mul_cancel₀ hE

/-- **DLMF 10.44.1**, lower signs: `𝒵_ν(λz) = λ^{−ν}∑ (λ²−1)^k(½z)^k/k!·𝒵_{ν−k}(z)`. -/
theorem dlmf_10_44_1_lower (A B ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (h : ‖lam ^ 2 - 1‖ < 1)
    (hre : 0 < lam.re) (harg : arg z + arg lam ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => lam ^ (-ν) * ((lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      modBesselZ A B (ν - k) z)) (modBesselZ A B ν (lam * z)) := by
  have hl0 : lam ≠ 0 := by intro e; rw [e, zero_re] at hre; exact lt_irrefl _ hre
  obtain ⟨c, s, A', B', hc, hs, -, hZ⟩ := exists_modZL_eq_cylL A B ν hz
  have hc0 := ne_zero_of_I hc
  obtain ⟨l1, l2⟩ := log_mult hz hre harg
  have hs' := (ladder_taylor (F := fun k => multG' A' B' (ν - k) (log z + s))
    (c := c * z / 2) (R := 1) (z₀ := 1) (fun k t ht => by
      have h1 := (hasDerivAt_multG A' B' (ν - k) (log z + s) ht).2
      rwa [sub_sub, ← Nat.cast_succ, Complex.exp_add, Complex.exp_log hz, hs, mul_comm z] at h1)).1
    (lam ^ 2) (by rwa [mem_ball_iff_norm])
  have e1 : ∀ k : ℕ, multG' A' B' (ν - k) (log z + s) 1 =
      cexp (ν * s) * (c ^ k)⁻¹ * modBesselZ A B (ν - k) z := fun k => by
    have h1 := hZ (-k) (log z)
    rw [modZL_log _ _ _ hz] at h1
    push_cast at h1
    simp only [multG', log_one, zero_div, mul_zero, Complex.exp_zero, one_mul, add_zero]
    rw [sub_eq_add_neg, h1, zpow_neg, zpow_natCast]
  have e2 : multG' A' B' (ν - (0 : ℕ)) (log z + s) (lam ^ 2) =
      lam ^ ν * (cexp (ν * s) * modBesselZ A B ν (lam * z)) := by
    have h1 := hZ 0 (log (lam * z))
    rw [modZL_log _ _ _ (mul_ne_zero hl0 hz)] at h1
    simp only [Int.cast_zero, add_zero, zpow_zero, mul_one] at h1
    rw [Nat.cast_zero, sub_zero, multG', l1, show log z + s + log lam = log (lam * z) + s by rw [l2]; ring,
      h1, cpow_def_of_ne_zero hl0]
    congr 2; ring
  simp only [e1] at hs'
  rw [e2] at hs'
  have hE := Complex.exp_ne_zero (ν * s)
  have h2 := hs'.mul_left (lam ^ (-ν) * (cexp (ν * s))⁻¹)
  have e3 : lam ^ (-ν) * (cexp (ν * s))⁻¹ * (lam ^ ν * (cexp (ν * s) * modBesselZ A B ν (lam * z))) =
      modBesselZ A B ν (lam * z) := by
    have : lam ^ ν * lam ^ (-ν) = 1 := by rw [← cpow_add _ _ hl0, add_neg_cancel, cpow_zero]
    linear_combination (lam ^ ν * lam ^ (-ν) * modBesselZ A B ν (lam * z)) * inv_mul_cancel₀ hE +
      modBesselZ A B ν (lam * z) * this
  rw [e3] at h2
  refine h2.congr_fun fun k => ?_
  have e4 : (c * z / 2) ^ k * (c ^ k)⁻¹ = (1 / 2 * z) ^ k := by
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp
  linear_combination (-(lam ^ (-ν) * (lam ^ 2 - 1) ^ k / (k ! : ℂ) * modBesselZ A B (ν - k) z)) * e4 -
    (lam ^ (-ν) * (lam ^ 2 - 1) ^ k / (k ! : ℂ) * modBesselZ A B (ν - k) z *
      ((c * z / 2) ^ k * (c ^ k)⁻¹)) * inv_mul_cancel₀ hE

/-- 10.44.1 for `𝒵 = I`, upper signs, all `λ`, with the multivalued factor split off:
`∑ (λ²−1)^k(½z)^k/k!·I_{ν+k}(z) = (½z)^νE_ν(iλz)`. -/
theorem hasSum_mult_besselI (ν lam z : ℂ) :
    HasSum (fun k : ℕ => (lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) * besselI (ν + k) z)
      ((1 / 2 * z) ^ ν * besselE ν (lam * (I * z))) := by
  by_cases hz : z = 0
  · subst hz
    have h := hasSum_ite_eq (0 : ℕ) ((1 / 2 * (0 : ℂ)) ^ ν * besselE ν (lam * (I * 0)))
    refine h.congr_fun fun k => ?_
    cases k with
    | zero => simp [besselI_eq_mul_besselE]
    | succ k => simp
  have hz' : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have hz3 : 1 / 2 * (I * z) ≠ 0 := mul_ne_zero (by norm_num) hz'
  have hp : (1 / 2 * (I * z)) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h3; exact absurd h3 hz3
  have h := (hasSum_mult_besselJ ν lam hz').mul_left ((1 / 2 * z) ^ ν * ((1 / 2 * (I * z)) ^ ν)⁻¹)
  rw [mul_assoc, inv_mul_cancel_left₀ hp] at h
  refine h.congr_fun fun k => ?_
  rw [besselJ_eq_mul_besselE, besselI_eq_mul_besselE, cpow_add _ _ hz2, cpow_add _ _ hz3, cpow_natCast,
    cpow_natCast]
  have e : (-1 : ℂ) ^ k * (1 / 2 * (I * z)) ^ k * (1 / 2 * (I * z)) ^ k =
      (1 / 2 * z) ^ k * (1 / 2 * z) ^ k := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; linear_combination (-(1 / 4 * z ^ 2)) * I_sq
  generalize (1 / 2 * (I * z)) ^ ν = P at *
  linear_combination (-((lam ^ 2 - 1) ^ k / (k ! : ℂ) * (1 / 2 * z) ^ ν * besselE (ν + k) (I * z))) * e -
    ((lam ^ 2 - 1) ^ k / (k ! : ℂ) * (1 / 2 * z) ^ ν * besselE (ν + k) (I * z) *
      ((-1 : ℂ) ^ k * (1 / 2 * (I * z)) ^ k * (1 / 2 * (I * z)) ^ k)) * inv_mul_cancel₀ hp

/-- **DLMF 10.44.1**, `𝒵 = I`, upper signs: "the restriction on `λ` is unnecessary" (`λ ≠ 0`; principal
values when `ph z + ph λ ∈ (−π, π]`). -/
theorem dlmf_10_44_1_I (ν : ℂ) {z lam : ℂ} (hz : z ≠ 0) (hl : lam ≠ 0)
    (harg : arg z + arg lam ∈ Ioc (-π) π) :
    HasSum (fun k : ℕ => lam ^ ν * ((lam ^ 2 - 1) ^ k * (1 / 2 * z) ^ k / (k ! : ℂ) *
      besselI (ν + k) z)) (besselI ν (lam * z)) := by
  have h := (hasSum_mult_besselI ν lam z).mul_left (lam ^ ν)
  have e : (1 / 2 * (lam * z)) ^ ν = lam ^ ν * (1 / 2 * z) ^ ν := by
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, ofReal_pos_mul_cpow h2, ofReal_pos_mul_cpow h2,
      cpow_def_of_ne_zero (mul_ne_zero hl hz), Complex.log_mul hl hz (by rwa [add_comm]), add_mul,
      Complex.exp_add, ← cpow_def_of_ne_zero hl, ← cpow_def_of_ne_zero hz]
    ring
  rw [← mul_assoc, ← e, mul_left_comm lam I z, ← besselI_eq_mul_besselE] at h
  exact h

/-- **DLMF 10.44.2**, first formula: `I_ν(z) = ∑ z^k/k!·J_{ν+k}(z)` (all `ν`, `z`). -/
theorem dlmf_10_44_2_I (ν z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / (k ! : ℂ) * besselJ (ν + k) z) (besselI ν z) := by
  by_cases hz : z = 0
  · subst hz
    have h := hasSum_ite_eq (0 : ℕ) (besselI ν 0)
    refine h.congr_fun fun k => ?_
    cases k with
    | zero => simp [besselI_eq_mul_besselE, besselJ_eq_mul_besselE]
    | succ k => simp
  have h := hasSum_mult_besselJ ν I hz
  rw [← besselI_eq_mul_besselE] at h
  refine h.congr_fun fun k => ?_
  have e : (-1 : ℂ) ^ k * (I ^ 2 - 1) ^ k * (1 / 2 * z) ^ k = z ^ k := by
    rw [← mul_pow, ← mul_pow, I_sq]; congr 1; ring
  rw [e]

/-- **DLMF 10.44.2**, second formula: `J_ν(z) = ∑ (−1)^kz^k/k!·I_{ν+k}(z)` (all `ν`, `z`). -/
theorem dlmf_10_44_2_J (ν z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * z ^ k / (k ! : ℂ) * besselI (ν + k) z) (besselJ ν z) := by
  have h := hasSum_mult_besselI ν I z
  have e0 : besselE ν (I * (I * z)) = besselE ν z := by
    unfold besselE
    rw [← mul_assoc, I_mul_I, neg_one_mul, neg_sq]
  rw [e0, ← besselJ_eq_mul_besselE] at h
  refine h.congr_fun fun k => ?_
  have e : (I ^ 2 - 1) ^ k * (1 / 2 * z) ^ k = (-1) ^ k * z ^ k := by
    rw [← mul_pow, ← mul_pow, I_sq]; congr 1; ring
  rw [e]

/-- 10.44.1 with principal values fails near `λ = −1`: at `λ = −1`, `𝒵 = K`, `ν = 0` the right side is
`K_0(z)`, but `K_0(−x) ≠ K_0(x)` for `x > 0`. -/
theorem dlmf_10_44_1_neg_one {x : ℝ} (hx : 0 < x) :
    ¬ HasSum (fun k : ℕ => (-1 : ℂ) ^ (0 : ℂ) * (((-1) ^ 2 - 1) ^ k * (1 / 2 * (x : ℂ)) ^ k / (k ! : ℂ) *
      modBesselZ 0 1 (0 + k) x)) (modBesselZ 0 1 0 (-1 * x)) := by
  intro h
  have h1 := hasSum_ite_eq (0 : ℕ) (besselK 0 (x : ℂ))
  have h2 := h.unique (h1.congr_fun fun k => by
    cases k with
    | zero => simp [modBesselZ_zero_one]
    | succ k => simp)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hl : log (-1 * (x : ℂ)) = log x + π * I := by
    rw [mul_comm, Complex.log_ofReal_mul hx (by norm_num), Complex.log_neg_one, Complex.ofReal_log hx.le]
  have h3 : besselKL 0 (log x + π * I) = besselK 0 x := by
    rw [← hl, besselKL_log _ (mul_ne_zero (by norm_num) hx0)]
    simpa [modBesselZ_zero_one] using h2
  have h4 := dlmf_10_34_5 0 (log x) 1
  simp only [Int.cast_zero, Int.cast_one, one_mul, mul_one, sub_self, mul_zero, zpow_zero, zero_sub,
    besselKL_log _ hx0, besselIL_log _ hx0] at h4
  rw [h3] at h4
  have h5 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  rw [h5] at h4
  have hI : besselI 0 (x : ℂ) ≠ 0 := fun e => by
    have := besselI_pos (ν := 0) (by norm_num) hx
    rw [ofReal_zero, e] at this; simp at this
  have hp : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  exact mul_ne_zero hp hI (by linear_combination h4)

end Azurite.DLMF
