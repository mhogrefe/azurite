/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.GammaComplexNear
public import Azurite.Texts.DLMF.Chapter5.Section7Recip
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

/-!
# The reciprocal of the complex gamma function next to short numbers

A part of `1/Γ(a + ib)` for a tiny `b` is extremely close to a number with a short binary expansion next to `0` (`1/Γ(z) = z + γz² + …`),
at `a = 1, 2, 3` (the real part is next to `1`, `1`, `1/2`) and at `a = −m` (the imaginary part is next to `(−1)^m m! b`).  The differences
come from the first three terms of the Maclaurin series of `S(z) = 1/Γ(1 + z)` (DLMF 5.7.1–5.7.2):

* `norm_recipS_sub_le`: `|S(z) − 1 − γz − c₃z²| ≤ 2^17 |z|³` for `|z| ≤ 1/64`, with `c₃ = γ²/2 − π²/12` (`recipC3`).  The coefficients
  of the tail are bounded by Cauchy's estimate on the circle `|z| = 1/32`, where `|Γ(1 + z)| ≥ 3/4` (`norm_gamma_one_add_le`).
* `re_recip_gamma_tiny`, `im_recip_gamma_tiny`: the parts of `1/Γ(z) = z S(z)` up to `2^17 |z|⁴`.
* `recipS_mul_I`: `S(ib) = (1 + b²σ) + i bτ` with `σ = −c₃` and `τ = γ` up to `2^17 |b|`.
* `recip_gamma_neg_nat_add`, `recip_gamma_nat_add`: `1/Γ(−m + ib) = (−1)^m ib P S(ib)` and `1/Γ(1 + m + ib) ∏ (j² + b²) = P S(ib)` with
  `P = ∏_{j=1}^m (j − ib)`, whose parts are `m! + b² α` and `−b β` for the chain `recipChain` (`prod_recipChain`).
* `recip_gamma_int_parts`: the two parts that are next to short numbers, as `m! + b² x`.
-/

namespace Azurite.CGamma

open Complex Finset Metric
open scoped Real Nat

local notation "γ" => Real.eulerMascheroniConstant

/-- `S(z) = 1/Γ(1 + z)`. -/
noncomputable def recipS (z : ℂ) : ℂ := (Gamma (1 + z))⁻¹

/-- The third Maclaurin coefficient `γ²/2 − π²/12` of `1/Γ`. -/
noncomputable def recipC3 : ℝ := γ ^ 2 / 2 - π ^ 2 / 12

theorem recipGammaOneAddCoeff_zero : DLMF.recipGammaOneAddCoeff 0 = 1 := by
  simp [DLMF.recipGammaOneAddCoeff, Complex.Gamma_one]

theorem recipGammaOneAddCoeff_one : DLMF.recipGammaOneAddCoeff 1 = γ := by
  rw [← DLMF.recipGammaCoeff_succ]; exact DLMF.recipGammaCoeff_two

theorem recipGammaOneAddCoeff_two : DLMF.recipGammaOneAddCoeff 2 = (recipC3 : ℂ) := by
  rw [← DLMF.recipGammaCoeff_succ]
  have h := DLMF.dlmf_5_7_2 1
  simp only [Nat.cast_one, zero_add, range_one, sum_singleton, pow_one, CharP.cast_eq_zero, Nat.sub_zero,
    DLMF.recipGammaCoeff_one, mul_one] at h
  rw [show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl, DLMF.recipGammaCoeff_two, riemannZeta_two] at h
  show DLMF.recipGammaCoeff 3 = _
  unfold recipC3
  push_cast
  linear_combination h / 2

/-- `|Γ(1 + z)| ≥ 3/4` for `|z| ≤ 1/32`. -/
theorem norm_gamma_one_add_ge {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) : 3 / 4 ≤ ‖Gamma (1 + z)‖ := by
  have h := norm_gamma_one_add_le (z := z) (by linarith)
  have hn := norm_nonneg z
  have hγ : ‖(γ : ℂ) * z‖ ≤ 1 / 32 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    nlinarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.one_half_lt_eulerMascheroniConstant]
  have h2 : ‖z‖ ^ 2 ≤ 1 / 1024 := by nlinarith
  have e : (1 : ℂ) = Gamma (1 + z) - (Gamma (1 + z) - 1 + γ * z) + γ * z := by ring
  have h1 : (1 : ℝ) ≤ ‖Gamma (1 + z)‖ + ‖Gamma (1 + z) - 1 + γ * z‖ + ‖(γ : ℂ) * z‖ := by
    calc (1 : ℝ) = ‖Gamma (1 + z) - (Gamma (1 + z) - 1 + γ * z) + γ * z‖ := by rw [← e, norm_one]
      _ ≤ ‖Gamma (1 + z) - (Gamma (1 + z) - 1 + γ * z)‖ + ‖(γ : ℂ) * z‖ := norm_add_le _ _
      _ ≤ ‖Gamma (1 + z)‖ + ‖Gamma (1 + z) - 1 + γ * z‖ + ‖(γ : ℂ) * z‖ := by gcongr; exact norm_sub_le _ _
  linarith

/-- **Cauchy's estimate** for the Maclaurin coefficients of `1/Γ(1 + z)`: `|d_n| ≤ (4/3) 32^n`. -/
theorem norm_recipGammaOneAddCoeff_le (n : ℕ) : ‖DLMF.recipGammaOneAddCoeff n‖ ≤ 4 / 3 * 32 ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 32) (C := 4 / 3) n (by norm_num)
    DLMF.differentiable_recipGamma_one_add.diffContOnCl (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_gamma_one_add_ge (z := z) hz.le
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith)
  unfold DLMF.recipGammaOneAddCoeff
  have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  have e : (n ! : ℝ) * (4 / 3) / (1 / 32) ^ n = 4 / 3 * 32 ^ n * n ! := by
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  rw [e] at h
  exact h

/-- **`|1/Γ(1 + z) − 1 − γz − c₃z²| ≤ 2^17 |z|³`** for `|z| ≤ 1/64`. -/
theorem norm_recipS_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 64) : ‖recipS z - 1 - γ * z - recipC3 * z ^ 2‖ ≤ 131072 * ‖z‖ ^ 3 := by
  have hn := norm_nonneg z
  have h3 := (hasSum_nat_add_iff' 3).mpr (DLMF.hasSum_recipGamma_one_add z)
  have e : recipS z - 1 - γ * z - recipC3 * z ^ 2
      = (Gamma (1 + z))⁻¹ - ∑ i ∈ range 3, DLMF.recipGammaOneAddCoeff i * z ^ i := by
    simp only [sum_range_succ, range_zero, sum_empty, recipGammaOneAddCoeff_zero, recipGammaOneAddCoeff_one,
      recipGammaOneAddCoeff_two, recipS]
    ring
  rw [e]
  have hq0 : 0 ≤ 32 * ‖z‖ := by positivity
  have hq1 : 32 * ‖z‖ ≤ 1 / 2 := by linarith
  have hg := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (4 / 3 * (32 * ‖z‖) ^ 3)
  have hle := h3.norm_le_of_bounded hg (fun k => by
    rw [norm_mul, norm_pow]
    calc ‖DLMF.recipGammaOneAddCoeff (k + 3)‖ * ‖z‖ ^ (k + 3) ≤ 4 / 3 * 32 ^ (k + 3) * ‖z‖ ^ (k + 3) :=
        mul_le_mul_of_nonneg_right (norm_recipGammaOneAddCoeff_le _) (by positivity)
      _ = 4 / 3 * (32 * ‖z‖) ^ 3 * (32 * ‖z‖) ^ k := by ring)
  have hinv : (1 - 32 * ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h3n : 0 ≤ ‖z‖ ^ 3 := by positivity
  calc _ ≤ 4 / 3 * (32 * ‖z‖) ^ 3 * (1 - 32 * ‖z‖)⁻¹ := hle
    _ ≤ 4 / 3 * (32 * ‖z‖) ^ 3 * 2 := by gcongr
    _ ≤ 131072 * ‖z‖ ^ 3 := by nlinarith

/-- **`|1/Γ(z) − z − γz² − c₃z³| ≤ 2^17 |z|⁴`** for `|z| ≤ 1/64`. -/
theorem norm_recip_gamma_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 64) :
    ‖(Gamma z)⁻¹ - z - γ * z ^ 2 - recipC3 * z ^ 3‖ ≤ 131072 * ‖z‖ ^ 4 := by
  have e : (Gamma z)⁻¹ - z - γ * z ^ 2 - recipC3 * z ^ 3 = z * (recipS z - 1 - γ * z - recipC3 * z ^ 2) := by
    rw [DLMF.recipGamma_eq_mul z]; unfold recipS; ring
  rw [e, norm_mul]
  calc ‖z‖ * ‖recipS z - 1 - γ * z - recipC3 * z ^ 2‖ ≤ ‖z‖ * (131072 * ‖z‖ ^ 3) :=
      mul_le_mul_of_nonneg_left (norm_recipS_sub_le hz) (norm_nonneg z)
    _ = 131072 * ‖z‖ ^ 4 := by ring

/-- **The real part of `1/Γ` next to `0`**: `a + γ(a² − b²) + c₃(a³ − 3ab²)` up to `2^17 |z|⁴`. -/
theorem re_recip_gamma_tiny {a b : ℝ} (hz : ‖(⟨a, b⟩ : ℂ)‖ ≤ 1 / 64) :
    |(Gamma ⟨a, b⟩)⁻¹.re - a - (γ * (a ^ 2 - b ^ 2) + recipC3 * (a ^ 3 - 3 * a * b ^ 2))| ≤ 131072 * ‖(⟨a, b⟩ : ℂ)‖ ^ 4 := by
  have h := (abs_re_le_norm _).trans (norm_recip_gamma_sub_le hz)
  have e : ((Gamma ⟨a, b⟩)⁻¹ - (⟨a, b⟩ : ℂ) - γ * (⟨a, b⟩ : ℂ) ^ 2 - recipC3 * (⟨a, b⟩ : ℂ) ^ 3).re
      = (Gamma ⟨a, b⟩)⁻¹.re - a - (γ * (a ^ 2 - b ^ 2) + recipC3 * (a ^ 3 - 3 * a * b ^ 2)) := by
    simp only [pow_succ, pow_zero, one_mul, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  rwa [e] at h

/-- **The imaginary part of `1/Γ` next to `0`**: `b + 2γab + c₃(3a²b − b³)` up to `2^17 |z|⁴`. -/
theorem im_recip_gamma_tiny {a b : ℝ} (hz : ‖(⟨a, b⟩ : ℂ)‖ ≤ 1 / 64) :
    |(Gamma ⟨a, b⟩)⁻¹.im - b - (γ * (2 * a * b) + recipC3 * (3 * a ^ 2 * b - b ^ 3))| ≤ 131072 * ‖(⟨a, b⟩ : ℂ)‖ ^ 4 := by
  have h := (abs_im_le_norm _).trans (norm_recip_gamma_sub_le hz)
  have e : ((Gamma ⟨a, b⟩)⁻¹ - (⟨a, b⟩ : ℂ) - γ * (⟨a, b⟩ : ℂ) ^ 2 - recipC3 * (⟨a, b⟩ : ℂ) ^ 3).im
      = (Gamma ⟨a, b⟩)⁻¹.im - b - (γ * (2 * a * b) + recipC3 * (3 * a ^ 2 * b - b ^ 3)) := by
    simp only [pow_succ, pow_zero, one_mul, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    ring
  rwa [e] at h

/-- **`S(ib) = (1 + b²σ) + i bτ`** with `|σ + c₃| ≤ 2^17 |b|` and `|τ − γ| ≤ 2^17 |b|`, for `0 < |b| ≤ 1/64`. -/
theorem recipS_mul_I {b : ℝ} (hb0 : b ≠ 0) (hb : |b| ≤ 1 / 64) :
    ∃ σ τ : ℝ, recipS (b * I) = ⟨1 + b ^ 2 * σ, b * τ⟩ ∧ |σ + recipC3| ≤ 131072 * |b| ∧ |τ - γ| ≤ 131072 * |b| := by
  have hn : ‖(b : ℂ) * I‖ = |b| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := norm_recipS_sub_le (z := b * I) (by rw [hn]; exact hb)
  rw [hn] at h
  have hb' : 0 < |b| := abs_pos.mpr hb0
  have hb2 : 0 < b ^ 2 := by positivity
  set R := recipS (b * I) - 1 - γ * (b * I) - recipC3 * ((b : ℂ) * I) ^ 2 with hR
  have hre : R.re = (recipS (b * I)).re - 1 + recipC3 * b ^ 2 := by
    rw [hR, mul_pow, I_sq]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, mul_one, neg_re,
      mul_neg, ← ofReal_pow]
    ring
  have him : R.im = (recipS (b * I)).im - γ * b := by
    rw [hR, mul_pow, I_sq]
    simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, mul_one,
      mul_neg, neg_im, neg_zero, add_zero, ← ofReal_pow]
  have h1 := (abs_re_le_norm R).trans h
  have h2 := (abs_im_le_norm R).trans h
  refine ⟨((recipS (b * I)).re - 1) / b ^ 2, (recipS (b * I)).im / b, ?_, ?_, ?_⟩
  · apply Complex.ext
    · simp only []; field_simp; ring
    · simp only []; field_simp
  · have e : ((recipS (b * I)).re - 1) / b ^ 2 + recipC3 = R.re / b ^ 2 := by rw [hre]; field_simp
    rw [e, abs_div, abs_of_pos hb2, div_le_iff₀ hb2]
    calc |R.re| ≤ 131072 * |b| ^ 3 := h1
      _ = 131072 * |b| * b ^ 2 := by rw [← sq_abs b]; ring
  · have e : (recipS (b * I)).im / b - γ = R.im / b := by rw [him]; field_simp
    rw [e, abs_div, div_le_iff₀ hb']
    calc |R.im| ≤ 131072 * |b| ^ 3 := h2
      _ ≤ 131072 * |b| * |b| := by nlinarith [mul_pos hb' hb']

/-! ### The integers -/

/-- `1/Γ(z − m) = z ∏_{j=1}^m (z − j) / Γ(1 + z)`. -/
theorem recip_gamma_sub_nat (m : ℕ) (z : ℂ) : (Gamma (z - m))⁻¹ = z * (∏ j ∈ range m, (z - (j + 1))) * recipS z := by
  induction m with
  | zero => simp [recipS, DLMF.recipGamma_eq_mul z]
  | succ m ih =>
    rw [DLMF.recipGamma_eq_mul (z - (m + 1 : ℕ)), show (1 : ℂ) + (z - (m + 1 : ℕ)) = z - m by push_cast; ring, ih, prod_range_succ]
    push_cast
    ring

/-- `∏_{j=1}^m (z + j) / Γ(1 + m + z) = 1/Γ(1 + z)`. -/
theorem recip_gamma_add_nat (m : ℕ) (z : ℂ) : (∏ j ∈ range m, (z + (j + 1))) * (Gamma (1 + m + z))⁻¹ = recipS z := by
  induction m with
  | zero => simp [recipS]
  | succ m ih =>
    rw [← ih, prod_range_succ, show (1 : ℂ) + ((m + 1 : ℕ) : ℂ) + z = 1 + (1 + m + z) by push_cast; ring,
      DLMF.recipGamma_eq_mul (1 + m + z)]
    ring

/-- `1/Γ(−m + ib) = (−1)^m ib ∏_{j=1}^m (j − ib) / Γ(1 + ib)`. -/
theorem recip_gamma_neg_nat_add (m : ℕ) (b : ℝ) :
    (Gamma (-(m : ℂ) + b * I))⁻¹ = (-1) ^ m * (b * I) * (∏ j ∈ range m, (((j : ℂ) + 1) - b * I)) * recipS (b * I) := by
  rw [show -(m : ℂ) + b * I = b * I - m by ring, recip_gamma_sub_nat]
  have e : ∏ j ∈ range m, ((b : ℂ) * I - (j + 1)) = (-1) ^ m * ∏ j ∈ range m, (((j : ℂ) + 1) - b * I) := by
    rw [prod_congr rfl (fun (j : ℕ) _ => (by ring : (b : ℂ) * I - ((j : ℂ) + 1) = -1 * (((j : ℂ) + 1) - b * I))), prod_mul_distrib, prod_const,
      card_range]
  rw [e]
  ring

/-- `1/Γ(1 + m + ib) ∏_{j=1}^m (j² + b²) = ∏_{j=1}^m (j − ib) / Γ(1 + ib)`. -/
theorem recip_gamma_nat_add (m : ℕ) (b : ℝ) :
    (Gamma (1 + (m : ℂ) + b * I))⁻¹ * ((∏ j ∈ range m, (((j : ℝ) + 1) ^ 2 + b ^ 2) : ℝ) : ℂ)
      = (∏ j ∈ range m, (((j : ℂ) + 1) - b * I)) * recipS (b * I) := by
  rw [← recip_gamma_add_nat m (b * I)]
  have e : ((∏ j ∈ range m, (((j : ℝ) + 1) ^ 2 + b ^ 2) : ℝ) : ℂ)
      = (∏ j ∈ range m, ((b : ℂ) * I + (j + 1))) * ∏ j ∈ range m, (((j : ℂ) + 1) - b * I) := by
    rw [← prod_mul_distrib]
    push_cast
    exact prod_congr rfl fun j _ => by linear_combination (b ^ 2 : ℂ) * I_sq
  rw [e]
  ring

/-- The chain `(α_m, β_m)` with `∏_{j=1}^m (j − ib) = (m! + b² α_m) − i b β_m`. -/
noncomputable def recipChain (b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | m + 1 => ((m + 1) * (recipChain b m).1 - (recipChain b m).2, (m + 1) * (recipChain b m).2 + m ! + b ^ 2 * (recipChain b m).1)

theorem prod_recipChain (b : ℝ) (m : ℕ) :
    ∏ j ∈ range m, (((j : ℂ) + 1) - b * I) = ⟨m ! + b ^ 2 * (recipChain b m).1, -(b * (recipChain b m).2)⟩ := by
  induction m with
  | zero => apply Complex.ext <;> simp [recipChain]
  | succ m ih =>
    rw [prod_range_succ, ih]
    apply Complex.ext
    · simp only [recipChain, mul_re, sub_re, add_re, natCast_re, one_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, sub_zero, sub_im, add_im, natCast_im, one_im, add_zero, mul_im, zero_sub, Nat.factorial_succ]
      push_cast
      ring
    · simp only [recipChain, mul_im, sub_re, add_re, natCast_re, one_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, sub_zero, sub_im, add_im, natCast_im, one_im, add_zero, mul_re, zero_sub]
      ring

/-- **The parts next to short numbers at the integers**, for `0 < |b| ≤ 1/64`: with `x = α + m! σ + b² α σ + β τ`,
`Im (1/Γ(−m + ib)) = (−1)^m b (m! + b² x)` and `Re (1/Γ(1 + m + ib)) ∏_{j=1}^m (j² + b²) = m! + b² x`. -/
theorem recip_gamma_int_parts {b : ℝ} (hb0 : b ≠ 0) (hb : |b| ≤ 1 / 64) :
    ∃ σ τ : ℝ, |σ + recipC3| ≤ 131072 * |b| ∧ |τ - γ| ≤ 131072 * |b| ∧ ∀ m : ℕ,
      (Gamma (-(m : ℂ) + b * I))⁻¹.im = (-1) ^ m * b * (m ! + b ^ 2 * ((recipChain b m).1 + m ! * σ
        + b ^ 2 * (recipChain b m).1 * σ + (recipChain b m).2 * τ)) ∧
      (Gamma (1 + (m : ℂ) + b * I))⁻¹.re * ∏ j ∈ range m, (((j : ℝ) + 1) ^ 2 + b ^ 2) = m ! + b ^ 2 * ((recipChain b m).1 + m ! * σ
        + b ^ 2 * (recipChain b m).1 * σ + (recipChain b m).2 * τ) := by
  obtain ⟨σ, τ, hS, h1, h2⟩ := recipS_mul_I hb0 hb
  refine ⟨σ, τ, h1, h2, fun m => ⟨?_, ?_⟩⟩
  · rw [recip_gamma_neg_nat_add, prod_recipChain, hS]
    have e : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add,
      sub_self]
    ring
  · have h := congrArg Complex.re (recip_gamma_nat_add m b)
    rw [re_mul_ofReal, prod_recipChain, hS] at h
    rw [h]
    simp only [mul_re]
    ring

end Azurite.CGamma
