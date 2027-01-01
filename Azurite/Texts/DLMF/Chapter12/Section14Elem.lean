/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14Uniform

@[expose] public section

/-!
# DLMF 12.14.25–12.14.27, 12.14.31, 12.14.34–12.14.36

Uniform expansions of `W(½μ², ±μt√2)` for `t ≥ 1 + δ` (`dlmf_12_14_25_26`, derivatives `dlmf_12_14_25_26_deriv`), for `|t| ≤ 1 − δ` (`dlmf_12_14_31`, derivative included), and of
`W(−½μ², μt√2)` and its derivative for all real `t` (`dlmf_12_14_34_35`). The error terms are `O(μ^{−4n})` relative to the displayed factor, uniformly in `t`.
-/

open Complex Set Filter Topology Polynomial
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### Coefficients -/

/-- `Qₛ(p)`, `p = t/(t² − 1)^{½}`, `t > 1`. -/
theorem lgQ_aeval_gt {t : ℝ} (ht : 1 < t) (s : ℕ) : aeval (lgp 1 t) (lgQ s) = (pcfcA s t : ℝ) ∧ aeval (lgp 1 t) (lgDer lgQ s) = (pcfcB s t : ℝ) := by
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨h1, h2⟩ := lg_sqrt ht
  rw [(lg_real_gt ht).2.2.2, aeval_ofReal', aeval_ofReal']
  constructor
  · rw [pcfcA, pcfuP_aeval s h1 h2.ne', rpow_three_half h0, mul_div_cancel_left₀ _ (by positivity)]
  · rw [pcfcB, pcfvP_aeval s h1 h2.ne', rpow_three_half h0, mul_div_cancel_left₀ _ (by positivity)]

/-- `Qₛ(p) = iˢ𝒜̃ₛ(t)`, `|t| < 1`. -/
theorem lgQ_aeval_lt {t : ℝ} (ht : |t| < 1) (s : ℕ) : aeval (lgp 1 t) (lgQ s) = I ^ s * (pcfcAt s t : ℝ) ∧ aeval (lgp 1 t) (lgDer lgQ s) = I ^ s * (pcfcBt s t : ℝ) := by
  have h1 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hr := (lg_real_lt ht).1
  have hr2 : lgr 1 (t : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := lgr_sq 1 t
  have hr0 : lgr 1 (t : ℂ) ≠ 0 := by rw [hr]; exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne')
  have key (P U : ℚ[X]) (hU : aeval (t : ℂ) U = lgr 1 t ^ (3 * s) * aeval (t / lgr 1 t : ℂ) P) : aeval (lgp 1 t) P = I ^ s * ((aeval t U / (1 - t ^ 2) ^ (3 / 2 * s : ℝ) : ℝ) : ℂ) := by
    have hI : I ^ (3 * s) * I ^ s = 1 := by rw [← pow_add, show 3 * s + s = 4 * s by ring, pow_mul, I_pow_four, one_pow]
    have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'
    rw [rpow_three_half h1, ofReal_div, ← aeval_ofReal', hU, lgp, hr, mul_pow]
    push_cast
    field_simp
    linear_combination (-(aeval (t / (I * (√(1 - t ^ 2) : ℝ)) : ℂ) P)) * hI
  exact ⟨key _ _ (pcfuP_aeval s hr2 hr0), key _ _ (pcfvP_aeval s hr2 hr0)⟩

/-- `ūₛ(t)`, `v̄ₛ(t)` are real: `Qₛ(p) = (−1)ˢūₛ(t)/(t² + 1)^{3s/2}`, `p = t/(t² + 1)^{½}`. -/
theorem lgQ_aeval_bar (t : ℝ) (s : ℕ) : (pcfubP s t = ((pcfubP s t).re : ℝ) ∧ aeval ((t / √(t ^ 2 + 1) : ℝ) : ℂ) (lgQ s) = (-1) ^ s * (((pcfubP s t).re / (t ^ 2 + 1) ^ (3 / 2 * s : ℝ) : ℝ) : ℂ)) ∧
    pcfvbP s t = ((pcfvbP s t).re : ℝ) ∧ aeval ((t / √(t ^ 2 + 1) : ℝ) : ℂ) (lgDer lgQ s) = (-1) ^ s * (((pcfvbP s t).re / (t ^ 2 + 1) ^ (3 / 2 * s : ℝ) : ℝ) : ℂ) := by
  have h0 : 0 < t ^ 2 + 1 := by positivity
  have hs0 : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 h0
  have hsc : ((√(t ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hr2 : (-I * ((√(t ^ 2 + 1) : ℝ) : ℂ)) ^ 2 = (-I * t) ^ 2 - 1 := by
    have : ((√(t ^ 2 + 1) : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 + 1 := by rw [← ofReal_pow, Real.sq_sqrt h0.le]; push_cast; rfl
    rw [mul_pow, mul_pow, this, neg_sq, I_sq]; ring
  have hr3 : -I * ((√(t ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hsc
  have key (P U : ℚ[X]) (hU : aeval (-I * t : ℂ) U = (-I * (√(t ^ 2 + 1) : ℝ)) ^ (3 * s) * aeval (-I * t / (-I * (√(t ^ 2 + 1) : ℝ)) : ℂ) P) :
      I ^ s * aeval (-I * t : ℂ) U = ((I ^ s * aeval (-I * t : ℂ) U).re : ℝ) ∧
      aeval ((t / √(t ^ 2 + 1) : ℝ) : ℂ) P = (-1) ^ s * (((I ^ s * aeval (-I * t : ℂ) U).re / (t ^ 2 + 1) ^ (3 / 2 * s : ℝ) : ℝ) : ℂ) := by
    have hI : I ^ s * (-I) ^ (3 * s) = (-1) ^ s := by
      rw [pow_mul, ← mul_pow]; congr 1; linear_combination (-(I ^ 2) + 1) * I_sq
    have h1 : I ^ s * aeval (-I * t : ℂ) U = (((-1) ^ s * √(t ^ 2 + 1) ^ (3 * s) * aeval (t / √(t ^ 2 + 1)) P : ℝ) : ℂ) := by
      rw [hU, mul_div_mul_left _ _ (neg_ne_zero.2 I_ne_zero), mul_pow, ← ofReal_div, aeval_ofReal']; push_cast; rw [← hI]; ring
    have hm : ((-1 : ℝ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
    rw [h1, ofReal_re]
    refine ⟨rfl, ?_⟩
    rw [aeval_ofReal', rpow_three_half h0, show ((-1 : ℂ) ^ s) = (((-1) ^ s : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul]
    congr 1
    have h3 : √(t ^ 2 + 1) ^ (3 * s) ≠ 0 := by positivity
    field_simp
    linear_combination (-(aeval (t / √(t ^ 2 + 1)) P)) * hm
  exact ⟨key _ _ (pcfuP_aeval s hr2 hr3), key _ _ (pcfvP_aeval s hr2 hr3)⟩

/-- `∑_{s<2n}iˢUₛμ^{−2s}`, split into real and imaginary parts. -/
theorem lgS_split {P : ℕ → ℚ[X]} {b p : ℂ} {U : ℕ → ℝ} (h : ∀ s, b ^ s * aeval p (P s) = I ^ s * (U s : ℝ)) (n : ℕ) (μ : ℝ) :
    lgS P b (2 * n) (μ ^ 2) p = ((∑ s ∈ Finset.range n, (-1) ^ s * U (2 * s) / μ ^ (4 * s) : ℝ) : ℂ) + I * ((∑ s ∈ Finset.range n, (-1) ^ s * U (2 * s + 1) / μ ^ (4 * s + 2) : ℝ) : ℂ) := by
  rw [lgS, pcf_sum_two_mul]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h, h, pow_succ I, pow_mul I, I_sq, ← pow_mul (μ : ℂ), ← pow_mul (μ : ℂ), show 2 * (2 * s) = 4 * s by ring, show 2 * (2 * s + 1) = 4 * s + 2 by ring]
  ring

/-! ### From `Z` to `W` -/

/-- `ℜZ`, `ℑZ` for `Z = L'qeT`, `T ≈ S`, divided by `lq`; `L'` is `l` or `l̄`. -/
theorem re_im_of_scaled {l L' Z e T S₀ : ℂ} {q r ε M η : ℝ} (hl : l ≠ 0) (hq : 0 < q) (hZ : Z = L' * q * e * T) (he : ‖e‖ = 1) (h1 : ‖L' / l - 1‖ ≤ 2 * η) (h2 : ‖conj L' / l - 1‖ ≤ 2 * η)
    (hT : ‖T - S₀‖ ≤ ε) (hS : ‖S₀‖ ≤ M) (hr : |r - 1| ≤ 2 * η) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) :
    ‖(r * Z.re : ℂ) / (l * q) - ((e * S₀).re : ℝ)‖ ≤ 6 * ε + 6 * M * η ∧ ‖(r * Z.im : ℂ) / (l * q) - ((e * S₀).im : ℝ)‖ ≤ 6 * ε + 6 * M * η := by
  have hqc : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have hε : 0 ≤ ε := (norm_nonneg _).trans hT
  have hM : 0 ≤ M := (norm_nonneg _).trans hS
  have hr2 : |r| ≤ 3 / 2 := by have := abs_sub_abs_le_abs_sub r 1; rw [abs_one] at this; linarith
  have hTn : ‖T‖ ≤ M + ε := by have := norm_add_le S₀ (T - S₀); rw [add_sub_cancel] at this; linarith
  have hcZ : conj Z = conj L' * q * conj e * conj T := by rw [hZ]; simp
  have ho : ‖r * (1 / 2 : ℂ) * ((L' / l - 1) * (e * T))‖ ≤ 3 / 2 * (η * (M + ε)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc |r| * (1 / 2) * (‖L' / l - 1‖ * ‖T‖) ≤ 3 / 2 * (1 / 2) * (2 * η * (M + ε)) := by gcongr
      _ = _ := by ring
  have ho2 : ‖r * (1 / 2 : ℂ) * ((conj L' / l - 1) * conj (e * T))‖ ≤ 3 / 2 * (η * (M + ε)) := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc |r| * (1 / 2) * (‖conj L' / l - 1‖ * ‖T‖) ≤ 3 / 2 * (1 / 2) * (2 * η * (M + ε)) := by gcongr
      _ = _ := by ring
  have hmain : ‖(r : ℂ) * (e * (T - S₀))‖ ≤ 3 / 2 * ε := by
    rw [norm_mul, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hlast : ‖((r - 1 : ℝ) : ℂ) * (e * S₀)‖ ≤ 2 * η * M := by
    rw [norm_mul, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hbound : 3 / 2 * (η * (M + ε)) + 3 / 2 * (η * (M + ε)) + 3 / 2 * ε + 2 * η * M ≤ 6 * ε + 6 * M * η := by nlinarith [mul_nonneg hη0 hM, mul_nonneg hη0 hε]
  have pr (z : ℂ) : ‖((z.re : ℝ) : ℂ)‖ ≤ ‖z‖ ∧ ‖((z.im : ℝ) : ℂ)‖ ≤ ‖z‖ := by rw [Complex.norm_real, Complex.norm_real]; exact ⟨abs_re_le_norm z, abs_im_le_norm z⟩
  constructor
  · have e1 : (r * Z.re : ℂ) / (l * q) - ((e * S₀).re : ℝ) = r * (1 / 2 : ℂ) * ((L' / l - 1) * (e * T)) + r * (1 / 2 : ℂ) * ((conj L' / l - 1) * conj (e * T)) +
        (((r : ℂ) * (e * (T - S₀))).re : ℝ) + ((((r - 1 : ℝ) : ℂ) * (e * S₀)).re : ℝ) := by
      have a1 : ((Z.re : ℝ) : ℂ) = (Z + conj Z) / 2 := by rw [add_conj]; push_cast; ring
      have a2 : (((r : ℂ) * (e * (T - S₀))).re : ℂ) = r * (((e * T) + conj (e * T)) / 2 - ((e * S₀).re : ℝ)) := by
        rw [add_conj, re_ofReal_mul, mul_sub, sub_re]; push_cast; ring
      rw [a2, re_ofReal_mul, a1, hcZ, hZ, map_mul]
      push_cast
      field_simp
      ring
    rw [e1]
    exact (norm_add₄_le).trans (le_trans (add_le_add (add_le_add (add_le_add ho ho2) ((pr _).1.trans hmain)) ((pr _).1.trans hlast)) hbound)
  · have e1 : (r * Z.im : ℂ) / (l * q) - ((e * S₀).im : ℝ) = -I * (r * (1 / 2 : ℂ) * ((L' / l - 1) * (e * T))) + I * (r * (1 / 2 : ℂ) * ((conj L' / l - 1) * conj (e * T))) +
        (((r : ℂ) * (e * (T - S₀))).im : ℝ) + ((((r - 1 : ℝ) : ℂ) * (e * S₀)).im : ℝ) := by
      have a0 (z : ℂ) : ((z.im : ℝ) : ℂ) = -I * (z - conj z) / 2 := by rw [sub_conj]; push_cast; linear_combination (z.im : ℂ) * I_sq
      have a2 : (((r : ℂ) * (e * (T - S₀))).im : ℂ) = r * (-I * ((e * T) - conj (e * T)) / 2 - ((e * S₀).im : ℝ)) := by
        rw [← a0, im_ofReal_mul, mul_sub, sub_im]; push_cast; ring
      rw [a2, im_ofReal_mul, a0 Z, hcZ, hZ, map_mul]
      push_cast
      field_simp
      ring
    rw [e1]
    have n1 (z : ℂ) : ‖-I * z‖ = ‖z‖ ∧ ‖I * z‖ = ‖z‖ := by simp
    exact (norm_add₄_le).trans (le_trans (add_le_add (add_le_add (add_le_add ((n1 _).1.le.trans ho) ((n1 _).2.le.trans ho2)) ((pr _).2.trans hmain)) ((pr _).2.trans hlast)) hbound)

theorem sqrt_near_one {y η : ℝ} (hy : 0 < y) (h1 : y ≤ 1) (h2 : 1 - y ≤ η) (hη : η ≤ 1 / 4) : |√y - 1| ≤ 2 * η ∧ |√y⁻¹ - 1| ≤ 2 * η := by
  have hs := Real.sq_sqrt hy.le
  have h0 := Real.sqrt_pos.2 hy
  have h3 : √y ≤ 1 := Real.sqrt_le_one.2 h1
  have h4 : y ≤ √y := by nlinarith
  rw [Real.sqrt_inv]
  have h5 : 1 ≤ (√y)⁻¹ := (one_le_inv₀ h0).2 h3
  have h6 : (√y)⁻¹ - 1 = (1 - √y) / √y := by field_simp
  constructor
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), h6, div_le_iff₀ h0]; nlinarith

/-- `√k`, `1/√k` against `(2e^{πa})^{∓½}` for `a = ½μ²`, and against `1` for `a = −½μ²`; `η = e^{−½πμ²}`. -/
theorem pcfk_near {μ : ℝ} (hμ : 1 ≤ μ ^ 2) : Real.exp (-(π * μ ^ 2 / 2)) ≤ 1 / 4 ∧
    (∃ r : ℝ, |r - 1| ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) ∧ √(pcfk (1 / 2 * μ ^ 2)) = r * (2 ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)))) ∧
    (∃ r : ℝ, |r - 1| ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) ∧ √(pcfk (1 / 2 * μ ^ 2))⁻¹ = r * (2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2))) ∧
    |√(pcfk (-(1 / 2 * μ ^ 2))) - 1| ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) ∧ |√(pcfk (-(1 / 2 * μ ^ 2)))⁻¹ - 1| ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) := by
  have hπ := Real.pi_gt_three
  set E := Real.exp (-(π * μ ^ 2 / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 / 4 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h2 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
      rw [show (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) * (1 / 2) by norm_num, Real.exp_natCast_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3)
    have h3 : Real.exp (3 / 2) ≤ Real.exp (π * μ ^ 2 / 2) := Real.exp_le_exp.2 (by nlinarith)
    rw [hE, Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (h2.trans h3)
  have hEE : Real.exp (π * (1 / 2 * μ ^ 2)) = E⁻¹ := by rw [hE, ← Real.exp_neg]; congr 1; ring
  have hEE2 : Real.exp (π * -(1 / 2 * μ ^ 2)) = E := by rw [hE]; congr 1; ring
  refine ⟨hE1, ?_⟩
  have hP1 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)) = √(E / 2) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hE0.le two_pos.le, hE, ← Real.exp_mul, Real.rpow_neg two_pos.le, div_eq_mul_inv, mul_comm]; congr 2; ring
  have hP2 : (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) = √(E / 2)⁻¹ := by
    rw [Real.sqrt_inv, ← hP1, mul_inv, Real.rpow_neg two_pos.le, inv_inv, Real.exp_neg, inv_inv]
  obtain ⟨k0, -⟩ := dlmf_12_14_5 (1 / 2 * μ ^ 2)
  obtain ⟨k1, -, -⟩ := pcfk_facts (1 / 2 * μ ^ 2)
  obtain ⟨m0, -⟩ := dlmf_12_14_5 (-(1 / 2 * μ ^ 2))
  obtain ⟨m1, -, -⟩ := pcfk_facts (-(1 / 2 * μ ^ 2))
  rw [hEE] at k1
  rw [hEE2] at m1
  rw [hP1, hP2]
  generalize pcfk (1 / 2 * μ ^ 2) = K at *
  generalize pcfk (-(1 / 2 * μ ^ 2)) = L at *
  have k2 : 1 - K ^ 2 = 2 * E⁻¹ * K := by rw [← k1]; field_simp
  have m2 : 1 - L ^ 2 = 2 * E * L := by rw [← m1]; field_simp
  have k3 : K = (1 - K ^ 2) * (E / 2) := by rw [k2]; field_simp
  have k4 : K ^ 2 ≤ E := by
    have h1 : K ≤ E / 2 := by nlinarith [sq_nonneg K]
    nlinarith
  have hy0 : 0 < 1 - K ^ 2 := by rw [k2]; positivity
  obtain ⟨r1, r2⟩ := sqrt_near_one hy0 (by nlinarith [sq_nonneg K]) (by linarith) hE1
  obtain ⟨s1, s2⟩ := sqrt_near_one (y := L) m0 (by nlinarith) (by nlinarith) hE1
  refine ⟨⟨_, r1, ?_⟩, ⟨_, r2, ?_⟩, s1, s2⟩
  · rw [← Real.sqrt_mul hy0.le, ← k3]
  · rw [← Real.sqrt_mul (inv_nonneg.2 hy0.le), ← mul_inv, ← k3]

/-! ### The expansions -/

theorem exists_lgS_bound (P : ℕ → ℚ[X]) {b : ℂ} (hb : ‖b‖ = 1) (n : ℕ) (r : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : ℝ) (p : ℂ), 1 ≤ u → ‖p‖ ≤ r → ‖lgS P b n u p‖ ≤ M := by
  choose B hB0 hB using fun s => exists_aeval_bound (P s) r
  refine ⟨∑ s ∈ Finset.range n, B s, Finset.sum_nonneg fun s _ => hB0 s, fun u p hu hp => norm_sum_le_of_le _ fun s _ => ?_⟩
  rw [norm_div, norm_mul, norm_pow, hb, one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hu)).trans (hB s p hp)

/-- The expansions of `lgY`, `lgX` at the origin `z` of a half-line, and bounds for the sums. -/
theorem exists_ray_bound_complex {c : ℂ} (hc : c = I ∨ c = -I) {m : ℝ} (hm : 0 < m) (n : ℕ) : ∃ C M u₀ : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → pcfgc c μ ≠ 0 ∧ pcfl μ ≠ 0 ∧
    ‖conj (pcfl μ) / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) ∧ Real.exp (-(π * μ ^ 2 / 2)) ≤ n ! / (μ ^ 2) ^ n ∧
    ∀ z : ℂ, LGLineSlit c m z.im z.re →
    (‖lgY c (μ ^ 2) (pcfLG c μ) z / (lgH c μ * pcfgc c μ) - lgS lgQ (-c) n (μ ^ 2) (lgp c z)‖ ≤ C / (μ ^ 2) ^ n ∧
      ‖lgX c (μ ^ 2) (pcfLGD c μ) z / (lgH c μ * pcfgc c μ) - lgS (lgDer lgQ) (-c) n (μ ^ 2) (lgp c z)‖ ≤ C / (μ ^ 2) ^ n) ∧
    ‖lgS lgQ (-c) n (μ ^ 2) (lgp c z)‖ ≤ M ∧ ‖lgS (lgDer lgQ) (-c) n (μ ^ 2) (lgp c z)‖ ≤ M := by
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hbc : -c * c = 1 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨u₁, hu₁, h1⟩ := exists_pcfgc_two_sided hc
  obtain ⟨C, u₂, hC, hu₂, h2⟩ := exists_lgQ_bound_mul hbc hcn h1 (exists_pcfgc_bound hc) hm n
  obtain ⟨M₁, hM₁, h3⟩ := exists_lgS_bound lgQ (b := -c) (by rw [norm_neg, hcn]) n (1 + 1 / m)
  obtain ⟨M₂, hM₂, h4⟩ := exists_lgS_bound (lgDer lgQ) (b := -c) (by rw [norm_neg, hcn]) n (1 + 1 / m)
  obtain ⟨u₃, hu₃, h5⟩ := pcfl_conj_bound
  refine ⟨C, M₁ + M₂, max (max u₁ u₂) u₃, hC, by positivity, hu₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun μ hμ hu => ?_⟩
  have k1 : u₁ ≤ μ ^ 2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have k2 : u₂ ≤ μ ^ 2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have k3 : u₃ ≤ μ ^ 2 := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ μ ^ 2 := hu₁.trans k1
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hπ := Real.pi_gt_three
  obtain ⟨g1, g2⟩ := h5 μ hμ k3
  refine ⟨norm_pos_iff.1 (by linarith [(h1 μ hμ k1).1]), g1, g2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) zero_le_two),
    (Real.exp_le_exp.2 (by nlinarith)).trans (exp_neg_le_div_pow hμ2 n), fun z hL => ?_⟩
  have h6 := h2 μ hμ k2 _ _ hL _ le_rfl
  have h7 := hL _ le_rfl
  rw [re_add_im] at h6 h7
  have hp : ‖lgp c z‖ ≤ 1 + 1 / m := lgp_norm_sq_le hcn h7.1 hm ((le_mul_of_one_le_right hm.le (by nlinarith [sq_nonneg z.re])).trans h7.2.2)
  exact ⟨h6, (h3 _ _ hu1 hp).trans (by linarith), (h4 _ _ hu1 hp).trans (by linarith)⟩

/-- The case `z = te^{−πi/4}`, `t` real. -/
theorem exists_ray_bound {c : ℂ} (hc : c = I ∨ c = -I) {m : ℝ} (hm : 0 < m) (n : ℕ) : ∃ C M u₀ : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → pcfgc c μ ≠ 0 ∧ pcfl μ ≠ 0 ∧
    ‖conj (pcfl μ) / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) ∧ Real.exp (-(π * μ ^ 2 / 2)) ≤ n ! / (μ ^ 2) ^ n ∧
    ∀ t : ℝ, LGLineSlit c m (-(√2 / 2) * t) (√2 / 2 * t) →
    (‖lgY c (μ ^ 2) (pcfLG c μ) (pcwω * t) / (lgH c μ * pcfgc c μ) - lgS lgQ (-c) n (μ ^ 2) (lgp c (pcwω * t))‖ ≤ C / (μ ^ 2) ^ n ∧
      ‖lgX c (μ ^ 2) (pcfLGD c μ) (pcwω * t) / (lgH c μ * pcfgc c μ) - lgS (lgDer lgQ) (-c) n (μ ^ 2) (lgp c (pcwω * t))‖ ≤ C / (μ ^ 2) ^ n) ∧
    ‖lgS lgQ (-c) n (μ ^ 2) (lgp c (pcwω * t))‖ ≤ M ∧ ‖lgS (lgDer lgQ) (-c) n (μ ^ 2) (lgp c (pcwω * t))‖ ≤ M := by
  obtain ⟨C, M, u₀, hC, hM, hu, h⟩ := exists_ray_bound_complex hc hm n
  refine ⟨C, M, u₀, hC, hM, hu, fun μ hμ hu' => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h μ hμ hu'
  refine ⟨g1, g2, g3, g4, fun t hL => g5 (pcwω * t) ?_⟩
  have hpt : pcwω * t = ((√2 / 2 * t : ℝ) : ℂ) + ((-(√2 / 2) * t : ℝ) : ℂ) * I := by rw [pcwω_eq]; push_cast; ring
  rw [hpt, (re_im_add_mul_I _ _).1, (re_im_add_mul_I _ _).2]; exact hL

/-- **DLMF 12.14.27**: `σ = μ²ξ + ¼π`. -/
noncomputable def pcfσ (μ t : ℝ) : ℝ := μ ^ 2 * pcfξ t + 1 / 4 * π
/-- **DLMF 12.14.36**: `σ̄ = μ²ξ̄ + ¼π`. -/
noncomputable def pcfσb (μ t : ℝ) : ℝ := μ ^ 2 * pcfξb t + 1 / 4 * π

/-- `e^{iσ}(A + iB)`. -/
theorem exp_mul_split (σ A B : ℝ) : (cexp (σ * I) * ((A : ℂ) + I * B)).re = Real.cos σ * A - Real.sin σ * B ∧ (cexp (σ * I) * ((A : ℂ) + I * B)).im = Real.sin σ * A + Real.cos σ * B ∧
    (I * cexp (σ * I) * ((A : ℂ) + I * B)).re = -(Real.sin σ * A + Real.cos σ * B) ∧ (I * cexp (σ * I) * ((A : ℂ) + I * B)).im = Real.cos σ * A - Real.sin σ * B := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  generalize Real.cos σ = c
  generalize Real.sin σ = s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- `Z(½μ², μt√2)` and its derivative for `t > 1`. -/
theorem pcfZW_gt {μ t : ℝ} (hμ : 0 < μ) (ht : 1 < t) (hG : pcfgc (-I) μ ≠ 0) :
    pcfZW (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ) = pcfl μ * ((1 / (t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (pcfσ μ t * I) * (lgY (-I) (μ ^ 2) (pcfLG (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ)) ∧
    pcfZWD (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ) = pcfl μ * ((μ / √2 * (t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (I * cexp (pcfσ μ t * I)) * (lgX (-I) (μ ^ 2) (pcfLGD (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ)) := by
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨e1, e2, -⟩ := lgW_gt ht
  obtain ⟨n0, n1, n2⟩ := pcwε_facts
  have hq : (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne'
  obtain ⟨z1, z2⟩ := pcfZW_eq_lg (c := -I) (a := 1 / 2 * μ ^ 2) hμ (by push_cast; ring) t (by rw [e1]; exact mul_ne_zero n0 hq) _ hG
  have hE : cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(I * (pcfξ t : ℝ)) + π / 8))) * (Real.exp (π * μ ^ 2 / 8) : ℝ) * (I * pcwω) = cexp (pcfσ μ t * I) := by
    rw [← pcwω_facts.2.2.2.1, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, pcfσ]; congr 1; push_cast; ring
  rw [pcfZc_pos_a, e1, e2] at z1 z2
  constructor
  · rw [z1, ← hE, ← n1, ofReal_div, ofReal_one]
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(I * (pcfξ t : ℝ)) + π / 8))) = E1
    generalize lgY (-I) (μ ^ 2) (pcfLG (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ) = Y
    have n3 : cexp (π / 8 * I) = pcwε⁻¹ := eq_inv_of_mul_eq_one_right n2
    have n4 : I * pcwε ^ 2 = (pcwε ^ 2)⁻¹ := by rw [n1, pcwω_facts.2.2.1]
    rw [n3, n4]; field_simp
  · rw [z2, ← hE, ofReal_mul (μ / √2), ofReal_div]
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(I * (pcfξ t : ℝ)) + π / 8))) = E1
    generalize lgX (-I) (μ ^ 2) (pcfLGD (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ) = Y
    linear_combination (-((μ : ℂ) / (√2 : ℝ) * (pcfl μ * (Real.exp (π * μ ^ 2 / 8) : ℝ)) * pcwω * (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * E1 * Y)) * (n2 + I_sq)

/-- **DLMF 12.14.25, 12.14.26**, and the expansions of the derivatives: uniformly for `t ≥ 1 + δ`, with errors `O(μ^{−4n})`. -/
theorem dlmf_12_14_25_26 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, 1 + δ ≤ t →
    (∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (4 * n) ∧ (pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) = ((2 ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)) : ℝ) : ℂ) * pcfl μ / (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((Real.cos (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcA (2 * s) t / μ ^ (4 * s) - Real.sin (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcA (2 * s + 1) t / μ ^ (4 * s + 2) : ℝ) : ℂ) + ρ)) ∧
    (∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (4 * n) ∧ (pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) : ℂ) = ((2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) : ℝ) : ℂ) * pcfl μ / (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((Real.sin (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcA (2 * s) t / μ ^ (4 * s) + Real.cos (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcA (2 * s + 1) t / μ ^ (4 * s + 2) : ℝ) : ℂ) + ρ)) ∧
    (∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (4 * n) ∧ (pcfWDr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) = ((2 ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)) : ℝ) : ℂ) * pcfl μ * ((μ / √2 * (t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((-(Real.sin (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcB (2 * s) t / μ ^ (4 * s) + Real.cos (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcB (2 * s + 1) t / μ ^ (4 * s + 2)) : ℝ) : ℂ) + ρ)) ∧
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (4 * n) ∧ (-pcfWDr (1 / 2 * μ ^ 2) (-(μ * t * √2)) : ℂ) = ((2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) : ℝ) : ℂ) * pcfl μ * ((μ / √2 * (t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((Real.cos (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcB (2 * s) t / μ ^ (4 * s) - Real.sin (pcfσ μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcB (2 * s + 1) t / μ ^ (4 * s + 2) : ℝ) : ℂ) + ρ) := by
  have hm1 : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨C, M, u₀, hC, hM, hu₀, h⟩ := exists_ray_bound (c := -I) (Or.inr rfl) (m := min δ 1 / 12) (by positivity) (2 * n)
  refine ⟨6 * C + 6 * M * (2 * n)!, u₀, fun μ hμ hu t ht => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h μ hμ hu
  have hu1 : 1 ≤ μ ^ 2 := hu₀.trans hu
  have ht1 : 1 < t := by linarith
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := g5 t (lgLine_neg_I hm1 (min_le_right _ _) (Or.inl (by linarith [min_le_left δ 1])))
  rw [(lgW_gt ht1).2.2, neg_neg] at k1 k2 k3 k4
  rw [lgS_split (fun s => by rw [(lgQ_aeval_gt ht1 s).1])] at k1 k3
  rw [lgS_split (fun s => by rw [(lgQ_aeval_gt ht1 s).2])] at k2 k4
  obtain ⟨z1, z2⟩ := pcfZW_gt hμ ht1 g1
  obtain ⟨f1, ⟨r, f2, f3⟩, ⟨r', f4, f5⟩, -⟩ := pcfk_near hu1
  have hq := Real.rpow_pos_of_pos h0 (1 / 4)
  have hq1 : 0 < 1 / (t ^ 2 - 1) ^ (1 / 4 : ℝ) := by positivity
  have hq2 : 0 < μ / √2 * (t ^ 2 - 1) ^ (1 / 4 : ℝ) := by positivity
  have hs1 : ‖pcfl μ / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) := by rw [div_self g2, sub_self, norm_zero]; positivity
  have he1 := norm_exp_ofReal_mul_I (pcfσ μ t)
  have he2 : ‖I * cexp (pcfσ μ t * I)‖ = 1 := by rw [norm_mul, norm_I, one_mul, he1]
  have hE0 := (Real.exp_pos (-(π * μ ^ 2 / 2))).le
  have hfin : 6 * (C / (μ ^ 2) ^ (2 * n)) + 6 * M * Real.exp (-(π * μ ^ 2 / 2)) ≤ (6 * C + 6 * M * (2 * n)!) / μ ^ (4 * n) := by
    have e : (μ ^ 2) ^ (2 * n) = μ ^ (4 * n) := by rw [← pow_mul]; congr 1; ring
    rw [e] at g4 ⊢
    refine (add_le_add_right (mul_le_mul_of_nonneg_left g4 (by positivity)) _).trans_eq ?_
    ring
  have a1 := re_im_of_scaled g2 hq1 z1 he1 hs1 g3 k1 k3 f2 hE0 f1
  have a2 := re_im_of_scaled g2 hq1 z1 he1 hs1 g3 k1 k3 f4 hE0 f1
  have a3 := re_im_of_scaled g2 hq2 z2 he2 hs1 g3 k2 k4 f2 hE0 f1
  have a4 := re_im_of_scaled g2 hq2 z2 he2 hs1 g3 k2 k4 f4 hE0 f1
  have hk := (dlmf_12_14_5 (1 / 2 * μ ^ 2)).1
  have kk := (pcfk_facts (1 / 2 * μ ^ 2)).2.2
  obtain ⟨y1, y2⟩ := pcfZW_real (1 / 2 * μ ^ 2) (μ * t * √2)
  have x1 : √(pcfk (1 / 2 * μ ^ 2)) * (pcfZW (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ)).re = pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) := by rw [y1, (re_im_add_mul_I _ _).1]; linear_combination pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) * kk
  have x2 : √(pcfk (1 / 2 * μ ^ 2))⁻¹ * (pcfZW (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ)).im = pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) := by rw [y1, (re_im_add_mul_I _ _).2]; linear_combination pcfWr (1 / 2 * μ ^ 2) (-(μ * t * √2)) * kk
  have x3 : √(pcfk (1 / 2 * μ ^ 2)) * (pcfZWD (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ)).re = pcfWDr (1 / 2 * μ ^ 2) (μ * t * √2) := by rw [y2, (re_im_add_mul_I _ _).1]; linear_combination pcfWDr (1 / 2 * μ ^ 2) (μ * t * √2) * kk
  have x4 : √(pcfk (1 / 2 * μ ^ 2))⁻¹ * (pcfZWD (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ)).im = -pcfWDr (1 / 2 * μ ^ 2) (-(μ * t * √2)) := by rw [y2, (re_im_add_mul_I _ _).2]; linear_combination (-pcfWDr (1 / 2 * μ ^ 2) (-(μ * t * √2))) * kk
  rw [f3] at x1 x3
  rw [f5] at x2 x4
  obtain ⟨t1, t2, -, -⟩ := exp_mul_split (pcfσ μ t) (∑ s ∈ Finset.range n, (-1) ^ s * pcfcA (2 * s) t / μ ^ (4 * s)) (∑ s ∈ Finset.range n, (-1) ^ s * pcfcA (2 * s + 1) t / μ ^ (4 * s + 2))
  obtain ⟨-, -, t3, t4⟩ := exp_mul_split (pcfσ μ t) (∑ s ∈ Finset.range n, (-1) ^ s * pcfcB (2 * s) t / μ ^ (4 * s)) (∑ s ∈ Finset.range n, (-1) ^ s * pcfcB (2 * s + 1) t / μ ^ (4 * s + 2))
  rw [t1, t2] at a1 a2
  rw [t3, t4] at a3 a4
  have hqc : (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have hq2c : ((μ / √2 * (t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq2.ne'
  refine ⟨⟨_, a1.1.trans hfin, ?_⟩, ⟨_, a2.2.trans hfin, ?_⟩, ⟨_, a3.1.trans hfin, ?_⟩, ⟨_, a4.2.trans hfin, ?_⟩⟩
  · rw [add_sub_cancel, ← x1, ofReal_div, ofReal_one, ofReal_mul (r * _), ofReal_mul r]; field_simp
  · rw [add_sub_cancel, ← x2, ofReal_div, ofReal_one, ofReal_mul (r' * _), ofReal_mul r']; field_simp
  · rw [add_sub_cancel, ← x3, ofReal_mul (r * _), ofReal_mul r]; field_simp
  · rw [add_sub_cancel, ← ofReal_neg, ← x4, ofReal_mul (r' * _), ofReal_mul r']; field_simp

/-! ### `|t| ≤ 1 − δ` -/

theorem pcfZW_lt {μ t : ℝ} (hμ : 0 < μ) (ht : |t| < 1) (hG : pcfgc (-I) μ ≠ 0) :
    pcfZW (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ) = pcfl μ * ((Real.exp (μ ^ 2 * pcfη t) / (1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * 1 * (lgY (-I) (μ ^ 2) (pcfLG (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ)) ∧
    pcfZWD (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ) = pcfl μ * ((μ / √2 * (1 - t ^ 2) ^ (1 / 4 : ℝ) * Real.exp (μ ^ 2 * pcfη t) : ℝ) : ℂ) * (-1) * (lgX (-I) (μ ^ 2) (pcfLGD (-I) μ) (pcwω * t) / (lgH (-I) μ * pcfgc (-I) μ)) := by
  have h0 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  obtain ⟨e1, e2, -⟩ := lgW_lt ht
  obtain ⟨n0, n1, n2⟩ := pcwε_facts
  have hq : (((1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne'
  obtain ⟨z1, z2⟩ := pcfZW_eq_lg (c := -I) (a := 1 / 2 * μ ^ 2) hμ (by push_cast; ring) t (by rw [e1]; exact mul_ne_zero (inv_ne_zero n0) hq) _ hG
  have hE : cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(pcfη t : ℝ) + π / 8))) * (Real.exp (π * μ ^ 2 / 8) : ℝ) = (Real.exp (μ ^ 2 * pcfη t) : ℝ) := by
    rw [ofReal_exp, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have n3 : cexp (π / 8 * I) = pcwε⁻¹ := eq_inv_of_mul_eq_one_right n2
  rw [pcfZc_pos_a, e1, e2, n3] at z1 z2
  constructor
  · rw [z1, ofReal_div, ← hE]
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(pcfη t : ℝ) + π / 8))) = E1
    field_simp
  · rw [z2, ofReal_mul (μ / √2 * _), ofReal_mul (μ / √2), ofReal_div, ← hE, ← n1]
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(pcfη t : ℝ) + π / 8))) = E1
    field_simp

/-- **DLMF 12.14.31**, and the expansion of the derivative: uniformly for `|t| ≤ 1 − δ`, with `n` terms and errors `O(μ^{−2n})`. -/
theorem dlmf_12_14_31 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, |t| ≤ 1 - δ →
    (∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (2 * n) ∧ (pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) = pcfl μ * (Real.exp (μ ^ 2 * pcfη t) : ℝ) / ((2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) * (1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((∑ s ∈ Finset.range n, (-1) ^ s * pcfcAt s t / μ ^ (2 * s) : ℝ) : ℂ) + ρ)) ∧
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (2 * n) ∧ (pcfWDr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) = -(pcfl μ * ((μ / √2 * (1 - t ^ 2) ^ (1 / 4 : ℝ) * Real.exp (μ ^ 2 * pcfη t) : ℝ) : ℂ) / ((2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) : ℝ) : ℂ)) *
      (((∑ s ∈ Finset.range n, (-1) ^ s * pcfcBt s t / μ ^ (2 * s) : ℝ) : ℂ) + ρ) := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact ⟨0, 0, fun μ _ _ t ht => absurd (abs_nonneg t) (by linarith)⟩
  obtain ⟨C, M, u₀, hC, hM, hu₀, h⟩ := exists_ray_bound (c := -I) (Or.inr rfl) (m := δ / 12) (by positivity) n
  refine ⟨6 * C + 6 * M * n !, u₀, fun μ hμ hu t ht => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h μ hμ hu
  have hu1 : 1 ≤ μ ^ 2 := hu₀.trans hu
  have ht1 : |t| < 1 := by linarith
  have h0 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := g5 t (lgLine_neg_I hδ hδ1 (Or.inr ht))
  have hS (P : ℕ → ℚ[X]) (U : ℕ → ℝ) (hU : ∀ s, aeval (lgp 1 t) (P s) = I ^ s * (U s : ℝ)) : lgS P I n (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, (-1) ^ s * U s / μ ^ (2 * s) : ℝ) : ℂ) := by
    rw [lgS]; push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hU, ← mul_assoc, ← mul_pow, I_mul_I, ← pow_mul]
  rw [(lgW_lt ht1).2.2, neg_neg] at k1 k2 k3 k4
  rw [hS lgQ (fun s => pcfcAt s t) fun s => (lgQ_aeval_lt ht1 s).1] at k1 k3
  rw [hS (lgDer lgQ) (fun s => pcfcBt s t) fun s => (lgQ_aeval_lt ht1 s).2] at k2 k4
  obtain ⟨z1, z2⟩ := pcfZW_lt hμ ht1 g1
  obtain ⟨f1, ⟨r, f2, f3⟩, -⟩ := pcfk_near hu1
  have hq := Real.rpow_pos_of_pos h0 (1 / 4)
  have hE1 := Real.exp_pos (μ ^ 2 * pcfη t)
  have hq1 : 0 < Real.exp (μ ^ 2 * pcfη t) / (1 - t ^ 2) ^ (1 / 4 : ℝ) := by positivity
  have hq2 : 0 < μ / √2 * (1 - t ^ 2) ^ (1 / 4 : ℝ) * Real.exp (μ ^ 2 * pcfη t) := by positivity
  have hs1 : ‖pcfl μ / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) := by rw [div_self g2, sub_self, norm_zero]; positivity
  have hE0 := (Real.exp_pos (-(π * μ ^ 2 / 2))).le
  have hfin : 6 * (C / (μ ^ 2) ^ n) + 6 * M * Real.exp (-(π * μ ^ 2 / 2)) ≤ (6 * C + 6 * M * n !) / μ ^ (2 * n) := by
    rw [← pow_mul] at g4 ⊢
    refine (add_le_add_right (mul_le_mul_of_nonneg_left g4 (by positivity)) _).trans_eq ?_
    ring
  have a1 := (re_im_of_scaled g2 hq1 z1 norm_one hs1 g3 k1 k3 f2 hE0 f1).1
  have a3 := (re_im_of_scaled g2 hq2 z2 (by rw [norm_neg, norm_one]) hs1 g3 k2 k4 f2 hE0 f1).1
  have kk := (pcfk_facts (1 / 2 * μ ^ 2)).2.2
  obtain ⟨y1, y2⟩ := pcfZW_real (1 / 2 * μ ^ 2) (μ * t * √2)
  have x1 : √(pcfk (1 / 2 * μ ^ 2)) * (pcfZW (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ)).re = pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) := by rw [y1, (re_im_add_mul_I _ _).1]; linear_combination pcfWr (1 / 2 * μ ^ 2) (μ * t * √2) * kk
  have x3 : √(pcfk (1 / 2 * μ ^ 2)) * (pcfZWD (1 / 2 * μ ^ 2) (μ * t * √2 : ℝ)).re = pcfWDr (1 / 2 * μ ^ 2) (μ * t * √2) := by rw [y2, (re_im_add_mul_I _ _).1]; linear_combination pcfWDr (1 / 2 * μ ^ 2) (μ * t * √2) * kk
  rw [f3] at x1 x3
  rw [one_mul, ofReal_re] at a1
  rw [neg_one_mul, neg_re, ofReal_re] at a3
  have hP : (2 : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 4 * π * μ ^ 2)) = (2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2))⁻¹ := by rw [mul_inv, Real.rpow_neg two_pos.le, Real.exp_neg]
  have hP0 : (0 : ℝ) < 2 ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) := by positivity
  rw [hP] at x1 x3
  generalize (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (1 / 4 * π * μ ^ 2) = P at *
  have hPc : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hP0.ne'
  have hqc : (((1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have hEc : ((Real.exp (μ ^ 2 * pcfη t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hE1.ne'
  have hq2c : ((μ / √2 * (1 - t ^ 2) ^ (1 / 4 : ℝ) * Real.exp (μ ^ 2 * pcfη t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq2.ne'
  refine ⟨⟨_, a1.trans hfin, ?_⟩, ⟨_, (norm_neg _).le.trans (a3.trans hfin), ?_⟩⟩
  · rw [add_sub_cancel, ← x1, ofReal_div, ofReal_mul (r * _), ofReal_mul r, ofReal_mul P, ofReal_inv]; field_simp
  · rw [← x3, ofReal_mul (r * _), ofReal_mul r, ofReal_inv, ofReal_neg]; field_simp; ring

/-! ### Negative `a` -/

/-- `ūₛ(t)/(t² + 1)^{3s/2}`, `v̄ₛ(t)/(t² + 1)^{3s/2}` (12.10.27, 12.10.30), real-valued. -/
noncomputable def pcfcAb (s : ℕ) (t : ℝ) : ℝ := (pcfubP s t).re / (t ^ 2 + 1) ^ (3 / 2 * s : ℝ)
noncomputable def pcfcBb (s : ℕ) (t : ℝ) : ℝ := (pcfvbP s t).re / (t ^ 2 + 1) ^ (3 / 2 * s : ℝ)

/-- The terms of 12.14.34, 12.14.35. -/
theorem pcfcAb_eq (s : ℕ) (t : ℝ) : ((pcfcAb (2 * s) t : ℂ) = pcfubP (2 * s) t / ((t ^ 2 + 1) ^ (3 * s) : ℝ) ∧ (pcfcAb (2 * s + 1) t : ℂ) = pcfubP (2 * s + 1) t / ((t ^ 2 + 1) ^ (3 * s + 3 / 2 : ℝ) : ℝ)) ∧
    (pcfcBb (2 * s) t : ℂ) = pcfvbP (2 * s) t / ((t ^ 2 + 1) ^ (3 * s) : ℝ) ∧ (pcfcBb (2 * s + 1) t : ℂ) = pcfvbP (2 * s + 1) t / ((t ^ 2 + 1) ^ (3 * s + 3 / 2 : ℝ) : ℝ) := by
  have e1 : (t ^ 2 + 1) ^ (3 / 2 * ((2 * s : ℕ) : ℝ)) = (t ^ 2 + 1) ^ (3 * s) := by rw [← Real.rpow_natCast _ (3 * s)]; congr 1; push_cast; ring
  have e2 : (t ^ 2 + 1) ^ (3 / 2 * ((2 * s + 1 : ℕ) : ℝ)) = (t ^ 2 + 1) ^ (3 * s + 3 / 2 : ℝ) := by congr 1; push_cast; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [pcfcAb, e1, ofReal_div, ← (lgQ_aeval_bar t _).1.1]
  · rw [pcfcAb, e2, ofReal_div, ← (lgQ_aeval_bar t _).1.1]
  · rw [pcfcBb, e1, ofReal_div, ← (lgQ_aeval_bar t _).2.1]
  · rw [pcfcBb, e2, ofReal_div, ← (lgQ_aeval_bar t _).2.1]

theorem pcfcAb_neg (s : ℕ) (t : ℝ) : pcfcAb s (-t) = (-1) ^ s * pcfcAb s t ∧ pcfcBb s (-t) = (-1) ^ s * pcfcBb s t := by
  have hm : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have key (P : ℚ[X]) (hP : P.comp (-X) = (-1) ^ s * P) (U : ℝ → ℝ) (hU : ∀ t : ℝ, aeval ((t / √(t ^ 2 + 1) : ℝ) : ℂ) P = (-1) ^ s * (U t : ℝ)) : U (-t) = (-1) ^ s * U t := by
    have h1 := congrArg (aeval ((t / √(t ^ 2 + 1) : ℝ) : ℂ)) hP
    rw [Polynomial.aeval_comp] at h1
    simp only [map_neg, aeval_X, map_mul, map_pow, map_one] at h1
    have h2 := hU (-t)
    rw [neg_sq, neg_div, ofReal_neg, h1, hU t] at h2
    have h3 : ((U (-t) : ℝ) : ℂ) = (((-1) ^ s * U t : ℝ) : ℂ) := by push_cast; linear_combination (-(-1 : ℂ) ^ s) * h2 + ((-1) ^ s * (U t : ℂ) - (U (-t) : ℂ)) * hm
    exact_mod_cast h3
  exact ⟨key _ (lgQ_comp_neg s) (pcfcAb s) fun t => (lgQ_aeval_bar t s).1.2, key _ (lgDer_comp_neg s) (pcfcBb s) fun t => (lgQ_aeval_bar t s).2.2⟩

theorem pcfσb_neg (μ t : ℝ) : Real.cos (pcfσb μ (-t)) = Real.sin (pcfσb μ t) ∧ Real.sin (pcfσb μ (-t)) = Real.cos (pcfσb μ t) := by
  have h1 : pcfξb (-t) = -pcfξb t := by
    have h0 : 0 < t ^ 2 + 1 := by positivity
    have h2 : |t| < √(t ^ 2 + 1) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    have h3 : 0 < t + √(t ^ 2 + 1) := by linarith [neg_abs_le t]
    have h4 : -t + √(t ^ 2 + 1) = (t + √(t ^ 2 + 1))⁻¹ := eq_inv_of_mul_eq_one_left (by have := Real.sq_sqrt h0.le; linear_combination this)
    rw [pcfξb, pcfξb, neg_sq, h4, Real.log_inv]; ring
  have h2 : pcfσb μ (-t) = π / 2 - pcfσb μ t := by rw [pcfσb, pcfσb, h1]; ring
  rw [h2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; exact ⟨rfl, rfl⟩

theorem pcfZW_bar {μ : ℝ} (t : ℝ) (hμ : 0 < μ) (hG : pcfgc I μ ≠ 0) :
    pcfZW (-(1 / 2 * μ ^ 2)) (μ * t * √2 : ℝ) = conj (pcfl μ) * ((1 / (t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (pcfσb μ t * I) * (lgY I (μ ^ 2) (pcfLG I μ) (pcwω * t) / (lgH I μ * pcfgc I μ)) ∧
    pcfZWD (-(1 / 2 * μ ^ 2)) (μ * t * √2 : ℝ) = conj (pcfl μ) * ((μ / √2 * (t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (I * cexp (pcfσb μ t * I)) * (lgX I (μ ^ 2) (pcfLGD I μ) (pcwω * t) / (lgH I μ * pcfgc I μ)) := by
  have h0 : 0 < t ^ 2 + 1 := by positivity
  obtain ⟨e1, e2, -⟩ := lgW_I t
  obtain ⟨n0, n1, n2⟩ := pcwε_facts
  have hq : (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne'
  obtain ⟨z1, z2⟩ := pcfZW_eq_lg (c := I) (a := -(1 / 2 * μ ^ 2)) hμ (by push_cast; ring) t (by rw [e1]; exact mul_ne_zero n0 hq) _ hG
  have hE : cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(I * (pcfξb t : ℝ)) - π / 8))) * (Real.exp (-(π * μ ^ 2 / 8)) : ℝ) * (I * pcwω) = cexp (pcfσb μ t * I) := by
    rw [← pcwω_facts.2.2.2.1, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, pcfσb]; congr 1; push_cast; ring
  rw [pcfZc_neg_a hμ, e1, e2] at z1 z2
  constructor
  · rw [z1, ← hE, ← n1, ofReal_div, ofReal_one]
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(I * (pcfξb t : ℝ)) - π / 8))) = E1
    generalize lgY I (μ ^ 2) (pcfLG I μ) (pcwω * t) / (lgH I μ * pcfgc I μ) = Y
    have n3 : cexp (π / 8 * I) = pcwε⁻¹ := eq_inv_of_mul_eq_one_right n2
    have n4 : I * pcwε ^ 2 = (pcwε ^ 2)⁻¹ := by rw [n1, pcwω_facts.2.2.1]
    rw [n3, n4]; field_simp
  · rw [z2, ← hE, ofReal_mul (μ / √2), ofReal_div]
    generalize cexp (-(((μ ^ 2 : ℝ) : ℂ) * (-(I * (pcfξb t : ℝ)) - π / 8))) = E1
    generalize lgX I (μ ^ 2) (pcfLGD I μ) (pcwω * t) / (lgH I μ * pcfgc I μ) = Y
    linear_combination (-((μ : ℂ) / (√2 : ℝ) * (conj (pcfl μ) * (Real.exp (-(π * μ ^ 2 / 8)) : ℝ)) * pcwω * (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * E1 * Y)) * (n2 + I_sq)

/-- **DLMF 12.14.34, 12.14.35**: uniformly for `t ∈ ℝ`, with errors `O(μ^{−4n})`; `pcfcAb`, `pcfcBb` are the quotients in the sums (`pcfcAb_eq`). -/
theorem dlmf_12_14_34_35 (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ,
    (∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (4 * n) ∧ (pcfWr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℂ) = pcfl μ / (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((Real.cos (pcfσb μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcAb (2 * s) t / μ ^ (4 * s) - Real.sin (pcfσb μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcAb (2 * s + 1) t / μ ^ (4 * s + 2) : ℝ) : ℂ) + ρ)) ∧
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (4 * n) ∧ (pcfWDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℂ) = -(((μ / √2 : ℝ) : ℂ) * pcfl μ * (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
      (((Real.sin (pcfσb μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcBb (2 * s) t / μ ^ (4 * s) + Real.cos (pcfσb μ t) * ∑ s ∈ Finset.range n, (-1) ^ s * pcfcBb (2 * s + 1) t / μ ^ (4 * s + 2) : ℝ) : ℂ) + ρ) := by
  obtain ⟨C, M, u₀, hC, hM, hu₀, h⟩ := exists_ray_bound (c := I) (Or.inl rfl) (m := 1 / 2) (by positivity) (2 * n)
  refine ⟨6 * C + 6 * M * (2 * n)!, u₀, fun μ hμ hu => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h μ hμ hu
  have hu1 : 1 ≤ μ ^ 2 := hu₀.trans hu
  obtain ⟨f1, -, -, f2, f4⟩ := pcfk_near hu1
  have hE0 := (Real.exp_pos (-(π * μ ^ 2 / 2))).le
  have hs1 : ‖conj (conj (pcfl μ)) / pcfl μ - 1‖ ≤ 2 * Real.exp (-(π * μ ^ 2 / 2)) := by rw [conj_conj, div_self g2, sub_self, norm_zero]; positivity
  have hfin : 6 * (C / (μ ^ 2) ^ (2 * n)) + 6 * M * Real.exp (-(π * μ ^ 2 / 2)) ≤ (6 * C + 6 * M * (2 * n)!) / μ ^ (4 * n) := by
    have e : (μ ^ 2) ^ (2 * n) = μ ^ (4 * n) := by rw [← pow_mul]; congr 1; ring
    rw [e] at g4 ⊢
    refine (add_le_add_right (mul_le_mul_of_nonneg_left g4 (by positivity)) _).trans_eq ?_
    ring
  -- `t ≥ 0`: both `W(a, x)` and `W(a, −x)`
  have pos (t : ℝ) (ht : 0 ≤ t) := by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := g5 t (lgLine_I ht)
    have hI (s : ℕ) : (-I : ℂ) ^ s * (-1) ^ s = I ^ s := by rw [← mul_pow]; congr 1; ring
    rw [(lgW_I t).2.2] at k1 k2 k3 k4
    rw [lgS_split (U := fun s => pcfcAb s t) (fun s => by rw [(lgQ_aeval_bar t s).1.2, ← mul_assoc, hI, pcfcAb])] at k1 k3
    rw [lgS_split (U := fun s => pcfcBb s t) (fun s => by rw [(lgQ_aeval_bar t s).2.2, ← mul_assoc, hI, pcfcBb])] at k2 k4
    obtain ⟨z1, z2⟩ := pcfZW_bar t hμ g1
    have h0 : 0 < t ^ 2 + 1 := by positivity
    have hq := Real.rpow_pos_of_pos h0 (1 / 4)
    have hq1 : 0 < 1 / (t ^ 2 + 1) ^ (1 / 4 : ℝ) := by positivity
    have hq2 : 0 < μ / √2 * (t ^ 2 + 1) ^ (1 / 4 : ℝ) := by positivity
    have he1 := norm_exp_ofReal_mul_I (pcfσb μ t)
    have he2 : ‖I * cexp (pcfσb μ t * I)‖ = 1 := by rw [norm_mul, norm_I, one_mul, he1]
    have a1 := (re_im_of_scaled g2 hq1 z1 he1 g3 hs1 k1 k3 f2 hE0 f1).1
    have a2 := (re_im_of_scaled g2 hq1 z1 he1 g3 hs1 k1 k3 f4 hE0 f1).2
    have a3 := (re_im_of_scaled g2 hq2 z2 he2 g3 hs1 k2 k4 f2 hE0 f1).1
    have a4 := (re_im_of_scaled g2 hq2 z2 he2 g3 hs1 k2 k4 f4 hE0 f1).2
    have kk := (pcfk_facts (-(1 / 2 * μ ^ 2))).2.2
    obtain ⟨y1, y2⟩ := pcfZW_real (-(1 / 2 * μ ^ 2)) (μ * t * √2)
    have x1 : √(pcfk (-(1 / 2 * μ ^ 2))) * (pcfZW (-(1 / 2 * μ ^ 2)) (μ * t * √2 : ℝ)).re = pcfWr (-(1 / 2 * μ ^ 2)) (μ * t * √2) := by rw [y1, (re_im_add_mul_I _ _).1]; linear_combination pcfWr (-(1 / 2 * μ ^ 2)) (μ * t * √2) * kk
    have x2 : √(pcfk (-(1 / 2 * μ ^ 2)))⁻¹ * (pcfZW (-(1 / 2 * μ ^ 2)) (μ * t * √2 : ℝ)).im = pcfWr (-(1 / 2 * μ ^ 2)) (-(μ * t * √2)) := by rw [y1, (re_im_add_mul_I _ _).2]; linear_combination pcfWr (-(1 / 2 * μ ^ 2)) (-(μ * t * √2)) * kk
    have x3 : √(pcfk (-(1 / 2 * μ ^ 2))) * (pcfZWD (-(1 / 2 * μ ^ 2)) (μ * t * √2 : ℝ)).re = pcfWDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) := by rw [y2, (re_im_add_mul_I _ _).1]; linear_combination pcfWDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) * kk
    have x4 : √(pcfk (-(1 / 2 * μ ^ 2)))⁻¹ * (pcfZWD (-(1 / 2 * μ ^ 2)) (μ * t * √2 : ℝ)).im = -pcfWDr (-(1 / 2 * μ ^ 2)) (-(μ * t * √2)) := by rw [y2, (re_im_add_mul_I _ _).2]; linear_combination (-pcfWDr (-(1 / 2 * μ ^ 2)) (-(μ * t * √2))) * kk
    rw [← ofReal_mul, x1, (exp_mul_split _ _ _).1] at a1
    rw [← ofReal_mul, x2, (exp_mul_split _ _ _).2.1] at a2
    rw [← ofReal_mul, x3, (exp_mul_split _ _ _).2.2.1] at a3
    rw [← ofReal_mul, x4, (exp_mul_split _ _ _).2.2.2] at a4
    exact And.intro (And.intro (a1.trans hfin) (a2.trans hfin)) (And.intro (a3.trans hfin) (a4.trans hfin))
  have fin (t W x : ℝ) (h : ‖(W : ℂ) / (pcfl μ * ((1 / (t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) - (x : ℝ)‖ ≤ (6 * C + 6 * M * (2 * n)!) / μ ^ (4 * n)) :
      ∃ ρ : ℂ, ‖ρ‖ ≤ (6 * C + 6 * M * (2 * n)!) / μ ^ (4 * n) ∧ (W : ℂ) = pcfl μ / (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((x : ℝ) + ρ) := by
    have hqc : (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact ⟨_, h, by rw [add_sub_cancel, ofReal_div, ofReal_one]; field_simp⟩
  have fin' (t W x : ℝ) (h : ‖(W : ℂ) / (pcfl μ * ((μ / √2 * (t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) - ((-x : ℝ) : ℂ)‖ ≤ (6 * C + 6 * M * (2 * n)!) / μ ^ (4 * n)) :
      ∃ ρ : ℂ, ‖ρ‖ ≤ (6 * C + 6 * M * (2 * n)!) / μ ^ (4 * n) ∧ (W : ℂ) = -(((μ / √2 : ℝ) : ℂ) * pcfl μ * (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) * ((x : ℝ) + ρ) := by
    have hqc : (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hm : ((μ / √2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    refine ⟨_, (norm_neg _).le.trans h, ?_⟩
    rw [ofReal_mul (μ / √2), ofReal_neg]; field_simp; ring
  intro t
  rcases le_total 0 t with ht | ht
  · obtain ⟨⟨a1, -⟩, a3, -⟩ := pos t ht
    exact ⟨fin t _ _ a1, fin' t _ _ a3⟩
  · obtain ⟨⟨-, a2⟩, -, a4⟩ := pos (-t) (by linarith)
    obtain ⟨c1, c2⟩ := pcfσb_neg μ t
    have ev (s : ℕ) : pcfcAb (2 * s) (-t) = pcfcAb (2 * s) t ∧ pcfcBb (2 * s) (-t) = pcfcBb (2 * s) t := by
      rw [(pcfcAb_neg _ _).1, (pcfcAb_neg _ _).2, pow_mul]; norm_num
    have od (s : ℕ) : pcfcAb (2 * s + 1) (-t) = -pcfcAb (2 * s + 1) t ∧ pcfcBb (2 * s + 1) (-t) = -pcfcBb (2 * s + 1) t := by
      rw [(pcfcAb_neg _ _).1, (pcfcAb_neg _ _).2, pow_succ, pow_mul]; norm_num
    have e1 : -(μ * -t * √2) = μ * t * √2 := by ring
    rw [e1] at a2 a4
    simp only [ev, od, c1, c2, neg_sq, mul_neg, neg_div, Finset.sum_neg_distrib] at a2 a4
    refine ⟨fin t _ _ (by convert a2 using 3), fin' t _ _ ?_⟩
    rw [← norm_neg]
    convert a4 using 2
    push_cast; ring

end Azurite.DLMF
