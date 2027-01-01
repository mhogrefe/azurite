/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Elem

@[expose] public section

/-!
# DLMF §12.10(vi): the size of `𝒜ₛ(t)` as `t → ∞`

DLMF states "`𝒜ₛ(t) = O(1)` or `O(t^{−2})` according as `s` is even or odd". The two cases are interchanged (and `s = 0` is an exception): `uₛ` has degree at most `3s`, and at most `3s − 2` for
even `s ≥ 2`, so that `𝒜ₛ(t) = O(1)` for odd `s` and `O(t^{−2})` for even `s ≥ 2` (`exists_pcfcA_le`); and `𝒜₁(t) → 1/24` is not `O(t^{−2})` (`pcfcA_erratum`).
-/

open Filter Topology Polynomial

namespace Azurite.DLMF

theorem abs_aeval_le_pow {P : ℚ[X]} {d : ℕ} (hd : P.natDegree ≤ d) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → |aeval t P| ≤ B * t ^ d := by
  refine ⟨∑ i ∈ Finset.range (d + 1), |(P.coeff i : ℝ)|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t ht => ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Algebra.smul_def, eq_ratCast, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < t)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (abs_nonneg _)

theorem pcfcA_le_of_degree {s k : ℕ} (hk : k ≤ 3 * s) (hd : (pcfuP s).natDegree ≤ 3 * s - k) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 1 + δ ≤ t → |pcfcA s t| ≤ C / t ^ k := by
  obtain ⟨B, hB0, hB⟩ := abs_aeval_le_pow hd
  set c := 1 - 1 / (1 + δ) ^ 2 with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos, div_lt_one (by positivity)]; nlinarith
  refine ⟨B / c ^ (3 / 2 * s : ℝ), fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h1 : c * t ^ 2 ≤ t ^ 2 - 1 := by
    have h2 : 1 ≤ 1 / (1 + δ) ^ 2 * t ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ (by positivity) ht 2
    rw [hc]; linarith
  have h3 : c ^ (3 / 2 * s : ℝ) * t ^ (3 * s) ≤ (t ^ 2 - 1) ^ (3 / 2 * s : ℝ) := by
    refine Eq.trans_le ?_ (Real.rpow_le_rpow (by positivity) h1 (by positivity))
    rw [Real.mul_rpow hc0.le (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast t (3 * s)]
    congr 2; push_cast; ring
  have hcp : 0 < c ^ (3 / 2 * s : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hb : 0 < c ^ (3 / 2 * s : ℝ) * t ^ (3 * s) := by positivity
  rw [pcfcA, abs_div, abs_of_pos (hb.trans_le h3)]
  refine (div_le_div₀ (by positivity) (hB t (by linarith)) hb h3).trans_eq ?_
  have e : t ^ (3 * s) = t ^ (3 * s - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [e]; field_simp

/-- The corrected statement: `𝒜ₛ(t) = O(1)` for every `s`, and `O(t^{−2})` for even `s ≥ 2`. -/
theorem exists_pcfcA_le (s : ℕ) {δ : ℝ} (hδ : 0 < δ) : (∃ C : ℝ, ∀ t : ℝ, 1 + δ ≤ t → |pcfcA s t| ≤ C) ∧
    (Even s → s ≠ 0 → ∃ C : ℝ, ∀ t : ℝ, 1 + δ ≤ t → |pcfcA s t| ≤ C / t ^ 2) := by
  refine ⟨?_, fun h h0 => pcfcA_le_of_degree (by omega) ((pcfuP_degree s).2.2 h h0).1 hδ⟩
  simpa using pcfcA_le_of_degree (k := 0) (Nat.zero_le _) (pcfuP_degree s).1 hδ

/-- `𝒜₁(t) → 1/24` as `t → ∞`. -/
theorem tendsto_pcfcA_one : Tendsto (pcfcA 1) atTop (𝓝 (1 / 24)) := by
  have h0 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have h1 : Tendsto (fun t : ℝ => (1 - 6 * (t ^ 2)⁻¹) / 24 / (1 - (t ^ 2)⁻¹) ^ (3 / 2 : ℝ)) atTop (𝓝 ((1 - 6 * 0) / 24 / (1 - 0) ^ (3 / 2 : ℝ))) :=
    (((h0.const_mul 6).const_sub 1).div_const 24).div ((h0.const_sub 1).rpow_const (Or.inr (by norm_num))) (by norm_num)
  have h2 : ((1 - 6 * 0) / 24 / (1 - 0) ^ (3 / 2 : ℝ) : ℝ) = 1 / 24 := by norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have hq : 0 < 1 - (t ^ 2)⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht two_ne_zero)
  have e : (t ^ 2 - 1) ^ (3 / 2 * (1 : ℕ) : ℝ) = t ^ 3 * (1 - (t ^ 2)⁻¹) ^ (3 / 2 : ℝ) := by
    rw [show t ^ 2 - 1 = t ^ 2 * (1 - (t ^ 2)⁻¹) by field_simp, Nat.cast_one, mul_one, Real.mul_rpow (by positivity) hq.le, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast t 3]
    norm_num
  have hp := Real.rpow_pos_of_pos hq (3 / 2)
  rw [pcfcA, e, dlmf_12_10_9.2.1]
  simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, eq_ratCast]
  push_cast
  generalize (1 - (t ^ 2)⁻¹) ^ (3 / 2 : ℝ) = x at hp
  field_simp

/-- The statement as printed fails for `s = 1`: `𝒜₁(t)` is not `O(t^{−2})`. -/
theorem pcfcA_erratum : ¬ (pcfcA 1 =O[atTop] fun t : ℝ => t ^ (-2 : ℤ)) := fun h => by
  have h0 : Tendsto (fun t : ℝ => t ^ (-2 : ℤ)) atTop (𝓝 0) := tendsto_zpow_atTop_zero (by norm_num)
  have := tendsto_nhds_unique tendsto_pcfcA_one (h.trans_tendsto h0)
  norm_num at this

end Azurite.DLMF
