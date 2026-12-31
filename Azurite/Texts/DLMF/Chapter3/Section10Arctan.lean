/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter3.Section10Series
public import Azurite.Texts.DLMF.Chapter4.Section24
public import Azurite.Texts.DLMF.Chapter4.Section25
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# DLMF §3.10(ii): the example `arctan z`

Converting the Maclaurin series 4.24.3 by 3.10.4–3.10.5 gives a continued fraction which converges for the same `z` as the series, `|z| ≤ 1`, `z ≠ ±i`
(`z ≠ 0` for `aₙ ≠ 0`), whereas the continued fraction 4.25.4 converges on the whole plane without the branch cuts (`dlmf_3_10_ii_arctan`).
-/

open Complex Filter Topology Finset

namespace Azurite.DLMF

/-- The terms `(−1)ᵏz^{2k+1}/(2k + 1)` of 4.24.3. -/
noncomputable def arctanTerm (z : ℂ) (k : ℕ) : ℂ := (-1) ^ k * z ^ (2 * k + 1) / (2 * k + 1)

theorem two_mul_natCast_add_one_ne (k : ℕ) : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)

theorem norm_arctanTerm (z : ℂ) (k : ℕ) : ‖arctanTerm z k‖ = ‖z‖ ^ (2 * k + 1) / (2 * k + 1) := by
  rw [arctanTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, show (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) by push_cast; rfl,
    Complex.norm_natCast]
  push_cast; rfl

/-- The series 4.24.3 diverges for `|z| > 1`: its terms are unbounded below by `(|z| − 1)`. -/
theorem arctan_series_diverges {z : ℂ} (hz : 1 < ‖z‖) (L : ℂ) : ¬Tendsto (fun K => ∑ k ∈ range (K + 1), arctanTerm z k) atTop (𝓝 L) := by
  intro h
  have h0 : Tendsto (fun K => arctanTerm z (K + 1)) atTop (𝓝 0) := by
    have h1 := (h.comp (tendsto_add_atTop_nat 1)).sub h
    rw [sub_self] at h1
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply]
    rw [sum_range_succ _ (K + 1), add_sub_cancel_left]
  have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 h0).eventually_lt_const (sub_pos.2 hz)
  obtain ⟨K, hK⟩ := h2.exists
  rw [norm_arctanTerm, div_lt_iff₀ (by positivity)] at hK
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ ‖z‖ - 1 by linarith) (2 * (K + 1) + 1)
  rw [add_sub_cancel] at hB
  push_cast at hB hK
  linarith

/-- The series 4.24.3 diverges at `z = ±i`, where it is `±i∑1/(2k + 1)`. -/
theorem arctan_series_diverges_I {z : ℂ} (hz : z = I ∨ z = -I) (L : ℂ) : ¬Tendsto (fun K => ∑ k ∈ range (K + 1), arctanTerm z k) atTop (𝓝 L) := by
  intro h
  have hsq : z ^ 2 = -1 := by rcases hz with rfl | rfl <;> simp
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hsq
  have e (k : ℕ) : arctanTerm z k = z * ((1 / (2 * k + 1) : ℝ) : ℂ) := by
    have : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [arctanTerm, pow_succ, pow_mul, hsq]; push_cast
    linear_combination z / (2 * k + 1) * this
  have h1 := (continuous_re.tendsto _).comp (h.const_mul z⁻¹)
  have h2 : Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (1 / (2 * (k : ℝ) + 1))) atTop (𝓝 (z⁻¹ * L).re) := by
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply, e]
    rw [← mul_sum, inv_mul_cancel_left₀ hz0, ← ofReal_sum, ofReal_re]
  have h3 : Summable fun k : ℕ => (1 / (2 * (k : ℝ) + 1)) :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).2 ((tendsto_add_atTop_iff_nat 1).1 h2)).summable
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 ?_)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h3.mul_left 2)
  rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; linarith

/-- **DLMF §3.10(ii)**, the example `arctan z`, `z ≠ 0`. The continued fraction 3.10.5 of the series 4.24.3 has `aₙ ≠ 0`; its convergents converge if and
only if `|z| ≤ 1`, `z ≠ ±i`, then to `arctan z`. The continued fraction 4.25.4 converges to `arctan z` for every `z` off the branch cuts. -/
theorem dlmf_3_10_ii_arctan {z : ℂ} (hz : z ≠ 0) : IsCF (eulerA (arctanTerm z)) ∧
    ((∃ L, Tendsto (fun n => cfA (eulerA (arctanTerm z)) (eulerB (arctanTerm z)) n / cfB (eulerA (arctanTerm z)) (eulerB (arctanTerm z)) n) atTop (𝓝 L)) ↔
      ‖z‖ ≤ 1 ∧ z ≠ I ∧ z ≠ -I) ∧
    (‖z‖ ≤ 1 → z ≠ I → z ≠ -I → Tendsto (fun n => cfA (eulerA (arctanTerm z)) (eulerB (arctanTerm z)) n / cfB (eulerA (arctanTerm z)) (eulerB (arctanTerm z)) n)
      atTop (𝓝 (arctanD z))) ∧
    (z ∈ arctanCut → Tendsto (fun r => cfA (arctanCFa z) (lg2b z) r / cfB (arctanCFa z) (lg2b z) r) atTop (𝓝 (arctanD z))) := by
  have hu : ∀ n, 1 ≤ n → arctanTerm z n ≠ 0 := fun n _ =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hz)) (two_mul_natCast_add_one_ne n)
  have hc : (fun n => cfA (eulerA (arctanTerm z)) (eulerB (arctanTerm z)) n / cfB (eulerA (arctanTerm z)) (eulerB (arctanTerm z)) n) =
      fun n => ∑ k ∈ range (n + 1), arctanTerm z k := funext fun n => (dlmf_3_10_4 hu n).2.2
  have hlim (h1 : ‖z‖ ≤ 1) (h2 : z ≠ I) (h3 : z ≠ -I) : Tendsto (fun n => ∑ k ∈ range (n + 1), arctanTerm z k) atTop (𝓝 (arctanD z)) :=
    (dlmf_4_24_3 h1 h2 h3).comp (tendsto_add_atTop_nat 1)
  rw [hc]
  refine ⟨eulerA_ne_zero hu, ⟨fun ⟨L, hL⟩ => ⟨?_, fun h => arctan_series_diverges_I (Or.inl h) L hL, fun h => arctan_series_diverges_I (Or.inr h) L hL⟩,
    fun h => ⟨_, hlim h.1 h.2.1 h.2.2⟩⟩, hlim, fun h => (dlmf_4_25_4 h).2⟩
  by_contra h
  exact arctan_series_diverges (not_le.1 h) L hL

end Azurite.DLMF
