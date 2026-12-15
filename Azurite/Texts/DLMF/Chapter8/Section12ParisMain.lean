/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12ParisRem

@[expose] public section

/-!
# DLMF 8.12.18: Paris's uniform expansion

For `δ ∈ (0, π/2]` and every `m` there are `C`, `X` such that for `|z| ≥ X`,
`|ph z| ≤ π/2 − δ`, with `χ = (z − a)/z^{1/2}`:

* **`dlmf_8_12_18_upper`** (`ℜ(z − a) ≥ 0`):
  `|Γ(a, z) − z^{a−1/2} e^{−z} (d(χ) ∑_{k≤m} A_k(χ) z^{−k/2} − ∑_{k≤m} B_k(χ) z^{−k/2})|
    ≤ C |z|^{−(m+1)/2} |z^{a−1/2} e^{−z}|`;
* **`dlmf_8_12_18_lower`** (`ℜ(z − a) ≤ 0`):
  `|γ(a, z) − z^{a−1/2} e^{−z} (d(−χ) ∑_{k≤m} A_k(χ) z^{−k/2} + ∑_{k≤m} B_k(χ) z^{−k/2})|
    ≤ C |z|^{−(m+1)/2} |z^{a−1/2} e^{−z}|`;
* **`dlmf_8_12_18`**: the same for `Q(a, z)` and `P(a, z)` (divide by `Γ(a)`).

The bounds are uniform in `a` (`B₀ = 0`, so the sums over `B_k` start at `k = 1` as in DLMF).

Proof: `Γ(a, z) = z^a e^{−z} J₊(z − a, z)` (DLMF 8.6.7) and `γ(a, z) = z^a e^{−z} J₋(a − z, z)`
(DLMF 8.6.3) with `J_ε(b, z) = ∫₀^∞ e^{−bτ − zτ²/2} e^{−z h(ετ)} dτ`; `parisJ_sub_parisSum_le`; the
moments `parisMoment_eq`; and the resummation `parisSum_eq` (with `(−z)ʲ z^{−(ℓ+2j+1)/2} =
(−1)ʲ z^{−(ℓ+1)/2}`, and `[t^{ℓ+2j}]hʲ = 0` for `j > ℓ`).
-/

open Complex Finset Filter Topology MeasureTheory Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The resummation -/

/-- **`parisSum` in closed form.** -/
theorem parisSum_eq (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    parisSum m ε b z = (z ^ (1 / 2 : ℂ))⁻¹ * ∑ ℓ ∈ range (m + 1),
      (ε : ℂ) ^ ℓ / (z ^ (1 / 2 : ℂ)) ^ ℓ * ∑ j ∈ range (ℓ + 1),
        (-1) ^ j * (assocStirling3 (ℓ + 2 * j) j : ℂ) *
          (parisP (ℓ + 2 * j) (b / z ^ (1 / 2 : ℂ)) * parisD (b / z ^ (1 / 2 : ℂ)) -
            parisQ (ℓ + 2 * j) (b / z ^ (1 / 2 : ℂ))) := by
  obtain ⟨hs2, hsre, -⟩ := cpow_half_props hz
  set s := z ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
  have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [parisSum, sum_comm, mul_sum]
  refine sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' := Finset.mem_range.mp hℓ
  rw [mul_sum, mul_sum]
  rw [← sum_subset (Finset.range_subset_range.mpr (by omega : ℓ + 1 ≤ m + 1)) (fun j _ hj => by
    have hj' : ℓ < j := by simpa [Finset.mem_range] using hj
    rw [hPowCoeff_eq_zero (by omega)]; simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [parisMoment_eq b hz, ← hs]
  have hj0 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hS : (assocStirling3 (ℓ + 2 * j) j : ℂ) =
      ((ℓ + 2 * j) ! : ℂ) * (hPowCoeff j (ℓ + 2 * j) : ℂ) / (j ! : ℂ) := by
    simp [assocStirling3]
  have hzj : (-z) ^ j = (-1) ^ j * s ^ (2 * j) := by rw [← hs2, neg_pow, pow_mul]
  have hεp : (ε : ℂ) ^ (ℓ + 2 * j) = (ε : ℂ) ^ ℓ := by rw [pow_add, pow_mul, hε2, one_pow, mul_one]
  rw [hS, hzj, hεp, show ℓ + 2 * j + 1 = 2 * j + (ℓ + 1) by ring, pow_add s (2 * j), pow_succ s ℓ]
  field_simp

/-! ### The sector -/

theorem sin_mul_norm_le_re {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {z : ℂ}
    (hz : |arg z| ≤ π / 2 - δ) : Real.sin δ * ‖z‖ ≤ z.re := by
  have h1 : Real.sin δ ≤ Real.cos (arg z) := by
    rw [← Real.cos_abs (arg z), ← Real.cos_pi_div_two_sub δ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz
  have h2 := Complex.norm_mul_cos_arg z
  nlinarith [norm_nonneg z]

theorem sqrt_pow_eq_rpow {A : ℝ} (hA : 0 < A) (n : ℕ) :
    (Real.sqrt A ^ n)⁻¹ = A ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_neg hA.le]
  congr 1; ring

theorem norm_sqrtC {z : ℂ} (hz : 0 < z.re) : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  obtain ⟨hs2, -, -⟩ := cpow_half_props hz
  rw [← Real.sqrt_sq (norm_nonneg (z ^ (1 / 2 : ℂ))), ← norm_pow, hs2]

/-! ### The two integral representations -/

theorem incGammaUpper_eq_parisJ (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    incGammaUpper a z = z ^ a * cexp (-z) * parisJ 1 (z - a) z := by
  have key : ∀ τ : ℝ, cexp (a * τ - z * Real.exp τ) = cexp (-z) *
      (parisKernel (z - a) z τ * cexp (-(z * ((parisH (1 * τ) : ℝ) : ℂ)))) := by
    intro τ
    simp only [parisKernel, one_mul, parisH]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [dlmf_8_6_7 a hz, parisJ, mul_assoc, ← integral_const_mul]
  simp only [key, integral_const_mul]

theorem incGammaLower_eq_parisJ {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaLower a z = z ^ a * cexp (-z) * parisJ (-1) (a - z) z := by
  have key : ∀ τ : ℝ, cexp (-(a * τ) - z * Real.exp (-τ)) = cexp (-z) *
      (parisKernel (a - z) z τ * cexp (-(z * ((parisH (-1 * τ) : ℝ) : ℂ)))) := by
    intro τ
    simp only [parisKernel, parisH]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [dlmf_8_6_3 ha z, parisJ, mul_assoc, ← integral_const_mul]
  simp only [key, integral_const_mul]

/-! ### The theorems -/

/-- **DLMF 8.12.18** for `Γ(a, z)`, `ℜ(z − a) ≥ 0`. -/
theorem dlmf_8_12_18_upper {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (m : ℕ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ a z : ℂ, X ≤ ‖z‖ → |arg z| ≤ π / 2 - δ → 0 ≤ (z - a).re →
      ‖incGammaUpper a z - z ^ (a - 1 / 2) * cexp (-z) *
          (parisD (parisChi a z) *
              ∑ k ∈ range (m + 1), parisA k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k -
            ∑ k ∈ range (m + 1), parisB k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k)‖ ≤
        C * ‖z‖ ^ (-((m : ℝ) + 1) / 2) * ‖z ^ (a - 1 / 2) * cexp (-z)‖ := by
  have hsδ0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨C, X, hC0, hX1, hmain⟩ := parisJ_sub_parisSum_le hsδ0 m
  refine ⟨C, X, hC0, fun a z hX harg hre => ?_⟩
  have hsec := sin_mul_norm_le_re hδ hδ' harg
  have hA0 : 0 < ‖z‖ := by linarith
  have hzre : 0 < z.re := lt_of_lt_of_le (by positivity) hsec
  have hz0 : z ≠ 0 := norm_pos_iff.mp hA0
  obtain ⟨hs2, hsre, -⟩ := cpow_half_props hzre
  have hχ : parisChi a z = (z - a) / z ^ (1 / 2 : ℂ) := rfl
  set s := z ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
  have hsn : ‖s‖ = Real.sqrt ‖z‖ := norm_sqrtC hzre
  have hr0 : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr hA0
  obtain ⟨-, hb⟩ := hmain 1 (Or.inl rfl) (z - a) z hre hX hsec
  have hpow : z ^ (a - 1 / 2) = z ^ a / s := by rw [cpow_sub _ _ hz0]
  have hsum : parisSum m 1 (z - a) z = s⁻¹ * (parisD (parisChi a z) *
      ∑ k ∈ range (m + 1), parisA k (parisChi a z) / s ^ k -
        ∑ k ∈ range (m + 1), parisB k (parisChi a z) / s ^ k) := by
    rw [parisSum_eq m (Or.inl rfl) _ hzre, ← hs, ← hχ]
    congr 1
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [parisA, parisB, sum_div, sum_div, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_one, one_pow]
    ring
  rw [incGammaUpper_eq_parisJ a hzre, hpow]
  have e : z ^ a * cexp (-z) * parisJ 1 (z - a) z - z ^ a / s * cexp (-z) *
      (parisD (parisChi a z) * ∑ k ∈ range (m + 1), parisA k (parisChi a z) / s ^ k -
        ∑ k ∈ range (m + 1), parisB k (parisChi a z) / s ^ k) =
      z ^ a / s * cexp (-z) * (s * (parisJ 1 (z - a) z - parisSum m 1 (z - a) z)) := by
    rw [hsum]; field_simp
  rw [e, norm_mul, norm_mul _ (_ - _), hsn, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc Real.sqrt ‖z‖ * ‖parisJ 1 (z - a) z - parisSum m 1 (z - a) z‖
      ≤ Real.sqrt ‖z‖ * (C / Real.sqrt ‖z‖ ^ (m + 2)) := by gcongr
    _ = C * (Real.sqrt ‖z‖ ^ (m + 1))⁻¹ := by rw [pow_succ _ (m + 1)]; field_simp
    _ = _ := by rw [sqrt_pow_eq_rpow hA0]; push_cast; ring_nf

/-- **DLMF 8.12.18** for `γ(a, z)`, `ℜ(z − a) ≤ 0`. -/
theorem dlmf_8_12_18_lower {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (m : ℕ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ a z : ℂ, X ≤ ‖z‖ → |arg z| ≤ π / 2 - δ → (z - a).re ≤ 0 →
      ‖incGammaLower a z - z ^ (a - 1 / 2) * cexp (-z) *
          (parisD (-parisChi a z) *
              ∑ k ∈ range (m + 1), parisA k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k +
            ∑ k ∈ range (m + 1), parisB k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k)‖ ≤
        C * ‖z‖ ^ (-((m : ℝ) + 1) / 2) * ‖z ^ (a - 1 / 2) * cexp (-z)‖ := by
  have hsδ0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨C, X, hC0, hX1, hmain⟩ := parisJ_sub_parisSum_le hsδ0 m
  refine ⟨C, X, hC0, fun a z hX harg hre => ?_⟩
  have hsec := sin_mul_norm_le_re hδ hδ' harg
  have hA0 : 0 < ‖z‖ := by linarith
  have hzre : 0 < z.re := lt_of_lt_of_le (by positivity) hsec
  have hare : 0 < a.re := by rw [Complex.sub_re] at hre; linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hA0
  obtain ⟨hs2, hsre, -⟩ := cpow_half_props hzre
  have hχ : parisChi a z = (z - a) / z ^ (1 / 2 : ℂ) := rfl
  set s := z ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
  have hsn : ‖s‖ = Real.sqrt ‖z‖ := norm_sqrtC hzre
  have hr0 : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr hA0
  obtain ⟨-, hb⟩ := hmain (-1) (Or.inr rfl) (a - z) z (by rw [Complex.sub_re] at hre ⊢; linarith)
    hX hsec
  have hpow : z ^ (a - 1 / 2) = z ^ a / s := by rw [cpow_sub _ _ hz0]
  have hχn : (a - z) / s = -parisChi a z := by rw [hχ]; ring
  have hsum : parisSum m (-1) (a - z) z = s⁻¹ * (parisD (-parisChi a z) *
      ∑ k ∈ range (m + 1), parisA k (parisChi a z) / s ^ k +
        ∑ k ∈ range (m + 1), parisB k (parisChi a z) / s ^ k) := by
    rw [parisSum_eq m (Or.inr rfl) _ hzre, ← hs, hχn]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [parisA, parisB, sum_div, sum_div, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [parisP_neg, parisQ_neg]
    have h1 : ((-1 : ℂ)) ^ ℓ * (-1) ^ (ℓ + 2 * j) = 1 := by
      rw [← pow_add, show ℓ + (ℓ + 2 * j) = 2 * (ℓ + j) by ring, pow_mul]; norm_num
    have h2 : ((-1 : ℂ)) ^ ℓ * (-1) ^ (ℓ + 2 * j + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, h1]; ring
    push_cast
    linear_combination ((-1) ^ j * (assocStirling3 (ℓ + 2 * j) j : ℂ) *
      parisP (ℓ + 2 * j) (parisChi a z) * parisD (-parisChi a z) / s ^ ℓ) * h1 -
      ((-1) ^ j * (assocStirling3 (ℓ + 2 * j) j : ℂ) *
      parisQ (ℓ + 2 * j) (parisChi a z) / s ^ ℓ) * h2
  rw [incGammaLower_eq_parisJ hare z, hpow]
  have e : z ^ a * cexp (-z) * parisJ (-1) (a - z) z - z ^ a / s * cexp (-z) *
      (parisD (-parisChi a z) * ∑ k ∈ range (m + 1), parisA k (parisChi a z) / s ^ k +
        ∑ k ∈ range (m + 1), parisB k (parisChi a z) / s ^ k) =
      z ^ a / s * cexp (-z) * (s * (parisJ (-1) (a - z) z - parisSum m (-1) (a - z) z)) := by
    rw [hsum]; field_simp
  rw [e, norm_mul, norm_mul _ (_ - _), hsn, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc Real.sqrt ‖z‖ * ‖parisJ (-1) (a - z) z - parisSum m (-1) (a - z) z‖
      ≤ Real.sqrt ‖z‖ * (C / Real.sqrt ‖z‖ ^ (m + 2)) := by gcongr
    _ = C * (Real.sqrt ‖z‖ ^ (m + 1))⁻¹ := by rw [pow_succ _ (m + 1)]; field_simp
    _ = _ := by rw [sqrt_pow_eq_rpow hA0]; push_cast; ring_nf

/-- **DLMF 8.12.18**: Paris's expansion of `Q(a, z)` (`ℜ(z − a) ≥ 0`) and `P(a, z)`
(`ℜ(z − a) ≤ 0`), as `z → ∞` in `|ph z| ≤ π/2 − δ`, uniformly in `a`. -/
theorem dlmf_8_12_18 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (m : ℕ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ a z : ℂ, X ≤ ‖z‖ → |arg z| ≤ π / 2 - δ →
      (0 ≤ (z - a).re →
        ‖incGammaQ a z - z ^ (a - 1 / 2) * cexp (-z) / Gamma a *
            (parisD (parisChi a z) *
                ∑ k ∈ range (m + 1), parisA k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k -
              ∑ k ∈ range (m + 1), parisB k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k)‖ ≤
          C * ‖z‖ ^ (-((m : ℝ) + 1) / 2) * ‖z ^ (a - 1 / 2) * cexp (-z) / Gamma a‖) ∧
      ((z - a).re ≤ 0 →
        ‖incGammaP a z - z ^ (a - 1 / 2) * cexp (-z) / Gamma a *
            (parisD (-parisChi a z) *
                ∑ k ∈ range (m + 1), parisA k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k +
              ∑ k ∈ range (m + 1), parisB k (parisChi a z) / (z ^ (1 / 2 : ℂ)) ^ k)‖ ≤
          C * ‖z‖ ^ (-((m : ℝ) + 1) / 2) * ‖z ^ (a - 1 / 2) * cexp (-z) / Gamma a‖) := by
  obtain ⟨C1, X1, hC1, h1⟩ := dlmf_8_12_18_upper hδ hδ' m
  obtain ⟨C2, X2, hC2, h2⟩ := dlmf_8_12_18_lower hδ hδ' m
  refine ⟨max C1 C2, max X1 X2, le_max_of_le_left hC1, fun a z hX harg => ⟨fun hre => ?_,
    fun hre => ?_⟩⟩
  · have h := h1 a z ((le_max_left _ _).trans hX) harg hre
    rw [incGammaQ, norm_div, ← mul_div_assoc,
      show ∀ u v w : ℂ, u / Gamma a - v / Gamma a * w = (u - v * w) / Gamma a from
        fun u v w => by ring, norm_div]
    refine div_le_div_of_nonneg_right (h.trans ?_) (norm_nonneg _)
    gcongr
    exact le_max_left _ _
  · have h := h2 a z ((le_max_right _ _).trans hX) harg hre
    rw [incGammaP, norm_div, ← mul_div_assoc,
      show ∀ u v w : ℂ, u / Gamma a - v / Gamma a * w = (u - v * w) / Gamma a from
        fun u v w => by ring, norm_div]
    refine div_le_div_of_nonneg_right (h.trans ?_) (norm_nonneg _)
    gcongr
    exact le_max_right _ _

end Azurite.DLMF
