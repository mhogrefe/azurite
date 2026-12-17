/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9Zeros
public import Azurite.Texts.DLMF.Chapter9.Section8NemesBound
public import Azurite.Texts.DLMF.Chapter9.Section8NemesBoundD
public import Azurite.Texts.DLMF.Chapter9.Section3
public import Azurite.Texts.DLMF.Chapter9.Section8Mono
public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes

@[expose] public section

/-!
# DLMF §9.9(i)–(iii): the real zeros of `Ai`, `Ai′`, `Bi`, `Bi′`

The phases `θ`, `ϕ` of §9.8 (`Ai = M sin θ`, `Bi = M cos θ`, `Ai′ = N sin ϕ`, `Bi′ = N cos ϕ`) are
strictly decreasing on `(−∞, 0]` (`θ′ = −1/(πM²)`, `ϕ′ = x/(πN²)`), start at `θ(0) = π/6`,
`ϕ(0) = −π/6` and tend to `+∞` (9.8.22, 9.8.23). The zeros are therefore

  `a_k = θ⁻¹(kπ)`, `b_k = θ⁻¹((k − ½)π)`, `a′_k = ϕ⁻¹((k − 1)π)`, `b′_k = ϕ⁻¹((k − ½)π)`

(inverses on `(−∞, 0]`), which is 9.9.1–9.9.2 by construction; on `x ≥ 0` the four functions
do not vanish (`Ai > 0`, `Ai′ < 0`, `Bi, Bi′ > 0`). 9.9.3–9.9.4 follow from the Wronskian 9.2.7,
9.9.5 from the derivative of the inverse function.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Signs on `x ≥ 0` -/

theorem airyAi_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < Airy.Ai x := by
  have h := airyAi_ne_zero (z₀ := (x : ℂ)) (Or.inl (by simpa using hx))
  rw [airyAi_ofReal, Ne, ofReal_eq_zero] at h
  exact lt_of_le_of_ne (airyAi_nonneg' hx) (Ne.symm h)

theorem airyBi_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < Airy.Bi x := by
  have h := airyBi_ge hx
  have := Airy.c₁_pos; have := Airy.c₂_pos
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [Airy.Bi_zero] at h
  nlinarith [mul_nonneg (mul_nonneg hs.le Airy.c₂_pos.le) hx]

theorem airyBiD_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < Airy.BiD x := by
  have h := airyBiD_ge hx
  rw [Airy.BiD_zero] at h
  have := Airy.c₂_pos
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

/-! ### The phases -/

theorem airyTheta_pos (x : ℝ) : 0 < airyTheta x := by
  rcases le_or_gt x 0 with hx | hx
  · have := airyTheta_strictAnti.antitone hx
    rw [airyTheta_zero] at this
    linarith [Real.pi_pos]
  · by_contra hc
    push Not at hc
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hx.le continuous_airyTheta.continuousOn
      (show (0 : ℝ) ∈ Icc (airyTheta x) (airyTheta 0) from
        ⟨hc, by rw [airyTheta_zero]; positivity⟩)
    have h := dlmf_9_8_1 c
    rw [hc2, Real.sin_zero, mul_zero] at h
    exact (airyAi_pos_of_nonneg hc1.1).ne' h

theorem airyPhi_strictMonoOn : StrictMonoOn airyPhi (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_airyPhi.continuousOn fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [deriv_airyPhi]
  have := airyN_pos x
  positivity

theorem airyPhi_ge (x : ℝ) : -(π / 6) ≤ airyPhi x := by
  rw [← airyPhi_zero]
  rcases le_or_gt x 0 with hx | hx
  · exact airyPhi_strictAntiOn.antitoneOn hx (le_refl _) hx
  · exact airyPhi_strictMonoOn.monotoneOn (le_refl _) hx.le hx.le

theorem airyPhi_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : airyPhi x < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hx continuous_airyPhi.continuousOn
    (show (0 : ℝ) ∈ Icc (airyPhi 0) (airyPhi x) from
      ⟨by rw [airyPhi_zero]; linarith [Real.pi_pos], hc⟩)
  have h := dlmf_9_8_5 c
  rw [hc2, Real.sin_zero, mul_zero] at h
  exact (airyAiD_neg_of_nonneg hc1.1).ne h

theorem one_le_rpow_three_halves {t : ℝ} (ht : 1 ≤ t) : t ≤ t ^ (3 / 2 : ℝ) := by
  calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

/-- `θ(x) ≥ π/4 + (27/32)(2/3)|x|^{3/2}` for `x ≤ −1` (9.8.22 with one term). -/
theorem airyTheta_ge {x : ℝ} (hx : x ≤ -1) :
    π / 4 + 27 / 32 * (2 / 3 * (-x) ^ (3 / 2 : ℝ)) ≤ airyTheta x := by
  have h := (dlmf_9_8_22_bound (by linarith : x < 0) 0).2
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, zero_add, pow_one,
    airyThetaCoeff_vals.1] at h
  have h1 : (1 : ℝ) ≤ (-x) ^ 3 := one_le_pow₀ (by linarith)
  have hx0 : 0 ≤ -x := by linarith
  have hξ : 0 ≤ 2 / 3 * (-x) ^ (3 / 2 : ℝ) := by positivity
  have h2 : 2 / 3 * (-x) ^ (3 / 2 : ℝ) * (5 / 32) / (-x) ^ 3 ≤ 2 / 3 * (-x) ^ (3 / 2 : ℝ) * (5 / 32) :=
    div_le_self (by positivity) h1
  linarith

/-- `ϕ(x) ≥ −π/4 + (2/3)|x|^{3/2}` for `x < 0` (9.8.23 with no terms). -/
theorem airyPhi_ge_neg {x : ℝ} (hx : x < 0) : -(π / 4) + 2 / 3 * (-x) ^ (3 / 2 : ℝ) ≤ airyPhi x := by
  have h := (dlmf_9_8_23_bound hx 0).1
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, pow_zero, one_mul] at h
  linarith

theorem exists_airyTheta_ge (s : ℝ) : ∃ x ≤ 0, s ≤ airyTheta x := by
  refine ⟨-(4 * max s 1 + 4), by linarith [le_max_right s 1], ?_⟩
  have hx : -(4 * max s 1 + 4) ≤ -1 := by linarith [le_max_right s 1]
  have h := airyTheta_ge hx
  rw [neg_neg] at h
  have h1 : 4 * max s 1 + 4 ≤ (4 * max s 1 + 4) ^ (3 / 2 : ℝ) :=
    one_le_rpow_three_halves (by linarith [le_max_right s 1])
  linarith [le_max_left s 1, Real.pi_pos]

theorem exists_airyPhi_ge (s : ℝ) : ∃ x ≤ 0, s ≤ airyPhi x := by
  refine ⟨-(2 * max s 1 + 2), by linarith [le_max_right s 1], ?_⟩
  have h := airyPhi_ge_neg (x := -(2 * max s 1 + 2)) (by linarith [le_max_right s 1])
  rw [neg_neg] at h
  have h1 : 2 * max s 1 + 2 ≤ (2 * max s 1 + 2) ^ (3 / 2 : ℝ) :=
    one_le_rpow_three_halves (by linarith [le_max_right s 1])
  linarith [le_max_left s 1, le_max_right s 1, Real.pi_lt_four]

/-! ### Inverting a decreasing function on `(−∞, 0]` -/

open Classical in
/-- The solution `x ≤ 0` of `f(x) = s` (junk `0` if there is none). -/
noncomputable def invIic (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if h : ∃ x ≤ 0, f x = s then h.choose else 0

section Inverse

variable {f : ℝ → ℝ} (hf : Continuous f) (hanti : StrictAntiOn f (Iic 0))
  (hgrow : ∀ s, ∃ x ≤ 0, s ≤ f x)

include hf hgrow in
theorem exists_eq_of_ge {s : ℝ} (hs : f 0 ≤ s) : ∃ x ≤ 0, f x = s := by
  obtain ⟨x₀, hx₀, hfx⟩ := hgrow s
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx₀ hf.continuousOn (show s ∈ Icc (f 0) (f x₀) from
    ⟨hs, hfx⟩)
  exact ⟨c, hc.2, hfc⟩

include hf hgrow in
theorem invIic_spec {s : ℝ} (hs : f 0 ≤ s) : invIic f s ≤ 0 ∧ f (invIic f s) = s := by
  have h := exists_eq_of_ge hf hgrow hs
  rw [invIic, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

include hf hanti hgrow in
theorem eq_invIic {s x : ℝ} (hx : x ≤ 0) (hfx : f x = s) : x = invIic f s := by
  have hs : f 0 ≤ s := by rw [← hfx]; exact hanti.antitoneOn hx (le_refl _) hx
  have h := invIic_spec hf hgrow hs
  exact hanti.injOn hx h.1 (by rw [hfx, h.2])

include hf hanti hgrow in
theorem invIic_lt {s s' : ℝ} (hs : f 0 ≤ s) (hss : s < s') : invIic f s' < invIic f s := by
  have h1 := invIic_spec hf hgrow hs
  have h2 := invIic_spec hf hgrow (hs.trans hss.le)
  by_contra hc
  push Not at hc
  have := hanti.antitoneOn h1.1 h2.1 hc
  rw [h1.2, h2.2] at this
  linarith

include hf hgrow in
theorem invIic_neg {s : ℝ} (hs : f 0 < s) : invIic f s < 0 := by
  have h := invIic_spec hf hgrow hs.le
  rcases h.1.lt_or_eq with h0 | h0
  · exact h0
  · rw [h0] at h; linarith [h.2]

end Inverse

theorem airyTheta_strictAntiOn : StrictAntiOn airyTheta (Iic 0) := airyTheta_strictAnti.strictAntiOn _

/-! ### The zeros -/

/-- `a_k`, the `k`th negative zero of `Ai` (`θ(a_k) = kπ`). -/
noncomputable def airyZeroA (k : ℕ) : ℝ := invIic airyTheta (k * π)

/-- `b_k`, the `k`th negative zero of `Bi` (`θ(b_k) = (k − ½)π`). -/
noncomputable def airyZeroB (k : ℕ) : ℝ := invIic airyTheta ((k - 1 / 2) * π)

/-- `a′_k`, the `k`th negative zero of `Ai′` (`ϕ(a′_k) = (k − 1)π`). -/
noncomputable def airyZeroAD (k : ℕ) : ℝ := invIic airyPhi ((k - 1) * π)

/-- `b′_k`, the `k`th negative zero of `Bi′` (`ϕ(b′_k) = (k − ½)π`). -/
noncomputable def airyZeroBD (k : ℕ) : ℝ := invIic airyPhi ((k - 1 / 2) * π)

theorem one_le_cast_of_le {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ k := by exact_mod_cast hk

section Zeros

variable {k : ℕ} (hk : 1 ≤ k)
include hk

theorem airyZeroA_spec : airyZeroA k < 0 ∧ airyTheta (airyZeroA k) = k * π := by
  have hk' := one_le_cast_of_le hk
  have hs : airyTheta 0 < k * π := by rw [airyTheta_zero]; nlinarith [Real.pi_pos]
  exact ⟨invIic_neg continuous_airyTheta exists_airyTheta_ge hs,
    (invIic_spec continuous_airyTheta exists_airyTheta_ge hs.le).2⟩

theorem airyZeroB_spec : airyZeroB k < 0 ∧ airyTheta (airyZeroB k) = (k - 1 / 2) * π := by
  have hk' := one_le_cast_of_le hk
  have hs : airyTheta 0 < (k - 1 / 2) * π := by rw [airyTheta_zero]; nlinarith [Real.pi_pos]
  exact ⟨invIic_neg continuous_airyTheta exists_airyTheta_ge hs,
    (invIic_spec continuous_airyTheta exists_airyTheta_ge hs.le).2⟩

theorem airyZeroAD_spec : airyZeroAD k < 0 ∧ airyPhi (airyZeroAD k) = (k - 1) * π := by
  have hk' := one_le_cast_of_le hk
  have hs : airyPhi 0 < (k - 1) * π := by
    rw [airyPhi_zero]; nlinarith [Real.pi_pos]
  exact ⟨invIic_neg continuous_airyPhi exists_airyPhi_ge hs,
    (invIic_spec continuous_airyPhi exists_airyPhi_ge hs.le).2⟩

theorem airyZeroBD_spec : airyZeroBD k < 0 ∧ airyPhi (airyZeroBD k) = (k - 1 / 2) * π := by
  have hk' := one_le_cast_of_le hk
  have hs : airyPhi 0 < (k - 1 / 2) * π := by
    rw [airyPhi_zero]; nlinarith [Real.pi_pos]
  exact ⟨invIic_neg continuous_airyPhi exists_airyPhi_ge hs,
    (invIic_spec continuous_airyPhi exists_airyPhi_ge hs.le).2⟩

end Zeros

/-! ### §9.9(i): these are all the real zeros, all negative, increasing in modulus -/

theorem airyAi_eq_zero_iff (x : ℝ) : Airy.Ai x = 0 ↔ ∃ k, 1 ≤ k ∧ x = airyZeroA k := by
  constructor
  · intro h
    have hx : x < 0 := by
      by_contra hc; push Not at hc; exact (airyAi_pos_of_nonneg hc).ne' h
    rw [dlmf_9_8_1, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (airyM_pos x).ne'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    have hpos := airyTheta_pos x
    rw [← hn] at hpos
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := pos_of_mul_pos_left hpos Real.pi_pos.le
      exact_mod_cast this
    refine ⟨n.toNat, by omega, eq_invIic continuous_airyTheta airyTheta_strictAntiOn
      exists_airyTheta_ge hx.le ?_⟩
    rw [← hn]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  · rintro ⟨k, hk, rfl⟩
    rw [dlmf_9_8_1, (airyZeroA_spec hk).2, Real.sin_nat_mul_pi, mul_zero]

theorem airyBi_eq_zero_iff (x : ℝ) : Airy.Bi x = 0 ↔ ∃ k, 1 ≤ k ∧ x = airyZeroB k := by
  constructor
  · intro h
    have hx : x < 0 := by
      by_contra hc; push Not at hc; exact (airyBi_pos_of_nonneg hc).ne' h
    rw [dlmf_9_8_2, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (airyM_pos x).ne'
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 h
    have hpos := airyTheta_pos x
    rw [hn] at hpos
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) < 2 * n + 1 := by
        have := Real.pi_pos
        by_contra hc; push Not at hc
        have : (2 * n + 1) * π / 2 ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num); nlinarith
        linarith
      have : (-1 : ℝ) < n := by linarith
      exact_mod_cast (show (-1 : ℤ) < n by exact_mod_cast this)
    refine ⟨n.toNat + 1, by omega, eq_invIic continuous_airyTheta airyTheta_strictAntiOn
      exists_airyTheta_ge hx.le ?_⟩
    have hc : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    rw [hn]; push_cast; rw [hc]; ring
  · rintro ⟨k, hk, rfl⟩
    rw [dlmf_9_8_2, (airyZeroB_spec hk).2]
    have : Real.cos ((k - 1 / 2) * π) = 0 := by
      rw [Real.cos_eq_zero_iff]
      exact ⟨k - 1, by push_cast [Nat.cast_sub hk]; ring⟩
    rw [this, mul_zero]

theorem airyAiD_eq_zero_iff (x : ℝ) : Airy.AiD x = 0 ↔ ∃ k, 1 ≤ k ∧ x = airyZeroAD k := by
  constructor
  · intro h
    have hx : x ≤ 0 := by
      by_contra hc; push Not at hc; exact (airyAiD_neg_of_nonneg hc.le).ne h
    rw [dlmf_9_8_5, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (airyN_pos x).ne'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    have hge := airyPhi_ge x
    rw [← hn] at hge
    have hn0 : 0 ≤ n := by
      have : (-1 : ℝ) < n := by
        by_contra hc; push Not at hc
        nlinarith [Real.pi_pos]
      exact_mod_cast (show (-1 : ℤ) < n by exact_mod_cast this)
    refine ⟨n.toNat + 1, by omega, eq_invIic continuous_airyPhi airyPhi_strictAntiOn
      exists_airyPhi_ge hx ?_⟩
    have hc : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    rw [← hn]; push_cast; rw [hc]; ring
  · rintro ⟨k, hk, rfl⟩
    rw [dlmf_9_8_5, (airyZeroAD_spec hk).2]
    have : Real.sin ((k - 1) * π) = 0 := by
      rw [show ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hk]; ring,
        Real.sin_nat_mul_pi]
    rw [this, mul_zero]

theorem airyBiD_eq_zero_iff (x : ℝ) : Airy.BiD x = 0 ↔ ∃ k, 1 ≤ k ∧ x = airyZeroBD k := by
  constructor
  · intro h
    have hx : x < 0 := by
      by_contra hc; push Not at hc; exact (airyBiD_pos_of_nonneg hc).ne' h
    rw [dlmf_9_8_6, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (airyN_pos x).ne'
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 h
    have hge := airyPhi_ge x
    rw [hn] at hge
    have hn0 : 0 ≤ n := by
      have : (-1 : ℝ) < n := by
        by_contra hc; push Not at hc
        nlinarith [Real.pi_pos]
      exact_mod_cast (show (-1 : ℤ) < n by exact_mod_cast this)
    refine ⟨n.toNat + 1, by omega, eq_invIic continuous_airyPhi airyPhi_strictAntiOn
      exists_airyPhi_ge hx.le ?_⟩
    have hc : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    rw [hn]; push_cast; rw [hc]; ring
  · rintro ⟨k, hk, rfl⟩
    rw [dlmf_9_8_6, (airyZeroBD_spec hk).2]
    have : Real.cos ((k - 1 / 2) * π) = 0 := by
      rw [Real.cos_eq_zero_iff]
      exact ⟨k - 1, by push_cast [Nat.cast_sub hk]; ring⟩
    rw [this, mul_zero]

/-- The zeros are arranged in ascending order of absolute value. -/
theorem airyZeroA_lt_succ {k : ℕ} (hk : 1 ≤ k) : airyZeroA (k + 1) < airyZeroA k := by
  have hs : airyTheta 0 ≤ k * π := by
    rw [airyTheta_zero]; nlinarith [Real.pi_pos, one_le_cast_of_le hk]
  exact invIic_lt continuous_airyTheta airyTheta_strictAntiOn exists_airyTheta_ge hs
    (by push_cast; nlinarith [Real.pi_pos])

theorem airyZeroB_lt_succ {k : ℕ} (hk : 1 ≤ k) : airyZeroB (k + 1) < airyZeroB k := by
  have hs : airyTheta 0 ≤ (k - 1 / 2) * π := by
    rw [airyTheta_zero]; nlinarith [Real.pi_pos, one_le_cast_of_le hk]
  exact invIic_lt continuous_airyTheta airyTheta_strictAntiOn exists_airyTheta_ge hs
    (by push_cast; nlinarith [Real.pi_pos])

theorem airyZeroAD_lt_succ {k : ℕ} (hk : 1 ≤ k) : airyZeroAD (k + 1) < airyZeroAD k := by
  have hs : airyPhi 0 ≤ (k - 1) * π := by
    rw [airyPhi_zero]; nlinarith [Real.pi_pos, one_le_cast_of_le hk]
  exact invIic_lt continuous_airyPhi airyPhi_strictAntiOn exists_airyPhi_ge hs
    (by push_cast; nlinarith [Real.pi_pos])

theorem airyZeroBD_lt_succ {k : ℕ} (hk : 1 ≤ k) : airyZeroBD (k + 1) < airyZeroBD k := by
  have hs : airyPhi 0 ≤ (k - 1 / 2) * π := by
    rw [airyPhi_zero]; nlinarith [Real.pi_pos, one_le_cast_of_le hk]
  exact invIic_lt continuous_airyPhi airyPhi_strictAntiOn exists_airyPhi_ge hs
    (by push_cast; nlinarith [Real.pi_pos])

/-! ### §9.9(ii) -/

/-- **DLMF 9.9.1**: `θ(a_k) = ϕ(a′_{k+1}) = kπ`. -/
theorem dlmf_9_9_1 {k : ℕ} (hk : 1 ≤ k) :
    airyTheta (airyZeroA k) = k * π ∧ airyPhi (airyZeroAD (k + 1)) = k * π := by
  refine ⟨(airyZeroA_spec hk).2, ?_⟩
  rw [(airyZeroAD_spec (by omega : 1 ≤ k + 1)).2]; push_cast; ring

/-- **DLMF 9.9.2**: `θ(b_k) = ϕ(b′_k) = (k − ½)π`. -/
theorem dlmf_9_9_2 {k : ℕ} (hk : 1 ≤ k) :
    airyTheta (airyZeroB k) = (k - 1 / 2) * π ∧ airyPhi (airyZeroBD k) = (k - 1 / 2) * π :=
  ⟨(airyZeroB_spec hk).2, (airyZeroBD_spec hk).2⟩

theorem airy_wronskian_real (x : ℝ) :
    Airy.Ai x * Airy.BiD x - Airy.AiD x * Airy.Bi x = 1 / π := by
  have h := dlmf_9_2_7 (x : ℂ)
  rw [airyAi_ofReal, airyBiD_ofReal, airyAiD_ofReal, airyBi_ofReal] at h
  exact_mod_cast h

theorem cos_nat_mul_pi' (k : ℕ) : Real.cos (k * π) = (-1) ^ k := by
  rw [Real.cos_nat_mul_pi]

theorem sin_nat_sub_half_mul_pi {k : ℕ} (hk : 1 ≤ k) :
    Real.sin ((k - 1 / 2) * π) = (-1) ^ (k - 1) := by
  rw [show ((k : ℝ) - 1 / 2) * π = ((k - 1 : ℕ) : ℝ) * π + π / 2 by
    push_cast [Nat.cast_sub hk]; ring, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

theorem recip_of_wronskian {X N s : ℝ} (E : X * N * s = 1 / π) (hs : s ^ 2 = 1) :
    X * (π * N) = s := by
  have h : X * N * s * π = 1 := by rw [E]; field_simp
  linear_combination s * h + (-(X * π * N)) * hs

/-- **DLMF 9.9.3**: `Ai′(a_k) = (−1)^{k−1}/(πM(a_k))`, `Bi′(b_k) = (−1)^{k−1}/(πM(b_k))`. -/
theorem dlmf_9_9_3 {k : ℕ} (hk : 1 ≤ k) :
    Airy.AiD (airyZeroA k) = (-1) ^ (k - 1) / (π * airyM (airyZeroA k)) ∧
      Airy.BiD (airyZeroB k) = (-1) ^ (k - 1) / (π * airyM (airyZeroB k)) := by
  have hπ := Real.pi_pos
  constructor
  · have hW := airy_wronskian_real (airyZeroA k)
    have hA : Airy.Ai (airyZeroA k) = 0 := (airyAi_eq_zero_iff _).2 ⟨k, hk, rfl⟩
    have hB : Airy.Bi (airyZeroA k) = airyM (airyZeroA k) * (-1) ^ k := by
      rw [dlmf_9_8_2, (airyZeroA_spec hk).2, cos_nat_mul_pi']
    have hM := airyM_pos (airyZeroA k)
    rw [hA, hB, zero_mul, zero_sub] at hW
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ] at hW ⊢
    rw [eq_div_iff (by positivity)]
    have h1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact recip_of_wronskian (by linear_combination hW) h1
  · have hW := airy_wronskian_real (airyZeroB k)
    have hB : Airy.Bi (airyZeroB k) = 0 := (airyBi_eq_zero_iff _).2 ⟨k, hk, rfl⟩
    have hA : Airy.Ai (airyZeroB k) = airyM (airyZeroB k) * (-1) ^ (k - 1) := by
      rw [dlmf_9_8_1, (airyZeroB_spec hk).2, sin_nat_sub_half_mul_pi hk]
    have hM := airyM_pos (airyZeroB k)
    rw [hA, hB, mul_zero, sub_zero] at hW
    rw [eq_div_iff (by positivity)]
    have h1 : ((-1 : ℝ) ^ (k - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact recip_of_wronskian (by linear_combination hW) h1

/-- **DLMF 9.9.4**: `Ai(a′_k) = (−1)^{k−1}/(πN(a′_k))`, `Bi(b′_k) = (−1)^k/(πN(b′_k))`. -/
theorem dlmf_9_9_4 {k : ℕ} (hk : 1 ≤ k) :
    Airy.Ai (airyZeroAD k) = (-1) ^ (k - 1) / (π * airyN (airyZeroAD k)) ∧
      Airy.Bi (airyZeroBD k) = (-1) ^ k / (π * airyN (airyZeroBD k)) := by
  have hπ := Real.pi_pos
  constructor
  · have hW := airy_wronskian_real (airyZeroAD k)
    have hA : Airy.AiD (airyZeroAD k) = 0 := (airyAiD_eq_zero_iff _).2 ⟨k, hk, rfl⟩
    have hB : Airy.BiD (airyZeroAD k) = airyN (airyZeroAD k) * (-1) ^ (k - 1) := by
      rw [dlmf_9_8_6, (airyZeroAD_spec hk).2, show ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) by
        push_cast [Nat.cast_sub hk]; ring, cos_nat_mul_pi']
    have hN := airyN_pos (airyZeroAD k)
    rw [hA, hB, zero_mul, sub_zero] at hW
    rw [eq_div_iff (by positivity)]
    have h1 : ((-1 : ℝ) ^ (k - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact recip_of_wronskian (by linear_combination hW) h1
  · have hW := airy_wronskian_real (airyZeroBD k)
    have hB : Airy.BiD (airyZeroBD k) = 0 := (airyBiD_eq_zero_iff _).2 ⟨k, hk, rfl⟩
    have hA : Airy.AiD (airyZeroBD k) = airyN (airyZeroBD k) * (-1) ^ (k - 1) := by
      rw [dlmf_9_8_5, (airyZeroBD_spec hk).2, sin_nat_sub_half_mul_pi hk]
    have hN := airyN_pos (airyZeroBD k)
    rw [hA, hB, mul_zero, zero_sub] at hW
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ] at hW ⊢
    rw [eq_div_iff (by positivity)]
    have h1 : ((-1 : ℝ) ^ j * -1) ^ 2 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; norm_num
    exact recip_of_wronskian (by linear_combination hW) h1

/-! ### §9.9(iii): `k` as a continuous variable -/

section InverseCont

variable {f : ℝ → ℝ} (hf : Continuous f) (hanti : StrictAntiOn f (Iic 0))
  (hgrow : ∀ s, ∃ x ≤ 0, s ≤ f x)

include hf hanti hgrow in
theorem continuousAt_invIic {t : ℝ} (ht : f 0 < t) : ContinuousAt (invIic f) t := by
  have hs := invIic_spec hf hgrow ht.le
  have hneg := invIic_neg hf hgrow ht
  set g := invIic f with hg
  have hgy : ∀ᶠ y in 𝓝 t, f 0 ≤ y ∧ g y ≤ 0 ∧ f (g y) = y := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact ⟨hy.le, (invIic_spec hf hgrow hy.le).1, (invIic_spec hf hgrow hy.le).2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set a' := max a (g t - 1) with ha'
    have ha'1 : a' < g t := max_lt ha (by linarith)
    have ha'0 : a' ≤ 0 := by linarith
    have hfa : t < f a' := by
      have := hanti ha'0 hs.1 ha'1; rw [hs.2] at this; exact this
    filter_upwards [hgy, gt_mem_nhds hfa] with y ⟨hy0, hyg, hyf⟩ hy
    by_contra hc
    push Not at hc
    have : f a' ≤ f (g y) := hanti.antitoneOn hyg ha'0 (hc.trans (le_max_left _ _))
    linarith
  · set b' := (g t + min b 0) / 2 with hb'
    have hm : g t < min b 0 := lt_min hb hneg
    have hb'1 : g t < b' := by rw [hb']; linarith
    have hb'2 : b' < b := by rw [hb']; linarith [min_le_left b 0]
    have hb'0 : b' ≤ 0 := by rw [hb']; linarith [min_le_right b 0]
    have hfb : f b' < t := by
      have := hanti hs.1 hb'0 hb'1; rw [hs.2] at this; exact this
    filter_upwards [hgy, lt_mem_nhds hfb] with y ⟨hy0, hyg, hyf⟩ hy
    by_contra hc
    push Not at hc
    have : f (g y) ≤ f b' := hanti.antitoneOn hb'0 hyg (hb'2.le.trans hc)
    linarith

end InverseCont

/-- `a(k) = θ⁻¹(kπ)` for real `k` (`a(k) = a_k` at integers). -/
noncomputable def airyZeroACont (s : ℝ) : ℝ := invIic airyTheta (s * π)

/-- `a′(k) = ϕ⁻¹((k − 1)π)` for real `k`. -/
noncomputable def airyZeroADCont (s : ℝ) : ℝ := invIic airyPhi ((s - 1) * π)

theorem hasDerivAt_airyZeroACont {s : ℝ} (hs : 1 / 6 < s) :
    HasDerivAt airyZeroACont (-(π ^ 2 * airyM (airyZeroACont s) ^ 2)) s := by
  have hπ := Real.pi_pos
  have ht : airyTheta 0 < s * π := by rw [airyTheta_zero]; nlinarith
  have hc : ContinuousAt airyZeroACont s :=
    (continuousAt_invIic continuous_airyTheta airyTheta_strictAntiOn exists_airyTheta_ge ht).comp
      (f := fun y : ℝ => y * π) (x := s) (by fun_prop)
  have hM := airyM_pos (airyZeroACont s)
  have hd := (hasDerivAt_airyTheta (airyZeroACont s)).div_const π
  have hne : -1 / (π * airyM (airyZeroACont s) ^ 2) / π ≠ 0 := by
    have : 0 < π * airyM (airyZeroACont s) ^ 2 := by positivity
    exact div_ne_zero (div_ne_zero (by norm_num) this.ne') hπ.ne'
  have h := HasDerivAt.of_local_left_inverse hc hd hne (by
    filter_upwards [lt_mem_nhds hs] with y hy
    have hty : airyTheta 0 ≤ y * π := by rw [airyTheta_zero]; nlinarith
    rw [airyZeroACont, (invIic_spec continuous_airyTheta exists_airyTheta_ge hty).2]
    field_simp)
  convert h using 1
  field_simp

theorem hasDerivAt_airyZeroADCont {s : ℝ} (hs : 5 / 6 < s) :
    HasDerivAt airyZeroADCont (π ^ 2 * airyN (airyZeroADCont s) ^ 2 / airyZeroADCont s) s := by
  have hπ := Real.pi_pos
  have ht : airyPhi 0 < (s - 1) * π := by rw [airyPhi_zero]; nlinarith
  have hc : ContinuousAt airyZeroADCont s :=
    (continuousAt_invIic continuous_airyPhi airyPhi_strictAntiOn exists_airyPhi_ge ht).comp
      (f := fun y : ℝ => (y - 1) * π) (x := s) (by fun_prop)
  have hneg := invIic_neg continuous_airyPhi exists_airyPhi_ge ht
  have hN := airyN_pos (airyZeroADCont s)
  have hd := ((hasDerivAt_airyPhi (airyZeroADCont s)).div_const π).add_const 1
  have hne : airyZeroADCont s / (π * airyN (airyZeroADCont s) ^ 2) / π ≠ 0 := by
    have : 0 < π * airyN (airyZeroADCont s) ^ 2 := by positivity
    exact div_ne_zero (div_ne_zero hneg.ne this.ne') hπ.ne'
  have h := HasDerivAt.of_local_left_inverse hc hd hne (by
    filter_upwards [lt_mem_nhds hs] with y hy
    have hty : airyPhi 0 ≤ (y - 1) * π := by rw [airyPhi_zero]; nlinarith
    rw [airyZeroADCont, (invIic_spec continuous_airyPhi exists_airyPhi_ge hty).2]
    field_simp; ring)
  convert h using 1
  have hz : airyZeroADCont s ≠ 0 := hneg.ne
  field_simp

theorem rpow_sq_neg_half {a : ℝ} (ha : 0 < a) : (a ^ 2) ^ (-(1 / 2) : ℝ) = 1 / a := by
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le, one_div]

/-- **DLMF 9.9.5**: with `k` a continuous variable, `Ai′(a_k) = (−1)^{k−1}(−da_k/dk)^{−1/2}` and
`Ai(a′_k) = (−1)^{k−1}(a′_k da′_k/dk)^{−1/2}`. -/
theorem dlmf_9_9_5 {k : ℕ} (hk : 1 ≤ k) :
    Airy.AiD (airyZeroA k) = (-1) ^ (k - 1) * (-deriv airyZeroACont k) ^ (-(1 / 2) : ℝ) ∧
      Airy.Ai (airyZeroAD k) =
        (-1) ^ (k - 1) * (airyZeroAD k * deriv airyZeroADCont k) ^ (-(1 / 2) : ℝ) := by
  have hπ := Real.pi_pos
  have hk' := one_le_cast_of_le hk
  constructor
  · rw [(hasDerivAt_airyZeroACont (by linarith : (1 : ℝ) / 6 < k)).deriv, neg_neg,
      show π ^ 2 * airyM (airyZeroACont k) ^ 2 = (π * airyM (airyZeroACont k)) ^ 2 by ring,
      rpow_sq_neg_half (mul_pos hπ (airyM_pos _)), (dlmf_9_9_3 hk).1, div_eq_mul_one_div]
    rfl
  · have hneg := (airyZeroAD_spec hk).1
    rw [(hasDerivAt_airyZeroADCont (by linarith : (5 : ℝ) / 6 < k)).deriv]
    have e : airyZeroAD k * (π ^ 2 * airyN (airyZeroADCont k) ^ 2 / airyZeroADCont k) =
        (π * airyN (airyZeroAD k)) ^ 2 := by
      have : airyZeroADCont k = airyZeroAD k := rfl
      have ha0 := hneg.ne
      rw [this]; field_simp
    rw [e, rpow_sq_neg_half (mul_pos hπ (airyN_pos _)), (dlmf_9_9_4 hk).1]
    ring

end Azurite.DLMF
