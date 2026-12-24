/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifAiry
public import Azurite.Texts.DLMF.Chapter9.Section8NemesBound
public import Azurite.Texts.DLMF.Chapter9.Section9Real

@[expose] public section

/-!
# Windows around the zeros of `Ai` (§10.21(viii))

With `ϑ > 0` small (`windowTheta`), the window of the `k`-th zero is `|θ(x) − kπ| ≤ ϑ`. On it
`|Ai(x)| ≤ ϑM(x)` and `|Ai′(x)| ≥ 1/(2πM(x))` (`window_airyAi`, `window_airyAiD`: Wronskian
with `MN ≤ K`); off all windows `|Ai(x)| ≥ (2/π)ϑM(x)` (`off_window_airyAi`). The windows lie in
`(−∞, −1]` (`θ(−1) < π − 2ϑ`), where `|θ′| ≥ 1`, so `|x − y| ≤ |θ(x) − θ(y)|` (`dist_le_theta`).
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

theorem airyTheta_neg_one_lt : airyTheta (-1) < π := by
  obtain ⟨h0, -⟩ := dlmf_9_8_22_bound (x := -1) (by norm_num) 0
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, neg_neg, Real.one_rpow,
    mul_one] at h0
  have := Real.pi_gt_three
  linarith

/-- The window half-width `ϑ`. -/
noncomputable def windowTheta : ℝ :=
  min (π / 6) (min ((π - airyTheta (-1)) / 3) (1 / (2 * π * (airyMN_le.choose + 1))))

theorem windowTheta_pos : 0 < windowTheta := by
  have := airyTheta_neg_one_lt
  have := airyMN_le.choose_spec.1
  exact lt_min (by positivity) (lt_min (by linarith) (by positivity))

theorem windowTheta_le_pi_six : windowTheta ≤ π / 6 := min_le_left _ _

theorem windowTheta_mul_MN {x : ℝ} (hx : x ≤ 0) :
    windowTheta * (airyM x * airyN x) ≤ 1 / (2 * π) := by
  have hK := airyMN_le.choose_spec
  have h1 : windowTheta ≤ 1 / (2 * π * (airyMN_le.choose + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2 := hK.2 x hx
  have hMN : 0 ≤ airyM x * airyN x := (mul_pos (airyM_pos x) (airyN_pos x)).le
  have hp := Real.pi_pos
  have hc : 0 < airyMN_le.choose + 1 := by linarith [hK.1]
  calc windowTheta * (airyM x * airyN x) ≤ 1 / (2 * π * (airyMN_le.choose + 1)) *
        (airyMN_le.choose + 1) :=
        mul_le_mul h1 (by linarith) hMN (div_pos one_pos (mul_pos (by positivity) hc)).le
    _ = 1 / (2 * π) := by field_simp

theorem airyTheta_lt_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) : airyTheta x < π - 2 * windowTheta := by
  have h1 := airyTheta_strictAnti.antitone hx
  have h2 : windowTheta ≤ (π - airyTheta (-1)) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have := airyTheta_neg_one_lt
  linarith

/-- `|θ′| ≥ 1` on `(−∞, −1]`. -/
theorem dist_le_theta {x y : ℝ} (hx : x ≤ -1) (hy : y ≤ -1) :
    |x - y| ≤ |airyTheta x - airyTheta y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  wlog h : x < y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (airyTheta x)]
    exact this hy hx hxy.symm (lt_of_le_of_ne (not_lt.1 h) hxy.symm)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope airyTheta (fun t => -1 / (π * airyM t ^ 2)) h
    continuous_airyTheta.continuousOn fun t _ => hasDerivAt_airyTheta t
  have hc0 : c < 0 := by linarith [hc.2]
  have hM := sqrt_mul_airyM_sq_le hc0
  have hs : 1 ≤ √(-c) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [hc.2])
  have hpM : 0 < π * airyM c ^ 2 := by have := airyM_pos c; positivity
  have hpM1 : π * airyM c ^ 2 ≤ 1 := by
    have : √(-c) * airyM c ^ 2 ≤ 1 / π := hM
    have hp := Real.pi_pos
    have h3 : airyM c ^ 2 ≤ 1 / π := le_trans (le_mul_of_one_le_left (sq_nonneg _) hs) this
    calc π * airyM c ^ 2 ≤ π * (1 / π) := by gcongr
      _ = 1 := by field_simp
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have e : airyTheta y - airyTheta x = -(y - x) / (π * airyM c ^ 2) := by
    rw [eq_div_iff hyx] at hcd
    rw [eq_div_iff hpM.ne']
    have hM0 : airyM c ≠ 0 := (airyM_pos c).ne'
    field_simp at hcd
    linear_combination -hcd
  have hd : |airyTheta y - airyTheta x| = |y - x| / (π * airyM c ^ 2) := by
    rw [e, abs_div, abs_neg, abs_of_pos hpM]
  rw [abs_sub_comm (airyTheta x), hd, abs_sub_comm, le_div_iff₀ hpM]
  exact mul_le_of_le_one_right (abs_nonneg _) hpM1

/-- **In the window**: `|Ai(x)| ≤ ϑM(x)`. -/
theorem window_airyAi {x : ℝ} {k : ℕ} (hθ : |airyTheta x - k * π| ≤ windowTheta) :
    |Airy.Ai x| ≤ windowTheta * airyM x := by
  rw [dlmf_9_8_1, abs_mul, abs_of_pos (airyM_pos x), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (airyM_pos x).le
  have : |Real.sin (airyTheta x)| = |Real.sin (airyTheta x - k * π)| := by
    rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [this]
  exact (Real.abs_sin_le_abs).trans hθ

/-- **In the window**: `|Ai′(x)| ≥ 1/(2πM(x))` (Wronskian). -/
theorem window_airyAiD {x : ℝ} (hx : x ≤ 0) {k : ℕ} (hθ : |airyTheta x - k * π| ≤ windowTheta) :
    1 / (2 * π) ≤ |Airy.AiD x| * airyM x := by
  have hW := airy_wronskian_real x
  have hAi := window_airyAi hθ
  have hBi := (airyM_envelope x).2
  have hBiD := (airyN_envelope x).2
  have hMN := windowTheta_mul_MN hx
  have hp := Real.pi_pos
  have h1 : |Airy.Ai x * Airy.BiD x| ≤ 1 / (2 * π) := by
    rw [abs_mul]
    calc |Airy.Ai x| * |Airy.BiD x| ≤ windowTheta * airyM x * airyN x :=
          mul_le_mul hAi hBiD (abs_nonneg _) (by have := windowTheta_pos; have := airyM_pos x; positivity)
      _ = windowTheta * (airyM x * airyN x) := by ring
      _ ≤ _ := hMN
  have h2 : 1 / (2 * π) ≤ |Airy.AiD x * Airy.Bi x| := by
    have : Airy.AiD x * Airy.Bi x = -(1 / π - Airy.Ai x * Airy.BiD x) := by linarith
    rw [this, abs_neg]
    have h3 := abs_sub_abs_le_abs_sub (1 / π) (Airy.Ai x * Airy.BiD x)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / π)] at h3
    have : 1 / π = 2 * (1 / (2 * π)) := by field_simp
    linarith
  rw [abs_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hBi (abs_nonneg _))

/-- **Off all windows** (`x ≤ 0`): `|Ai(x)| ≥ (2/π)ϑM(x)`. -/
theorem off_window_airyAi {x : ℝ} (hx : x ≤ 0)
    (hoff : ∀ k : ℕ, 1 ≤ k → windowTheta < |airyTheta x - k * π|) :
    2 / π * windowTheta * airyM x ≤ |Airy.Ai x| := by
  have hθ0 : π / 6 ≤ airyTheta x := by
    have := airyTheta_strictAnti.antitone hx; rwa [airyTheta_zero] at this
  set θ := airyTheta x
  set k : ℤ := ⌊θ / π + 1 / 2⌋
  have hp := Real.pi_pos
  have hk1 : (k : ℝ) ≤ θ / π + 1 / 2 := Int.floor_le _
  have hk2 : θ / π + 1 / 2 < k + 1 := Int.lt_floor_add_one _
  have a1 : (k : ℝ) * π ≤ θ + 1 / 2 * π := by
    have := mul_le_mul_of_nonneg_right hk1 hp.le
    rwa [add_mul, div_mul_cancel₀ _ hp.ne'] at this
  have a2 : θ + 1 / 2 * π < (k + 1) * π := by
    have := mul_lt_mul_of_pos_right hk2 hp
    rwa [add_mul, div_mul_cancel₀ _ hp.ne'] at this
  have hd : |θ - k * π| ≤ π / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hk0 : 0 ≤ k := by
    by_contra hc; push Not at hc
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hc
    have := abs_le.1 hd
    nlinarith
  have hfar : windowTheta ≤ |θ - k * π| := by
    rcases eq_or_lt_of_le hk0 with h | h
    · rw [← h]; simp only [Int.cast_zero, zero_mul, sub_zero]
      rw [abs_of_pos (by linarith)]; linarith [windowTheta_le_pi_six]
    · have := hoff k.toNat (by omega)
      rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk0] at this
      exact this.le
  have hsin : 2 / π * |θ - k * π| ≤ |Real.sin (θ - k * π)| := by
    rcases le_or_gt 0 (θ - k * π) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
        linarith [(abs_le.1 hd).2]))]
      exact Real.mul_le_sin h (by linarith [(abs_le.1 hd).2])
    · rw [abs_of_neg h, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h (by
        linarith [(abs_le.1 hd).1]))]
      have := Real.mul_le_sin (x := -(θ - k * π)) (by linarith) (by linarith [(abs_le.1 hd).1])
      rw [Real.sin_neg] at this; linarith
  have hs : |Real.sin θ| = |Real.sin (θ - k * π)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [dlmf_9_8_1, abs_mul, abs_of_pos (airyM_pos x), hs, mul_comm (airyM x)]
  refine mul_le_mul_of_nonneg_right ?_ (airyM_pos x).le
  calc 2 / π * windowTheta ≤ 2 / π * |θ - k * π| := by gcongr
    _ ≤ _ := hsin

/-! ### The window intervals -/

/-- Left end `θ⁻¹(kπ + ϑ)` of the `k`-th window. -/
noncomputable def winL (k : ℕ) : ℝ := invIic airyTheta (k * π + windowTheta)

/-- Right end `θ⁻¹(kπ − ϑ)` of the `k`-th window. -/
noncomputable def winR (k : ℕ) : ℝ := invIic airyTheta (k * π - windowTheta)

theorem airyTheta_zero_le_of {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : k * π - windowTheta ≤ s) :
    airyTheta 0 ≤ s := by
  rw [airyTheta_zero]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := windowTheta_le_pi_six
  nlinarith [Real.pi_pos]

theorem winL_spec {k : ℕ} (hk : 1 ≤ k) :
    winL k ≤ 0 ∧ airyTheta (winL k) = k * π + windowTheta :=
  invIic_spec continuous_airyTheta exists_airyTheta_ge
    (airyTheta_zero_le_of hk (by linarith [windowTheta_pos]))

theorem winR_spec {k : ℕ} (hk : 1 ≤ k) :
    winR k ≤ 0 ∧ airyTheta (winR k) = k * π - windowTheta :=
  invIic_spec continuous_airyTheta exists_airyTheta_ge (airyTheta_zero_le_of hk le_rfl)

theorem winR_le_neg_one {k : ℕ} (hk : 1 ≤ k) : winR k < -1 := by
  by_contra h
  push Not at h
  have h1 := airyTheta_lt_of_neg_one_le h
  rw [(winR_spec hk).2] at h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := windowTheta_pos
  nlinarith [Real.pi_pos]

/-- `x ∈ [winL k, winR k] ↔ |θ(x) − kπ| ≤ ϑ`. -/
theorem mem_win_iff {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    x ∈ Icc (winL k) (winR k) ↔ |airyTheta x - k * π| ≤ windowTheta := by
  have hL := (winL_spec hk).2
  have hR := (winR_spec hk).2
  constructor
  · rintro ⟨h1, h2⟩
    have a := airyTheta_strictAnti.antitone h1
    have b := airyTheta_strictAnti.antitone h2
    rw [abs_le]; constructor <;> linarith
  · intro h
    rw [abs_le] at h
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc
      have := airyTheta_strictAnti hc; linarith
    · by_contra hc; push Not at hc
      have := airyTheta_strictAnti hc; linarith

theorem airyZeroA_mem_win {k : ℕ} (hk : 1 ≤ k) : airyZeroA k ∈ Icc (winL k) (winR k) := by
  rw [mem_win_iff hk, (airyZeroA_spec hk).2, mul_comm, sub_self, abs_zero]
  exact windowTheta_pos.le

/-- The window lies in `(−∞, −1)` and has length `≤ 2ϑ`. -/
theorem win_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (winL k) (winR k)) :
    x < -1 ∧ |x - airyZeroA k| ≤ windowTheta := by
  have hx1 : x < -1 := lt_of_le_of_lt hx.2 (winR_le_neg_one hk)
  have ha := airyZeroA_mem_win hk
  have ha1 : airyZeroA k < -1 := lt_of_le_of_lt ha.2 (winR_le_neg_one hk)
  refine ⟨hx1, (dist_le_theta hx1.le ha1.le).trans ?_⟩
  rw [(airyZeroA_spec hk).2]
  exact (mem_win_iff hk x).1 hx

end Azurite.DLMF
