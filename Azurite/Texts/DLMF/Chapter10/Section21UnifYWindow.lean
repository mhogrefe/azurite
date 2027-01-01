/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifWindow

@[expose] public section

/-!
# Windows around the zeros of `Bi` (§10.21(viii))

The zeros `b_k` of `Bi = M cos θ` have `θ(b_k) = (k − ½)π`. With `ϑ > 0` small (`windowThetaY`)
the window of the `k`-th zero is `|θ(x) − (k − ½)π| ≤ ϑ`; on it `|Bi(x)| ≤ ϑM(x)` and
`|Bi′(x)| ≥ 1/(2πM(x))`, off all windows `|Bi(x)| ≥ (2/π)ϑM(x)`. Since `θ(−1) ≤ π/4 + 2/3 < π/2`
(9.8.22 with no terms), the windows lie in `(−∞, −1]`.
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

theorem airyTheta_neg_one_lt_half : airyTheta (-1) < π / 2 := by
  obtain ⟨h0, -⟩ := dlmf_9_8_22_bound (x := -1) (by norm_num) 0
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, neg_neg, Real.one_rpow,
    mul_one] at h0
  have := Real.pi_gt_three
  linarith

/-- The window half-width `ϑ` for the zeros of `Bi`. -/
noncomputable def windowThetaY : ℝ :=
  min (π / 6) (min ((π / 2 - airyTheta (-1)) / 3) (1 / (2 * π * (airyMN_le.choose + 1))))

theorem windowThetaY_pos : 0 < windowThetaY := by
  have := airyTheta_neg_one_lt_half
  have := airyMN_le.choose_spec.1
  exact lt_min (by positivity) (lt_min (by linarith) (by positivity))

theorem windowThetaY_le_pi_six : windowThetaY ≤ π / 6 := min_le_left _ _

theorem windowThetaY_mul_MN {x : ℝ} (hx : x ≤ 0) :
    windowThetaY * (airyM x * airyN x) ≤ 1 / (2 * π) := by
  have hK := airyMN_le.choose_spec
  have h1 : windowThetaY ≤ 1 / (2 * π * (airyMN_le.choose + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2 := hK.2 x hx
  have hMN : 0 ≤ airyM x * airyN x := (mul_pos (airyM_pos x) (airyN_pos x)).le
  have hp := Real.pi_pos
  have hc : 0 < airyMN_le.choose + 1 := by linarith [hK.1]
  calc windowThetaY * (airyM x * airyN x) ≤ 1 / (2 * π * (airyMN_le.choose + 1)) *
        (airyMN_le.choose + 1) :=
        mul_le_mul h1 (by linarith) hMN (div_pos one_pos (mul_pos (by positivity) hc)).le
    _ = 1 / (2 * π) := by field_simp

theorem airyTheta_lt_of_neg_one_le_Y {x : ℝ} (hx : -1 ≤ x) :
    airyTheta x < π / 2 - 2 * windowThetaY := by
  have h1 := airyTheta_strictAnti.antitone hx
  have h2 : windowThetaY ≤ (π / 2 - airyTheta (-1)) / 3 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have := airyTheta_neg_one_lt_half
  linarith

theorem abs_cos_eq_abs_sin_sub_half (θ : ℝ) (k : ℕ) :
    |Real.cos θ| = |Real.sin (θ - (k - 1 / 2) * π)| := by
  rw [show θ - (k - 1 / 2) * π = (θ - k * π) + π / 2 by ring, Real.sin_add_pi_div_two,
    Real.cos_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **In the window**: `|Bi(x)| ≤ ϑM(x)`. -/
theorem window_airyBi {x : ℝ} {k : ℕ} (hθ : |airyTheta x - (k - 1 / 2) * π| ≤ windowThetaY) :
    |Airy.Bi x| ≤ windowThetaY * airyM x := by
  rw [dlmf_9_8_2, abs_mul, abs_of_pos (airyM_pos x), mul_comm,
    abs_cos_eq_abs_sin_sub_half _ k]
  exact mul_le_mul_of_nonneg_right ((Real.abs_sin_le_abs).trans hθ) (airyM_pos x).le

/-- **In the window**: `|Bi′(x)| ≥ 1/(2πM(x))` (Wronskian). -/
theorem window_airyBiD {x : ℝ} (hx : x ≤ 0) {k : ℕ}
    (hθ : |airyTheta x - (k - 1 / 2) * π| ≤ windowThetaY) :
    1 / (2 * π) ≤ |Airy.BiD x| * airyM x := by
  have hW := airy_wronskian_real x
  have hBi := window_airyBi hθ
  have hAi := (airyM_envelope x).1
  have hAiD := (airyN_envelope x).1
  have hMN := windowThetaY_mul_MN hx
  have hp := Real.pi_pos
  have h1 : |Airy.AiD x * Airy.Bi x| ≤ 1 / (2 * π) := by
    rw [abs_mul]
    calc |Airy.AiD x| * |Airy.Bi x| ≤ airyN x * (windowThetaY * airyM x) :=
          mul_le_mul hAiD hBi (abs_nonneg _) (airyN_pos x).le
      _ = windowThetaY * (airyM x * airyN x) := by ring
      _ ≤ _ := hMN
  have h2 : 1 / (2 * π) ≤ |Airy.Ai x * Airy.BiD x| := by
    have : Airy.Ai x * Airy.BiD x = 1 / π + Airy.AiD x * Airy.Bi x := by linarith
    rw [this]
    have h3 := abs_sub_abs_le_abs_sub (1 / π) (-(Airy.AiD x * Airy.Bi x))
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / π), abs_neg, sub_neg_eq_add] at h3
    have : 1 / π = 2 * (1 / (2 * π)) := by field_simp
    linarith
  rw [abs_mul, mul_comm |Airy.Ai x|] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hAi (abs_nonneg _))

/-- **Off all windows** (`x ≤ 0`): `|Bi(x)| ≥ (2/π)ϑM(x)`. -/
theorem off_window_airyBi {x : ℝ} (hx : x ≤ 0)
    (hoff : ∀ k : ℕ, 1 ≤ k → windowThetaY < |airyTheta x - (k - 1 / 2) * π|) :
    2 / π * windowThetaY * airyM x ≤ |Airy.Bi x| := by
  have hθ0 : π / 6 ≤ airyTheta x := by
    have := airyTheta_strictAnti.antitone hx; rwa [airyTheta_zero] at this
  set θ := airyTheta x
  have hp := Real.pi_pos
  set k : ℤ := ⌊θ / π⌋
  have hk1 : (k : ℝ) ≤ θ / π := Int.floor_le _
  have hk2 : θ / π < k + 1 := Int.lt_floor_add_one _
  have a1 : (k : ℝ) * π ≤ θ := by
    have := mul_le_mul_of_nonneg_right hk1 hp.le
    rwa [div_mul_cancel₀ _ hp.ne'] at this
  have a2 : θ < (k + 1) * π := by
    have := mul_lt_mul_of_pos_right hk2 hp
    rwa [div_mul_cancel₀ _ hp.ne'] at this
  have hk0 : 0 ≤ k := by
    by_contra hc; push Not at hc
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hc
    nlinarith
  set j : ℕ := k.toNat + 1
  have hj : (j : ℝ) = k + 1 := by
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    simp only [j]; push_cast; rw [this]
  have hd : |θ - (j - 1 / 2) * π| ≤ π / 2 := by
    rw [hj, abs_le]; constructor <;> nlinarith
  have hfar : windowThetaY ≤ |θ - (j - 1 / 2) * π| := (hoff j (by omega)).le
  rw [dlmf_9_8_2, abs_mul, abs_of_pos (airyM_pos x), abs_cos_eq_abs_sin_sub_half θ j,
    mul_comm (airyM x)]
  refine mul_le_mul_of_nonneg_right ?_ (airyM_pos x).le
  calc 2 / π * windowThetaY ≤ 2 / π * |θ - (j - 1 / 2) * π| := by gcongr
    _ ≤ _ := two_div_pi_mul_le_abs_sin' hd
where
  two_div_pi_mul_le_abs_sin' {s : ℝ} (hs : |s| ≤ π / 2) : 2 / π * |s| ≤ |Real.sin s| := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
        linarith [(abs_le.1 hs).2, Real.pi_pos]))]
      exact Real.mul_le_sin h (by linarith [(abs_le.1 hs).2])
    · rw [abs_of_neg h, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h (by
        linarith [(abs_le.1 hs).1, Real.pi_pos]))]
      have := Real.mul_le_sin (x := -s) (by linarith) (by linarith [(abs_le.1 hs).1])
      rw [Real.sin_neg] at this; linarith

/-! ### The window intervals -/

/-- Left end `θ⁻¹((k − ½)π + ϑ)` of the `k`-th window. -/
noncomputable def winLY (k : ℕ) : ℝ := invIic airyTheta ((k - 1 / 2) * π + windowThetaY)

/-- Right end `θ⁻¹((k − ½)π − ϑ)` of the `k`-th window. -/
noncomputable def winRY (k : ℕ) : ℝ := invIic airyTheta ((k - 1 / 2) * π - windowThetaY)

theorem airyTheta_zero_le_of_Y {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : (k - 1 / 2) * π - windowThetaY ≤ s) : airyTheta 0 ≤ s := by
  rw [airyTheta_zero]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := windowThetaY_le_pi_six
  nlinarith [Real.pi_pos]

theorem winLY_spec {k : ℕ} (hk : 1 ≤ k) :
    winLY k ≤ 0 ∧ airyTheta (winLY k) = (k - 1 / 2) * π + windowThetaY :=
  invIic_spec continuous_airyTheta exists_airyTheta_ge
    (airyTheta_zero_le_of_Y hk (by linarith [windowThetaY_pos]))

theorem winRY_spec {k : ℕ} (hk : 1 ≤ k) :
    winRY k ≤ 0 ∧ airyTheta (winRY k) = (k - 1 / 2) * π - windowThetaY :=
  invIic_spec continuous_airyTheta exists_airyTheta_ge (airyTheta_zero_le_of_Y hk le_rfl)

theorem winRY_le_neg_one {k : ℕ} (hk : 1 ≤ k) : winRY k < -1 := by
  by_contra h
  push Not at h
  have h1 := airyTheta_lt_of_neg_one_le_Y h
  rw [(winRY_spec hk).2] at h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := windowThetaY_pos
  nlinarith [Real.pi_pos]

/-- `x ∈ [winLY k, winRY k] ↔ |θ(x) − (k − ½)π| ≤ ϑ`. -/
theorem mem_winY_iff {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    x ∈ Icc (winLY k) (winRY k) ↔ |airyTheta x - (k - 1 / 2) * π| ≤ windowThetaY := by
  have hL := (winLY_spec hk).2
  have hR := (winRY_spec hk).2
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

theorem airyZeroB_mem_winY {k : ℕ} (hk : 1 ≤ k) : airyZeroB k ∈ Icc (winLY k) (winRY k) := by
  rw [mem_winY_iff hk, (airyZeroB_spec hk).2, sub_self, abs_zero]
  exact windowThetaY_pos.le

/-- The window lies in `(−∞, −1)` and has length `≤ 2ϑ`. -/
theorem winY_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (winLY k) (winRY k)) :
    x < -1 ∧ |x - airyZeroB k| ≤ windowThetaY := by
  have hx1 : x < -1 := lt_of_le_of_lt hx.2 (winRY_le_neg_one hk)
  have ha := airyZeroB_mem_winY hk
  have ha1 : airyZeroB k < -1 := lt_of_le_of_lt ha.2 (winRY_le_neg_one hk)
  refine ⟨hx1, (dist_le_theta hx1.le ha1.le).trans ?_⟩
  rw [(airyZeroB_spec hk).2]
  exact (mem_winY_iff hk x).1 hx

theorem winRY_succ_lt_winLY {k : ℕ} (hk : 1 ≤ k) : winRY (k + 1) < winLY k := by
  have h1 := (winRY_spec (Nat.le_succ_of_le hk)).2
  have h2 := (winLY_spec hk).2
  have hϑ : 2 * windowThetaY < π := by linarith [windowThetaY_le_pi_six, Real.pi_pos]
  by_contra hc
  push Not at hc
  have := airyTheta_strictAnti.antitone hc
  push_cast at h1
  linarith

/-- `cos θ` at the window ends: `(−1)^k sin ϑ` at `winLY k`, `−(−1)^k sin ϑ` at `winRY k`. -/
theorem cos_winLY {k : ℕ} (hk : 1 ≤ k) :
    Real.cos (airyTheta (winLY k)) = (-1) ^ k * Real.sin windowThetaY := by
  rw [(winLY_spec hk).2, show (k - 1 / 2 : ℝ) * π + windowThetaY =
    (k * π + windowThetaY) - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_add,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

theorem cos_winRY {k : ℕ} (hk : 1 ≤ k) :
    Real.cos (airyTheta (winRY k)) = -((-1) ^ k * Real.sin windowThetaY) := by
  rw [(winRY_spec hk).2, show (k - 1 / 2 : ℝ) * π - windowThetaY =
    (k * π - windowThetaY) - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_sub,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

end Azurite.DLMF
