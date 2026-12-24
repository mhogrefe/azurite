/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifDWindow
public import Azurite.Texts.DLMF.Chapter10.Section21UnifYWindow

@[expose] public section

/-!
# Windows around the zeros of `Bi′` (§10.21(viii))

The zeros `b′_{j+1}` of `Bi′ = N cos ϕ` have `ϕ(b′_{j+1}) = (j + ½)π`. The windows
`|ϕ(x) − (j + ½)π| ≤ ϑ′` (same `ϑ′ = windowPhi`) lie left of `X₀`; on them `|Bi(x)|N(x) ≥ 1/(2π)`
and `|Bi′(x)| ≥ (2/π)|ϕ(x) − (j + ½)π|N(x)`, off them `|Bi′(x)| ≥ (2/π)ϑ′N(x)`.
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

theorem abs_cos_airyPhi_sub (x : ℝ) (j : ℕ) :
    |Real.cos (airyPhi x)| = |Real.sin (airyPhi x - (j + 1 / 2) * π)| := by
  have := abs_cos_eq_abs_sin_sub_half (airyPhi x) (j + 1)
  push_cast at this
  rw [this]; ring_nf

/-- **In the window**: `|Bi′(x)| ≥ (2/π)|ϕ(x) − (j + ½)π|N(x)`. -/
theorem windowDY_airyBiD_lower {x : ℝ} {j : ℕ}
    (hϕ : |airyPhi x - (j + 1 / 2) * π| ≤ windowPhi) :
    2 / π * |airyPhi x - (j + 1 / 2) * π| * airyN x ≤ |Airy.BiD x| := by
  rw [dlmf_9_8_6, abs_mul, abs_of_pos (airyN_pos x), mul_comm (airyN x), abs_cos_airyPhi_sub x j]
  refine mul_le_mul_of_nonneg_right (two_div_pi_mul_le_abs_sin ?_) (airyN_pos x).le
  linarith [windowPhi_le_pi_twelve, Real.pi_pos]

/-- **In the window**: `|Bi′(x)| ≤ ϑ′N(x)`. -/
theorem windowDY_airyBiD_upper {x : ℝ} {j : ℕ}
    (hϕ : |airyPhi x - (j + 1 / 2) * π| ≤ windowPhi) :
    |Airy.BiD x| ≤ windowPhi * airyN x := by
  rw [dlmf_9_8_6, abs_mul, abs_of_pos (airyN_pos x), mul_comm (airyN x), abs_cos_airyPhi_sub x j]
  exact mul_le_mul_of_nonneg_right ((Real.abs_sin_le_abs).trans hϕ) (airyN_pos x).le

/-- **In the window**: `|Bi(x)|N(x) ≥ 1/(2π)` (Wronskian). -/
theorem windowDY_airyBi {x : ℝ} (hx : x ≤ 0) {j : ℕ}
    (hϕ : |airyPhi x - (j + 1 / 2) * π| ≤ windowPhi) :
    1 / (2 * π) ≤ |Airy.Bi x| * airyN x := by
  have hW := airy_wronskian_real x
  have hBiD := windowDY_airyBiD_upper hϕ
  have hAi := (airyM_envelope x).1
  have hAiD := (airyN_envelope x).1
  have hMN := windowPhi_mul_MN hx
  have hp := Real.pi_pos
  have h1 : |Airy.Ai x * Airy.BiD x| ≤ 1 / (2 * π) := by
    rw [abs_mul]
    calc |Airy.Ai x| * |Airy.BiD x| ≤ airyM x * (windowPhi * airyN x) :=
          mul_le_mul hAi hBiD (abs_nonneg _) (airyM_pos x).le
      _ = windowPhi * (airyM x * airyN x) := by ring
      _ ≤ _ := hMN
  have h2 : 1 / (2 * π) ≤ |Airy.AiD x * Airy.Bi x| := by
    have : Airy.AiD x * Airy.Bi x = -(1 / π - Airy.Ai x * Airy.BiD x) := by linarith
    rw [this, abs_neg]
    have h3 := abs_sub_abs_le_abs_sub (1 / π) (Airy.Ai x * Airy.BiD x)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / π)] at h3
    have : 1 / π = 2 * (1 / (2 * π)) := by field_simp
    linarith
  rw [abs_mul, mul_comm |Airy.AiD x|] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hAiD (abs_nonneg _))

/-- **Off all windows**: `|Bi′(x)| ≥ (2/π)ϑ′N(x)`. -/
theorem off_windowDY_airyBiD {x : ℝ}
    (hoff : ∀ j : ℕ, windowPhi < |airyPhi x - (j + 1 / 2) * π|) :
    2 / π * windowPhi * airyN x ≤ |Airy.BiD x| := by
  have hϕ0 : -(π / 6) ≤ airyPhi x := airyPhi_ge x
  set ϕ := airyPhi x
  have hp := Real.pi_pos
  have hϑ := windowPhi_le_pi_twelve
  rw [dlmf_9_8_6, abs_mul, abs_of_pos (airyN_pos x), mul_comm (airyN x)]
  refine mul_le_mul_of_nonneg_right ?_ (airyN_pos x).le
  rcases lt_or_ge ϕ 0 with hneg | hnn
  · -- `ϕ ∈ [−π/6, 0)`: `cos ϕ ≥ cos(π/6) ≥ 1/2`
    have hc : Real.cos (π / 6) ≤ Real.cos ϕ := by
      rw [← Real.cos_abs ϕ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (by rw [abs_of_neg hneg]; linarith)
    rw [Real.cos_pi_div_six] at hc
    have h3 : (1 : ℝ) / 2 ≤ √3 / 2 := by
      have : (1 : ℝ) ≤ √3 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [abs_of_pos (by linarith)]
    have : 2 / π * windowPhi ≤ 1 / 6 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith
    linarith
  · set k : ℤ := ⌊ϕ / π⌋
    have hk1 : (k : ℝ) ≤ ϕ / π := Int.floor_le _
    have hk2 : ϕ / π < k + 1 := Int.lt_floor_add_one _
    have a1 : (k : ℝ) * π ≤ ϕ := by
      have := mul_le_mul_of_nonneg_right hk1 hp.le
      rwa [div_mul_cancel₀ _ hp.ne'] at this
    have a2 : ϕ < (k + 1) * π := by
      have := mul_lt_mul_of_pos_right hk2 hp
      rwa [div_mul_cancel₀ _ hp.ne'] at this
    have hk0 : 0 ≤ k := by
      by_contra hc; push Not at hc
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hc
      nlinarith
    have hkc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    have hd : |ϕ - (k.toNat + 1 / 2) * π| ≤ π / 2 := by
      rw [hkc, abs_le]; constructor <;> nlinarith
    have hfar := (hoff k.toNat).le
    rw [abs_cos_airyPhi_sub x k.toNat]
    calc 2 / π * windowPhi ≤ 2 / π * |ϕ - (k.toNat + 1 / 2) * π| := by gcongr
      _ ≤ _ := two_div_pi_mul_le_abs_sin hd

/-! ### The window intervals (the `j`-th holds `b′_{j+1}`) -/

/-- Left end `ϕ⁻¹((j + ½)π + ϑ′)`. -/
noncomputable def winDLY (j : ℕ) : ℝ := invIic airyPhi ((j + 1 / 2) * π + windowPhi)

/-- Right end `ϕ⁻¹((j + ½)π − ϑ′)`. -/
noncomputable def winDRY (j : ℕ) : ℝ := invIic airyPhi ((j + 1 / 2) * π - windowPhi)

theorem airyPhi_zero_le_of_Y {j : ℕ} {s : ℝ} (hs : (j + 1 / 2) * π - windowPhi ≤ s) :
    airyPhi 0 ≤ s := by
  rw [airyPhi_zero]
  have : (0 : ℝ) ≤ j * π := by positivity
  nlinarith [windowPhi_le_pi_twelve, Real.pi_pos]

theorem winDLY_spec (j : ℕ) : winDLY j ≤ 0 ∧ airyPhi (winDLY j) = (j + 1 / 2) * π + windowPhi :=
  invIic_spec continuous_airyPhi exists_airyPhi_ge
    (airyPhi_zero_le_of_Y (by linarith [windowPhi_pos]))

theorem winDRY_spec (j : ℕ) : winDRY j ≤ 0 ∧ airyPhi (winDRY j) = (j + 1 / 2) * π - windowPhi :=
  invIic_spec continuous_airyPhi exists_airyPhi_ge (airyPhi_zero_le_of_Y le_rfl)

theorem airyZeroBD_succ_spec (j : ℕ) :
    airyZeroBD (j + 1) < 0 ∧ airyPhi (airyZeroBD (j + 1)) = (j + 1 / 2) * π := by
  obtain ⟨h1, h2⟩ := airyZeroBD_spec (k := j + 1) (by omega)
  refine ⟨h1, ?_⟩
  rw [h2]; push_cast; ring

theorem mem_winDY_iff (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    x ∈ Icc (winDLY j) (winDRY j) ↔ |airyPhi x - (j + 1 / 2) * π| ≤ windowPhi := by
  obtain ⟨hL0, hL⟩ := winDLY_spec j
  obtain ⟨hR0, hR⟩ := winDRY_spec j
  have hA := airyPhi_strictAntiOn
  constructor
  · rintro ⟨h1, h2⟩
    have a := hA.antitoneOn (show winDLY j ∈ Iic 0 from hL0) (show x ∈ Iic 0 from hx) h1
    have b := hA.antitoneOn (show x ∈ Iic 0 from hx) (show winDRY j ∈ Iic 0 from hR0) h2
    rw [abs_le]; constructor <;> linarith
  · intro h
    rw [abs_le] at h
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc
      have := hA (show x ∈ Iic 0 from hx) (show winDLY j ∈ Iic 0 from hL0) hc; linarith
    · by_contra hc; push Not at hc
      have := hA (show winDRY j ∈ Iic 0 from hR0) (show x ∈ Iic 0 from hx) hc; linarith

theorem winDY_le_zero {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDLY j) (winDRY j)) : x ≤ 0 :=
  hx.2.trans (winDRY_spec j).1

theorem winDY_phi {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDLY j) (winDRY j)) :
    |airyPhi x - (j + 1 / 2) * π| ≤ windowPhi :=
  (mem_winDY_iff j (winDY_le_zero hx)).1 hx

theorem airyZeroBD_mem_winDY (j : ℕ) : airyZeroBD (j + 1) ∈ Icc (winDLY j) (winDRY j) := by
  obtain ⟨h1, h2⟩ := airyZeroBD_succ_spec j
  rw [mem_winDY_iff j h1.le, h2, sub_self, abs_zero]
  exact windowPhi_pos.le

theorem winDY_le_phiX0 {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDLY j) (winDRY j)) : x ≤ phiX0 := by
  refine le_phiX0 (winDY_le_zero hx) ?_
  have h := (abs_le.1 (winDY_phi hx)).1
  have : (0 : ℝ) ≤ j * π := by positivity
  nlinarith [windowPhi_le_pi_twelve, Real.pi_pos]

theorem winDY_dist {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDLY j) (winDRY j)) :
    airyPhiSteep * |x - airyZeroBD (j + 1)| * √(1 - max x (airyZeroBD (j + 1))) ≤
        |airyPhi x - (j + 1 / 2) * π| ∧ |x - airyZeroBD (j + 1)| ≤ 1 / 2 := by
  have ha := airyZeroBD_mem_winDY j
  have h1 := phi_dist (winDY_le_phiX0 hx) (winDY_le_phiX0 ha)
  rw [(airyZeroBD_succ_spec j).2] at h1
  refine ⟨h1, ?_⟩
  have hs : 1 ≤ √(1 - max x (airyZeroBD (j + 1))) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - max x (airyZeroBD (j + 1)) by
      linarith [max_le (winDY_le_zero hx) (winDY_le_zero ha)])
    rwa [Real.sqrt_one] at this
  have h2 : airyPhiSteep * |x - airyZeroBD (j + 1)| ≤ windowPhi :=
    (le_mul_of_one_le_right (by have := airyPhiSteep_pos; positivity) hs).trans
      (h1.trans (winDY_phi hx))
  have h3 := windowPhi_le_airyPhiSteep
  have := airyPhiSteep_pos
  by_contra hc; push Not at hc
  have : airyPhiSteep * (1 / 2) < airyPhiSteep * |x - airyZeroBD (j + 1)| :=
    mul_lt_mul_of_pos_left hc airyPhiSteep_pos
  linarith

theorem winDY_succ_lt (j : ℕ) : winDRY (j + 1) < winDLY j := by
  obtain ⟨hR0, hR⟩ := winDRY_spec (j + 1)
  obtain ⟨hL0, hL⟩ := winDLY_spec j
  have hϑ : 2 * windowPhi < π := by linarith [windowPhi_le_pi_twelve, Real.pi_pos]
  by_contra hc
  push Not at hc
  have := airyPhi_strictAntiOn.antitoneOn (show winDLY j ∈ Iic 0 from hL0)
    (show winDRY (j + 1) ∈ Iic 0 from hR0) hc
  push_cast at hR
  linarith

theorem cos_winDLY (j : ℕ) :
    Real.cos (airyPhi (winDLY j)) = -((-1) ^ j * Real.sin windowPhi) := by
  rw [(winDLY_spec j).2, show ((j : ℝ) + 1 / 2) * π + windowPhi = (j * π + windowPhi) + π / 2 by
    ring, Real.cos_add_pi_div_two, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

theorem cos_winDRY (j : ℕ) :
    Real.cos (airyPhi (winDRY j)) = (-1) ^ j * Real.sin windowPhi := by
  rw [(winDRY_spec j).2, show ((j : ℝ) + 1 / 2) * π - windowPhi = (j * π - windowPhi) + π / 2 by
    ring, Real.cos_add_pi_div_two, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

end Azurite.DLMF
