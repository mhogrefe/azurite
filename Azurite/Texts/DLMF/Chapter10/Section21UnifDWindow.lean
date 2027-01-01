/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21UnifWindow
public import Azurite.Texts.DLMF.Chapter10.Section21UnifBound
public import Azurite.Texts.DLMF.Chapter10.Section20CD

@[expose] public section

/-!
# Windows around the zeros of `Ai′` (§10.21(viii))

The zeros `a′_{j+1}` of `Ai′` have `ϕ(a′_{j+1}) = jπ`. All points with `ϕ(x) ≥ −π/12`, `x ≤ 0`,
lie left of `X₀ = ϕ⁻¹(−π/12) < 0` (`le_phiX0`), where `|ϕ′(t)| ≥ c√(1 − t)` (`phi_dist`). With
`ϑ′` small (`windowPhi`) the window `|ϕ(x) − jπ| ≤ ϑ′` has length `≤ 1/2`, on it
`|Ai(x)|N(x) ≥ 1/(2π)` (Wronskian) and `|Ai′(x)| ≥ (2/π)|ϕ(x) − jπ|N(x)`; off all windows
`|Ai′(x)| ≥ (2/π)ϑ′N(x)`. Also: `C₀′` is bounded on `(−∞, 0]` (`deriv_unifCc_bound`).
-/

open Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `X₀ = ϕ⁻¹(−π/12)`. -/
noncomputable def phiX0 : ℝ := invIic airyPhi (-(π / 12))

theorem phiX0_spec : phiX0 < 0 ∧ airyPhi phiX0 = -(π / 12) := by
  have hs : airyPhi 0 < -(π / 12) := by rw [airyPhi_zero]; linarith [Real.pi_pos]
  exact ⟨invIic_neg continuous_airyPhi exists_airyPhi_ge hs,
    (invIic_spec continuous_airyPhi exists_airyPhi_ge hs.le).2⟩

theorem le_phiX0 {x : ℝ} (hx : x ≤ 0) (h : -(π / 12) ≤ airyPhi x) : x ≤ phiX0 := by
  by_contra hc
  push Not at hc
  have := airyPhi_strictAntiOn (show phiX0 ∈ Iic 0 from phiX0_spec.1.le) (show x ∈ Iic 0 from hx) hc
  rw [phiX0_spec.2] at this
  linarith

theorem airyN_sq_scale_pos : 0 < airyN_sq_scale_upper.choose := by
  have h := airyN_sq_scale_upper.choose_spec 0 le_rfl
  have := airyN_pos 0
  simp only [sub_zero, Real.sqrt_one, mul_one] at h
  nlinarith

/-- The constant in `|ϕ′(t)| ≥ c√(1 − t)` (`t ≤ X₀`). -/
noncomputable def airyPhiSteep : ℝ :=
  (-phiX0) / (1 + -phiX0) / (π * airyN_sq_scale_upper.choose)

theorem airyPhiSteep_pos : 0 < airyPhiSteep := by
  have := phiX0_spec.1
  have := airyN_sq_scale_pos
  unfold airyPhiSteep
  have : 0 < -phiX0 := by linarith
  positivity

/-- **`ϕ` is steep left of `X₀`**: `c|x − y|√(1 − max(x, y)) ≤ |ϕ(x) − ϕ(y)|`. -/
theorem phi_dist {x y : ℝ} (hx : x ≤ phiX0) (hy : y ≤ phiX0) :
    airyPhiSteep * |x - y| * √(1 - max x y) ≤ |airyPhi x - airyPhi y| := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  wlog h : x < y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (airyPhi x), max_comm]
    exact this hy hx hxy.symm (lt_of_le_of_ne (not_lt.1 h) hxy.symm)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope airyPhi (fun t => t / (π * airyN t ^ 2)) h
    continuous_airyPhi.continuousOn fun t _ => hasDerivAt_airyPhi t
  have hX := phiX0_spec.1
  have hc0 : c ≤ phiX0 := by linarith [hc.2]
  have hN := airyN_pos c
  have hcN := airyN_sq_scale_upper.choose_spec c (by linarith)
  set cN := airyN_sq_scale_upper.choose
  have hcN0 := airyN_sq_scale_pos
  have hp := Real.pi_pos
  set x₀ := -phiX0
  have hx₀ : 0 < x₀ := by simp only [x₀]; linarith
  have hs1 : 0 < √(1 - c) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 - c) * √(1 - c) = 1 - c := Real.mul_self_sqrt (by linarith)
  -- `|ϕ′(c)| ≥ airyPhiSteep·√(1 − c)`
  have hder : airyPhiSteep * √(1 - c) ≤ -c / (π * airyN c ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : x₀ * (1 - c) ≤ (1 + x₀) * -c := by simp only [x₀]; nlinarith
    have h1x : 1 + x₀ ≠ 0 := by positivity
    have h2 : airyPhiSteep * (1 + x₀) * (π * cN) = x₀ := by
      have hcN' : cN ≠ 0 := hcN0.ne'
      rw [show airyPhiSteep = x₀ / (1 + x₀) / (π * cN) from rfl]; field_simp
    calc airyPhiSteep * √(1 - c) * (π * airyN c ^ 2) ≤ airyPhiSteep * √(1 - c) * (π * (cN * √(1 - c))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcN hp.le)
            (mul_nonneg airyPhiSteep_pos.le (Real.sqrt_nonneg _))
      _ = airyPhiSteep * (π * cN) * (√(1 - c) * √(1 - c)) := by ring
      _ = airyPhiSteep * (π * cN) * (1 - c) := by rw [hsq]
      _ ≤ airyPhiSteep * (π * cN) * ((1 + x₀) * -c / x₀) := by
          gcongr
          · exact mul_nonneg airyPhiSteep_pos.le (by positivity)
          · rw [le_div_iff₀ hx₀]; linarith
      _ = -c := by
          rw [mul_div_assoc', div_eq_iff hx₀.ne']; linear_combination (-c) * h2
  have hmax : max x y = y := max_eq_right h.le
  rw [hmax]
  have hyx : 0 < y - x := by linarith
  have e : airyPhi y - airyPhi x = c / (π * airyN c ^ 2) * (y - x) := by
    rw [hcd]; field_simp
  rw [abs_sub_comm (airyPhi x), e, abs_mul, abs_of_pos hyx, abs_sub_comm, abs_of_pos hyx,
    abs_div, abs_of_neg (by linarith : c < 0), abs_of_pos (by positivity : 0 < π * airyN c ^ 2)]
  have hsy : √(1 - y) ≤ √(1 - c) := Real.sqrt_le_sqrt (by linarith [hc.2])
  calc airyPhiSteep * (y - x) * √(1 - y) ≤ airyPhiSteep * √(1 - c) * (y - x) := by
        rw [mul_right_comm]; gcongr; exact airyPhiSteep_pos.le
    _ ≤ -c / (π * airyN c ^ 2) * (y - x) := by gcongr

/-! ### The window half-width -/

/-- `ϑ′`. -/
noncomputable def windowPhi : ℝ :=
  min (π / 12) (min (airyPhiSteep / 2) (1 / (2 * π * (airyMN_le.choose + 1))))

theorem windowPhi_pos : 0 < windowPhi := by
  have := airyPhiSteep_pos
  have := airyMN_le.choose_spec.1
  exact lt_min (by positivity) (lt_min (by linarith) (by positivity))

theorem windowPhi_le_pi_twelve : windowPhi ≤ π / 12 := min_le_left _ _

theorem windowPhi_le_airyPhiSteep : windowPhi ≤ airyPhiSteep / 2 := (min_le_right _ _).trans (min_le_left _ _)

theorem windowPhi_mul_MN {x : ℝ} (hx : x ≤ 0) :
    windowPhi * (airyM x * airyN x) ≤ 1 / (2 * π) := by
  have hK := airyMN_le.choose_spec
  have h1 : windowPhi ≤ 1 / (2 * π * (airyMN_le.choose + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2 := hK.2 x hx
  have hMN : 0 ≤ airyM x * airyN x := (mul_pos (airyM_pos x) (airyN_pos x)).le
  have hp := Real.pi_pos
  have hc : 0 < airyMN_le.choose + 1 := by linarith [hK.1]
  calc windowPhi * (airyM x * airyN x) ≤ 1 / (2 * π * (airyMN_le.choose + 1)) *
        (airyMN_le.choose + 1) :=
        mul_le_mul h1 (by linarith) hMN (div_pos one_pos (mul_pos (by positivity) hc)).le
    _ = 1 / (2 * π) := by field_simp

/-- `|sin s| ≥ (2/π)|s|` for `|s| ≤ π/2`. -/
theorem two_div_pi_mul_le_abs_sin {s : ℝ} (hs : |s| ≤ π / 2) : 2 / π * |s| ≤ |Real.sin s| := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
      linarith [(abs_le.1 hs).2, Real.pi_pos]))]
    exact Real.mul_le_sin h (by linarith [(abs_le.1 hs).2])
  · rw [abs_of_neg h, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h (by
      linarith [(abs_le.1 hs).1, Real.pi_pos]))]
    have := Real.mul_le_sin (x := -s) (by linarith) (by linarith [(abs_le.1 hs).1])
    rw [Real.sin_neg] at this; linarith

theorem abs_sin_airyPhi_sub (x : ℝ) (j : ℕ) :
    |Real.sin (airyPhi x)| = |Real.sin (airyPhi x - j * π)| := by
  rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **In the window**: `|Ai′(x)| ≥ (2/π)|ϕ(x) − jπ|N(x)`. -/
theorem windowD_airyAiD_lower {x : ℝ} {j : ℕ} (hϕ : |airyPhi x - j * π| ≤ windowPhi) :
    2 / π * |airyPhi x - j * π| * airyN x ≤ |Airy.AiD x| := by
  rw [dlmf_9_8_5, abs_mul, abs_of_pos (airyN_pos x), mul_comm (airyN x), abs_sin_airyPhi_sub x j]
  refine mul_le_mul_of_nonneg_right (two_div_pi_mul_le_abs_sin ?_) (airyN_pos x).le
  linarith [windowPhi_le_pi_twelve, Real.pi_pos]

/-- **In the window**: `|Ai′(x)| ≤ ϑ′N(x)`. -/
theorem windowD_airyAiD_upper {x : ℝ} {j : ℕ} (hϕ : |airyPhi x - j * π| ≤ windowPhi) :
    |Airy.AiD x| ≤ windowPhi * airyN x := by
  rw [dlmf_9_8_5, abs_mul, abs_of_pos (airyN_pos x), mul_comm (airyN x), abs_sin_airyPhi_sub x j]
  exact mul_le_mul_of_nonneg_right ((Real.abs_sin_le_abs).trans hϕ) (airyN_pos x).le

/-- **In the window**: `|Ai(x)|N(x) ≥ 1/(2π)` (Wronskian). -/
theorem windowD_airyAi {x : ℝ} (hx : x ≤ 0) {j : ℕ} (hϕ : |airyPhi x - j * π| ≤ windowPhi) :
    1 / (2 * π) ≤ |Airy.Ai x| * airyN x := by
  have hW := airy_wronskian_real x
  have hAiD := windowD_airyAiD_upper hϕ
  have hBi := (airyM_envelope x).2
  have hBiD := (airyN_envelope x).2
  have hMN := windowPhi_mul_MN hx
  have hp := Real.pi_pos
  have h1 : |Airy.AiD x * Airy.Bi x| ≤ 1 / (2 * π) := by
    rw [abs_mul]
    calc |Airy.AiD x| * |Airy.Bi x| ≤ windowPhi * airyN x * airyM x :=
          mul_le_mul hAiD hBi (abs_nonneg _)
            (by have := windowPhi_pos; have := airyN_pos x; positivity)
      _ = windowPhi * (airyM x * airyN x) := by ring
      _ ≤ _ := hMN
  have h2 : 1 / (2 * π) ≤ |Airy.Ai x * Airy.BiD x| := by
    have : Airy.Ai x * Airy.BiD x = 1 / π + Airy.AiD x * Airy.Bi x := by linarith
    rw [this]
    have h3 := abs_sub_abs_le_abs_sub (1 / π) (-(Airy.AiD x * Airy.Bi x))
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / π), abs_neg, sub_neg_eq_add] at h3
    have : 1 / π = 2 * (1 / (2 * π)) := by field_simp
    linarith
  rw [abs_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hBiD (abs_nonneg _))

/-- **Off all windows** (`x ≤ 0`): `|Ai′(x)| ≥ (2/π)ϑ′N(x)`. -/
theorem off_windowD_airyAiD {x : ℝ} (hoff : ∀ j : ℕ, windowPhi < |airyPhi x - j * π|) :
    2 / π * windowPhi * airyN x ≤ |Airy.AiD x| := by
  have hϕ0 : -(π / 6) ≤ airyPhi x := airyPhi_ge x
  set ϕ := airyPhi x
  set k : ℤ := ⌊ϕ / π + 1 / 2⌋
  have hp := Real.pi_pos
  have hk1 : (k : ℝ) ≤ ϕ / π + 1 / 2 := Int.floor_le _
  have hk2 : ϕ / π + 1 / 2 < k + 1 := Int.lt_floor_add_one _
  have a1 : (k : ℝ) * π ≤ ϕ + 1 / 2 * π := by
    have := mul_le_mul_of_nonneg_right hk1 hp.le
    rwa [add_mul, div_mul_cancel₀ _ hp.ne'] at this
  have a2 : ϕ + 1 / 2 * π < (k + 1) * π := by
    have := mul_lt_mul_of_pos_right hk2 hp
    rwa [add_mul, div_mul_cancel₀ _ hp.ne'] at this
  have hd : |ϕ - k * π| ≤ π / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hk0 : 0 ≤ k := by
    by_contra hc; push Not at hc
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hc
    nlinarith
  have hfar : windowPhi ≤ |ϕ - k * π| := by
    have := hoff k.toNat
    rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk0] at this
    exact this.le
  have hs : |Real.sin ϕ| = |Real.sin (ϕ - k * π)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [dlmf_9_8_5, abs_mul, abs_of_pos (airyN_pos x), hs, mul_comm (airyN x)]
  refine mul_le_mul_of_nonneg_right ?_ (airyN_pos x).le
  calc 2 / π * windowPhi ≤ 2 / π * |ϕ - k * π| := by gcongr
    _ ≤ _ := two_div_pi_mul_le_abs_sin hd

/-! ### The window intervals (indexed from `j = 0`; the `j`-th holds `a′_{j+1}`) -/

/-- Left end `ϕ⁻¹(jπ + ϑ′)`. -/
noncomputable def winDL (j : ℕ) : ℝ := invIic airyPhi (j * π + windowPhi)

/-- Right end `ϕ⁻¹(jπ − ϑ′)`. -/
noncomputable def winDR (j : ℕ) : ℝ := invIic airyPhi (j * π - windowPhi)

theorem airyPhi_zero_le_of {j : ℕ} {s : ℝ} (hs : j * π - windowPhi ≤ s) : airyPhi 0 ≤ s := by
  rw [airyPhi_zero]
  have : (0 : ℝ) ≤ j * π := by positivity
  linarith [windowPhi_le_pi_twelve, Real.pi_pos]

theorem winDL_spec (j : ℕ) : winDL j ≤ 0 ∧ airyPhi (winDL j) = j * π + windowPhi :=
  invIic_spec continuous_airyPhi exists_airyPhi_ge
    (airyPhi_zero_le_of (by linarith [windowPhi_pos]))

theorem winDR_spec (j : ℕ) : winDR j ≤ 0 ∧ airyPhi (winDR j) = j * π - windowPhi :=
  invIic_spec continuous_airyPhi exists_airyPhi_ge (airyPhi_zero_le_of le_rfl)

theorem airyZeroAD_succ_spec (j : ℕ) :
    airyZeroAD (j + 1) < 0 ∧ airyPhi (airyZeroAD (j + 1)) = j * π := by
  obtain ⟨h1, h2⟩ := airyZeroAD_spec (k := j + 1) (by omega)
  refine ⟨h1, ?_⟩
  rw [h2]; push_cast; ring

/-- `x ∈ [winDL j, winDR j] ↔ |ϕ(x) − jπ| ≤ ϑ′` (`x ≤ 0`). -/
theorem mem_winD_iff (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    x ∈ Icc (winDL j) (winDR j) ↔ |airyPhi x - j * π| ≤ windowPhi := by
  obtain ⟨hL0, hL⟩ := winDL_spec j
  obtain ⟨hR0, hR⟩ := winDR_spec j
  have hA := airyPhi_strictAntiOn
  constructor
  · rintro ⟨h1, h2⟩
    have a := hA.antitoneOn (show winDL j ∈ Iic 0 from hL0) (show x ∈ Iic 0 from hx) h1
    have b := hA.antitoneOn (show x ∈ Iic 0 from hx) (show winDR j ∈ Iic 0 from hR0) h2
    rw [abs_le]; constructor <;> linarith
  · intro h
    rw [abs_le] at h
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc
      have := hA (show x ∈ Iic 0 from hx) (show winDL j ∈ Iic 0 from hL0) hc; linarith
    · by_contra hc; push Not at hc
      have := hA (show winDR j ∈ Iic 0 from hR0) (show x ∈ Iic 0 from hx) hc; linarith

theorem winD_le_zero {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDL j) (winDR j)) : x ≤ 0 :=
  hx.2.trans (winDR_spec j).1

theorem winD_phi {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDL j) (winDR j)) :
    |airyPhi x - j * π| ≤ windowPhi :=
  (mem_winD_iff j (winD_le_zero hx)).1 hx

theorem airyZeroAD_mem_winD (j : ℕ) : airyZeroAD (j + 1) ∈ Icc (winDL j) (winDR j) := by
  obtain ⟨h1, h2⟩ := airyZeroAD_succ_spec j
  rw [mem_winD_iff j h1.le, h2, sub_self, abs_zero]
  exact windowPhi_pos.le

/-- The windows lie left of `X₀`. -/
theorem winD_le_phiX0 {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDL j) (winDR j)) : x ≤ phiX0 := by
  refine le_phiX0 (winD_le_zero hx) ?_
  have h := (abs_le.1 (winD_phi hx)).1
  have : (0 : ℝ) ≤ j * π := by positivity
  linarith [windowPhi_le_pi_twelve]

/-- In the window, `c|x − a′|√(1 − max) ≤ |ϕ(x) − jπ|` and `|x − a′| ≤ 1/2`. -/
theorem winD_dist {j : ℕ} {x : ℝ} (hx : x ∈ Icc (winDL j) (winDR j)) :
    airyPhiSteep * |x - airyZeroAD (j + 1)| * √(1 - max x (airyZeroAD (j + 1))) ≤
        |airyPhi x - j * π| ∧ |x - airyZeroAD (j + 1)| ≤ 1 / 2 := by
  have ha := airyZeroAD_mem_winD j
  have h1 := phi_dist (winD_le_phiX0 hx) (winD_le_phiX0 ha)
  rw [(airyZeroAD_succ_spec j).2] at h1
  refine ⟨h1, ?_⟩
  have hs : 1 ≤ √(1 - max x (airyZeroAD (j + 1))) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - max x (airyZeroAD (j + 1)) by
      linarith [max_le (winD_le_zero hx) (winD_le_zero ha)])
    rwa [Real.sqrt_one] at this
  have h2 : airyPhiSteep * |x - airyZeroAD (j + 1)| ≤ windowPhi :=
    (le_mul_of_one_le_right (by have := airyPhiSteep_pos; positivity) hs).trans (h1.trans (winD_phi hx))
  have h3 := windowPhi_le_airyPhiSteep
  have := airyPhiSteep_pos
  by_contra hc; push Not at hc
  have : airyPhiSteep * (1 / 2) < airyPhiSteep * |x - airyZeroAD (j + 1)| := mul_lt_mul_of_pos_left hc airyPhiSteep_pos
  linarith

theorem winD_succ_lt (j : ℕ) : winDR (j + 1) < winDL j := by
  obtain ⟨hR0, hR⟩ := winDR_spec (j + 1)
  obtain ⟨hL0, hL⟩ := winDL_spec j
  have hϑ : 2 * windowPhi < π := by linarith [windowPhi_le_pi_twelve, Real.pi_pos]
  by_contra hc
  push Not at hc
  have := airyPhi_strictAntiOn.antitoneOn (show winDL j ∈ Iic 0 from hL0)
    (show winDR (j + 1) ∈ Iic 0 from hR0) hc
  push_cast at hR
  linarith

theorem sin_winDL (j : ℕ) :
    Real.sin (airyPhi (winDL j)) = (-1) ^ j * Real.sin windowPhi := by
  rw [(winDL_spec j).2, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring

theorem sin_winDR (j : ℕ) :
    Real.sin (airyPhi (winDR j)) = -((-1) ^ j * Real.sin windowPhi) := by
  rw [(winDR_spec j).2, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring

/-! ### `C₀′` is bounded on `(−∞, 0]` -/

theorem deriv_unifCc_eq_neg' (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    ((deriv (unifCc k) ζ : ℝ) : ℂ) = MvPolynomial.aeval (ptNeg ζ) (ufDpoly (ufCkPoly k)) := by
  rw [deriv_eq_ueFun (fun t ht => by rw [ueFun_eq ht, unifCc_eq_ueEv k ht]) hζ.ne,
    ueFun_eq hζ.ne, ← ufEvNeg_ueι hζ, ← ufD_ueι, ueι_ueC, ← mk_ufCkPoly, ufD_mk, ufEvNeg_mk]

/-- **`|C_k′(ζ)| ≤ C` on `(−∞, 0]`**. -/
theorem deriv_unifCc_bound (k : ℕ) : ∃ C : ℝ, ∀ ζ ≤ 0, |deriv (unifCc k) ζ| ≤ C := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le ((UfWt.ckPoly_neg k).dpoly)
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    ((contDiff_unifCc k).continuous_deriv (by simp)).continuousOn
  refine ⟨max |C₁| C₂, fun ζ hζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have hb := h₁ ζ h
    rw [← deriv_unifCc_eq_neg' k (by linarith), Complex.norm_real, Real.norm_eq_abs] at hb
    have hs : 1 ≤ √(-ζ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hp : (√(-ζ)) ^ ((1 : ℤ) - 2) ≤ 1 := by
      rw [show ((1 : ℤ) - 2) = -1 by norm_num, zpow_neg, zpow_one]
      exact inv_le_one_of_one_le₀ hs
    calc |deriv (unifCc k) ζ| ≤ C₁ * (√(-ζ)) ^ ((1 : ℤ) - 2) := hb
      _ ≤ |C₁| * 1 := by
        rcases le_or_gt 0 C₁ with hc | hc
        · rw [abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hp hc
        · have : 0 ≤ (√(-ζ)) ^ ((1 : ℤ) - 2) := by positivity
          nlinarith [abs_nonneg C₁]
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  · have hb := h₂ ζ ⟨h.le, hζ⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right _ _)

/-- `C_k` is Lipschitz on `(−∞, 0]`. -/
theorem unifCc_lip (k : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ≤ 0 → b ≤ 0 →
    |unifCc k b - unifCc k a| ≤ L * |b - a| := by
  obtain ⟨C, hC⟩ := deriv_unifCc_bound k
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  refine ⟨C, hC0, fun a b ha hb => ?_⟩
  have hd : ∀ t, HasDerivAt (unifCc k) (deriv (unifCc k) t) t := fun t =>
    ((contDiff_unifCc k).differentiable (by simp) t).hasDerivAt
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := unifCc k)
    (C := C) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hC t (by rcases le_total a b with h | h
                     · rw [uIcc_of_le h] at ht; exact ht.2.trans hb
                     · rw [uIcc_of_ge h] at ht; exact ht.2.trans ha))
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

end Azurite.DLMF
