/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.HalfPlaneLog
public import Azurite.Texts.DLMF.Chapter9.Section9Zeros
public import Azurite.Texts.DLMF.Chapter9.Section7Rot
public import Azurite.Texts.DLMF.Chapter9.Section2Connection

@[expose] public section

/-!
# The phase functions off the real axis (after Nemes 2021)

For `ζ` in the closed right half-plane put `y = (3ζ/2)^{2/3}` (`airyY`, so `ζ = ⅔ y^{3/2}`,
`airyZeta_airyY`) and `z_± = y e^{±πi/3}`. Then

  `Q(ζ) = e^{−πi/6} e^{−2iζ} Ai(z₋)/Ai(z₊)`   (`airyQ`)

is continuous and zero-free on `ℜζ ≥ 0` (§9.9(i)), holomorphic and zero-free on the slit plane,
and `Q = (1 + r₋)/(1 + r₊)` with `|r_±| ≤ u₁ 8√2/|ζ|` (9.7.5 rotated, `airyAi_rot_eq`).

For real `ζ = ξ = ⅔(−x)^{3/2}` (`x < 0`), `Q(ξ) = e^{2i(θ(x) − π/4 − ξ)}`: by 9.2.11,
`Bi(x) + iAi(x) = 2e^{πi/6} Ai(x e^{2πi/3})`, and `x e^{2πi/3} = y e^{−πi/3}`.
In Nemes's notation `Q = e^{2i(Θ_{1/3}(ζ) − ζ)}`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### `y = (3ζ/2)^{2/3}` -/

/-- `y = (3ζ/2)^{2/3}`. -/
noncomputable def airyY (ζ : ℂ) : ℂ := (3 / 2 * ζ) ^ (2 / 3 : ℂ)

theorem airyY_zero : airyY 0 = 0 := by
  simp [airyY, zero_cpow (by norm_num : (2 / 3 : ℂ) ≠ 0)]

theorem three_halves_mul_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) : 3 / 2 * ζ ≠ 0 :=
  mul_ne_zero (by norm_num) hζ

theorem arg_three_halves_mul (ζ : ℂ) : arg (3 / 2 * ζ) = arg ζ := by
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, arg_ofReal_mul (by norm_num) _]

theorem log_airyY {ζ : ℂ} (hζ : ζ ≠ 0) : log (airyY ζ) = 2 / 3 * log (3 / 2 * ζ) := by
  rw [airyY, cpow_def_of_ne_zero (three_halves_mul_ne_zero hζ), log_exp]
  · ring
  · have := neg_pi_lt_arg (3 / 2 * ζ)
    simp [log_im]; nlinarith [Real.pi_pos]
  · have := arg_le_pi (3 / 2 * ζ)
    simp [log_im]; nlinarith [Real.pi_pos]

theorem airyY_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) : airyY ζ ≠ 0 := by
  rw [airyY, Ne, cpow_eq_zero_iff]; exact fun h => three_halves_mul_ne_zero hζ h.1

theorem arg_airyY {ζ : ℂ} (hζ : ζ ≠ 0) : arg (airyY ζ) = 2 / 3 * arg ζ := by
  rw [← log_im, log_airyY hζ]
  simp [log_im, arg_three_halves_mul]

theorem airyZeta_airyY (ζ : ℂ) : airyZeta (airyY ζ) = ζ := by
  rw [airyZeta, airyY, ← cpow_mul]
  · norm_num; ring
  · have := neg_pi_lt_arg (3 / 2 * ζ)
    simp [log_im]; nlinarith [Real.pi_pos]
  · have := arg_le_pi (3 / 2 * ζ)
    simp [log_im]; nlinarith [Real.pi_pos]

theorem differentiableAt_airyY {ζ : ℂ} (hζ : ζ ∈ slitPlane) : DifferentiableAt ℂ airyY ζ := by
  refine (differentiableAt_const _ |>.mul differentiableAt_id).cpow_const ?_
  rw [mem_slitPlane_iff] at hζ ⊢
  rcases hζ with h | h
  · left; simp; linarith
  · right; simpa using h

theorem continuousOn_airyY : ContinuousOn airyY closedRHP := by
  intro ζ hζ
  refine (ContinuousAt.comp (g := fun w : ℂ => w ^ (2 / 3 : ℂ)) ?_
    (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  refine continuousAt_cpow_const_of_re_pos ?_ (by norm_num)
  left
  have : 0 ≤ ζ.re := hζ
  simp
  linarith

/-! ### `z_± = y e^{±πi/3}` -/

/-- `z₊ = y e^{πi/3}`. -/
noncomputable def airyZp (ζ : ℂ) : ℂ := airyY ζ * cexp (((π / 3 : ℝ) : ℂ) * I)

/-- `z₋ = y e^{−πi/3}`. -/
noncomputable def airyZm (ζ : ℂ) : ℂ := airyY ζ * cexp (((-(π / 3) : ℝ) : ℂ) * I)

theorem abs_arg_airyY_lt {ζ : ℂ} (hζ : ζ ∈ slitPlane) : |arg (airyY ζ)| < 2 * π / 3 := by
  have h0 := slitPlane_ne_zero hζ
  rw [arg_airyY h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  have := abs_lt.2 ⟨neg_pi_lt_arg ζ, lt_of_le_of_ne (arg_le_pi ζ) (mem_slitPlane_iff_arg.1 hζ).1⟩
  nlinarith

theorem airyZp_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ slitPlane) : airyZp ζ ∈ slitPlane := by
  have hy := airyY_ne_zero (slitPlane_ne_zero hζ)
  have ha := abs_lt.1 (abs_arg_airyY_lt hζ)
  rw [mem_slitPlane_iff_arg, airyZp, airy_arg_rot hy (by linarith) (by linarith)]
  exact ⟨by linarith, mul_ne_zero hy (Complex.exp_ne_zero _)⟩

theorem airyZm_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ slitPlane) : airyZm ζ ∈ slitPlane := by
  have hy := airyY_ne_zero (slitPlane_ne_zero hζ)
  have ha := abs_lt.1 (abs_arg_airyY_lt hζ)
  rw [mem_slitPlane_iff_arg, airyZm, airy_arg_rot hy (by linarith) (by linarith)]
  exact ⟨by linarith, mul_ne_zero hy (Complex.exp_ne_zero _)⟩

theorem airyAi_ne_zero_of_slit {w : ℂ} (hw : w ∈ slitPlane) : airyAi w ≠ 0 :=
  airyAi_ne_zero (by rw [mem_slitPlane_iff] at hw; rcases hw with h | h; left; exact h.le; right; exact h)

theorem airyAiD_ne_zero_of_slit {w : ℂ} (hw : w ∈ slitPlane) : airyAiD w ≠ 0 :=
  airyAiD_ne_zero (by rw [mem_slitPlane_iff] at hw; rcases hw with h | h; left; exact h.le; right; exact h)

theorem slit_or_zero_of_closedRHP {ζ : ℂ} (hζ : ζ ∈ closedRHP) : ζ = 0 ∨ ζ ∈ slitPlane := by
  by_cases h : ζ = 0
  · left; exact h
  · right; exact rhp_mem_slitPlane hζ h

theorem airyZp_zero : airyZp 0 = 0 := by simp [airyZp, airyY_zero]
theorem airyZm_zero : airyZm 0 = 0 := by simp [airyZm, airyY_zero]

theorem airyAi_zero_ne : airyAi 0 ≠ 0 := airyAi_ne_zero (Or.inl le_rfl)
theorem airyAiD_zero_ne : airyAiD 0 ≠ 0 := airyAiD_ne_zero (Or.inl le_rfl)

theorem continuousOn_airyZp : ContinuousOn airyZp closedRHP :=
  continuousOn_airyY.mul continuousOn_const
theorem continuousOn_airyZm : ContinuousOn airyZm closedRHP :=
  continuousOn_airyY.mul continuousOn_const

theorem differentiableAt_airyZp {ζ : ℂ} (hζ : ζ ∈ slitPlane) : DifferentiableAt ℂ airyZp ζ :=
  (differentiableAt_airyY hζ).mul (differentiableAt_const _)
theorem differentiableAt_airyZm {ζ : ℂ} (hζ : ζ ∈ slitPlane) : DifferentiableAt ℂ airyZm ζ :=
  (differentiableAt_airyY hζ).mul (differentiableAt_const _)

theorem cexp_pi_div_two_I : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
  rw [exp_mul_I]; push_cast; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

theorem cexp_neg_pi_div_two_I : cexp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
  rw [exp_mul_I]; push_cast
  simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-! ### `Q` for `θ` -/

/-- `Q(ζ) = e^{−πi/6} e^{−2iζ} Ai(z₋)/Ai(z₊)` (`= e^{2i(Θ_{1/3}(ζ) − ζ)}`). -/
noncomputable def airyQ (ζ : ℂ) : ℂ :=
  cexp (-(π * I / 6)) * cexp (-(2 * ζ * I)) * airyAi (airyZm ζ) / airyAi (airyZp ζ)

theorem airyAi_airyZp_ne {ζ : ℂ} (hζ : ζ ∈ closedRHP ∨ ζ ∈ slitPlane) : airyAi (airyZp ζ) ≠ 0 := by
  rcases hζ with h | h
  · rcases slit_or_zero_of_closedRHP h with h0 | hs
    · rw [h0, airyZp_zero]; exact airyAi_zero_ne
    · exact airyAi_ne_zero_of_slit (airyZp_mem_slitPlane hs)
  · exact airyAi_ne_zero_of_slit (airyZp_mem_slitPlane h)

theorem airyAi_airyZm_ne {ζ : ℂ} (hζ : ζ ∈ closedRHP ∨ ζ ∈ slitPlane) : airyAi (airyZm ζ) ≠ 0 := by
  rcases hζ with h | h
  · rcases slit_or_zero_of_closedRHP h with h0 | hs
    · rw [h0, airyZm_zero]; exact airyAi_zero_ne
    · exact airyAi_ne_zero_of_slit (airyZm_mem_slitPlane hs)
  · exact airyAi_ne_zero_of_slit (airyZm_mem_slitPlane h)

theorem continuousOn_airyQ : ContinuousOn airyQ closedRHP := by
  have h1 : ContinuousOn (fun ζ => airyAi (airyZm ζ)) closedRHP :=
    differentiable_airyAi.continuous.comp_continuousOn continuousOn_airyZm
  have h2 : ContinuousOn (fun ζ => airyAi (airyZp ζ)) closedRHP :=
    differentiable_airyAi.continuous.comp_continuousOn continuousOn_airyZp
  exact ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul h1).div h2
    fun ζ hζ => airyAi_airyZp_ne (Or.inl hζ)

theorem differentiableOn_airyQ : DifferentiableOn ℂ airyQ slitPlane := fun ζ hζ => by
  have h1 := (differentiable_airyAi _).comp ζ (differentiableAt_airyZm hζ)
  have h2 := (differentiable_airyAi _).comp ζ (differentiableAt_airyZp hζ)
  exact (((differentiableAt_const _).mul (by fun_prop)).mul h1).div h2
    (airyAi_airyZp_ne (Or.inr hζ)) |>.differentiableWithinAt

theorem airyQ_ne_zero {ζ : ℂ} (hζ : ζ ∈ closedRHP ∨ ζ ∈ slitPlane) : airyQ ζ ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (airyAi_airyZm_ne hζ)) (airyAi_airyZp_ne hζ)

/-- The constant `K₀ = u₁/(sin³(π/6) sin^{1/2}(π/6))` of the rotated 9.7.5. -/
noncomputable def airyK0 : ℝ := airyU 1 / ((1 / 2) ^ 3 * Real.sqrt (1 / 2))

theorem airyK0_pos : 0 < airyK0 := by
  unfold airyK0; have := airyU_pos 1; positivity

theorem sin_pi_third_half : Real.sin (π / 3 / 2) = 1 / 2 := by
  rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]

/-- **`Q = 1 + O(1/ζ)`.** For `ℜζ ≥ 0`, `|ζ| ≥ 8K₀ + 1`: `|Q(ζ) − 1| ≤ 4K₀/|ζ|`. -/
theorem norm_airyQ_sub_one_le {ζ : ℂ} (hre : 0 ≤ ζ.re) (hR : 8 * airyK0 + 1 ≤ ‖ζ‖) :
    ‖airyQ ζ - 1‖ ≤ 4 * airyK0 / ‖ζ‖ := by
  have hK := airyK0_pos
  have hζn : 0 < ‖ζ‖ := by linarith
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hζn
  have hs : ζ ∈ slitPlane := rhp_mem_slitPlane hre hζ0
  have hy := airyY_ne_zero hζ0
  have harg : |arg (airyY ζ)| ≤ π / 3 := by
    rw [arg_airyY hζ0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have := abs_arg_le_pi_div_two_iff.2 hre
    nlinarith
  obtain ⟨rp, hrp, hp⟩ := airyAi_rot_eq hy (θ := π / 3) (δ := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by
      rw [abs_le] at harg ⊢; constructor <;> linarith) 1
  obtain ⟨rm, hrm, hm⟩ := airyAi_rot_eq hy (θ := -(π / 3)) (δ := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by
      rw [abs_le] at harg ⊢; constructor <;> linarith) 1
  rw [airyZeta_airyY] at hp hm
  rw [airyZeta_airyY, sin_pi_third_half] at hrp hrm
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, div_one, airyU] at hp hm
  have hb : ∀ r : ℂ, ‖r‖ ≤ airyU 1 / (‖ζ‖ ^ 1 * (1 / 2) ^ (3 * 1) * Real.sqrt (1 / 2)) →
      ‖r‖ ≤ airyK0 / ‖ζ‖ := fun r h => by
    refine h.trans (le_of_eq ?_)
    unfold airyK0; field_simp; ring
  have hrp' := hb rp hrp
  have hrm' := hb rm hrm
  have hIp : cexp (3 / 2 * ((π / 3 : ℝ) : ℂ) * I) = I := by
    rw [show (3 / 2 : ℂ) * ((π / 3 : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      cexp_pi_div_two_I]
  have hIm : cexp (3 / 2 * ((-(π / 3) : ℝ) : ℂ) * I) = -I := by
    rw [show (3 / 2 : ℂ) * ((-(π / 3) : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
      cexp_neg_pi_div_two_I]
  rw [hIp, Complex.ofReal_one] at hp
  rw [hIm, Complex.ofReal_one] at hm
  have hAp := airyAi_airyZp_ne (Or.inr hs)
  have hexp : cexp (-(π * I / 6)) * cexp (-(2 * ζ * I)) *
      (cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) * cexp (ζ * I)) =
      cexp (1 / 4 * ((-(π / 3) : ℝ) : ℂ) * I) * cexp (ζ * -I) := by
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have hkey : airyQ ζ * (1 + rp) = 1 + rm := by
    rw [← hp, ← hm, airyQ, airyZp, airyZm]
    rw [airyZp] at hAp
    generalize airyAi (airyY ζ * cexp (((-(π / 3) : ℝ) : ℂ) * I)) = A at *
    generalize airyAi (airyY ζ * cexp (((π / 3 : ℝ) : ℂ) * I)) = B at *
    generalize cexp (-(π * I / 6)) = E1 at *
    generalize cexp (-(2 * ζ * I)) = E2 at *
    generalize cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) = E3 at *
    generalize cexp (ζ * I) = E4 at *
    generalize cexp (1 / 4 * ((-(π / 3) : ℝ) : ℂ) * I) = E5 at *
    generalize cexp (ζ * -I) = E6 at *
    field_simp
    linear_combination (airyY ζ ^ (1 / 4 : ℂ) * A) * hexp
  have hrp8 : ‖rp‖ ≤ 1 / 2 := by
    refine hrp'.trans ?_
    rw [div_le_iff₀ hζn]; linarith
  have h1p : 1 / 2 ≤ ‖1 + rp‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-rp)
    rw [norm_neg, sub_neg_eq_add, norm_one] at this
    linarith
  have h1p0 : 1 + rp ≠ 0 := fun h => by rw [h, norm_zero] at h1p; norm_num at h1p
  have hQ : airyQ ζ - 1 = (rm - rp) / (1 + rp) := by
    rw [eq_div_iff h1p0, sub_mul, hkey]; ring
  rw [hQ, norm_div]
  rw [div_le_iff₀ (by linarith)]
  calc ‖rm - rp‖ ≤ ‖rm‖ + ‖rp‖ := norm_sub_le _ _
    _ ≤ airyK0 / ‖ζ‖ + airyK0 / ‖ζ‖ := add_le_add hrm' hrp'
    _ = 4 * airyK0 / ‖ζ‖ * (1 / 2) := by ring
    _ ≤ 4 * airyK0 / ‖ζ‖ * ‖1 + rp‖ := by gcongr

end Azurite.DLMF
