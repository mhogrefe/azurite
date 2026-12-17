/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8NemesRepr
public import Azurite.Texts.DLMF.Chapter9.Section7AiDReal

@[expose] public section

/-!
# Nemes's integral representation of the phase `ϕ`

The `Ai′` analogue of `Section8NemesQ`/`Section8NemesRepr`:
`Q̃(ζ) = e^{πi/6} e^{−2iζ} Ai′(z₋)/Ai′(z₊)` (`airyQD`) is `1 + O(1/ζ)` on `ℜζ ≥ 0`, equals
`e^{2i(ϕ(x) + π/4 − ξ)}` on the positive axis and `2e^{2s}|Ai′(r)|/(Bi′(r) − i|Ai′(r)|)` on the
imaginary axis, whence
`ϕ(x) − ⅔(−x)^{3/2} + π/4 = (ξ/π) ∫₀^∞ β(s)/(ξ² + s²) ds`, `β(s) = arctan(−Ai′(r)/Bi′(r))`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### 9.2.11 differentiated -/

/-- `2e^{2πi/3} Ai′(ze^{2πi/3}) = e^{πi/3}(Ai′(z) − iBi′(z))`. -/
theorem dlmf_9_2_11_lower_deriv (z : ℂ) :
    2 * cexp (2 * π * I / 3) * airyAiD (z * cexp (2 * π * I / 3)) =
      cexp (π * I / 3) * (airyAiD z - I * airyBiD z) := by
  set c := cexp (2 * π * I / 3)
  have h1 : HasDerivAt (fun w => 2 * airyAi (w * c)) (2 * (airyAiD (z * c) * c)) z := by
    have := ((hasDerivAt_airyAi (z * c)).comp z (hasDerivAt_mul_const c)).const_mul 2
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun w => cexp (π * I / 3) * (airyAi w - I * airyBi w))
      (cexp (π * I / 3) * (airyAiD z - I * airyBiD z)) z :=
    ((hasDerivAt_airyAi z).sub ((hasDerivAt_airyBi z).const_mul I)).const_mul _
  have he : (fun w => 2 * airyAi (w * c)) = fun w => cexp (π * I / 3) * (airyAi w - I * airyBi w) :=
    funext dlmf_9_2_11_lower
  rw [he] at h1
  rw [← h1.unique h2]; ring

/-- `2e^{−2πi/3} Ai′(ze^{−2πi/3}) = e^{−πi/3}(Ai′(z) + iBi′(z))`. -/
theorem dlmf_9_2_11_upper_deriv (z : ℂ) :
    2 * cexp (-(2 * π * I / 3)) * airyAiD (z * cexp (-(2 * π * I / 3))) =
      cexp (-(π * I / 3)) * (airyAiD z + I * airyBiD z) := by
  set c := cexp (-(2 * π * I / 3))
  have h1 : HasDerivAt (fun w => 2 * airyAi (w * c)) (2 * (airyAiD (z * c) * c)) z := by
    have := ((hasDerivAt_airyAi (z * c)).comp z (hasDerivAt_mul_const c)).const_mul 2
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun w => cexp (-(π * I / 3)) * (airyAi w + I * airyBi w))
      (cexp (-(π * I / 3)) * (airyAiD z + I * airyBiD z)) z :=
    ((hasDerivAt_airyAi z).add ((hasDerivAt_airyBi z).const_mul I)).const_mul _
  have he : (fun w => 2 * airyAi (w * c)) =
      fun w => cexp (-(π * I / 3)) * (airyAi w + I * airyBi w) :=
    funext dlmf_9_2_11_upper
  rw [he] at h1
  rw [← h1.unique h2]; ring

/-! ### `Q̃` for `ϕ` -/

theorem airyAiD_ne_zero_of_slit' {w : ℂ} (hw : w ∈ slitPlane) : airyAiD w ≠ 0 :=
  airyAiD_ne_zero_of_slit hw

/-- `Q̃(ζ) = e^{πi/6} e^{−2iζ} Ai′(z₋)/Ai′(z₊)`. -/
noncomputable def airyQD (ζ : ℂ) : ℂ :=
  cexp (π * I / 6) * cexp (-(2 * ζ * I)) * airyAiD (airyZm ζ) / airyAiD (airyZp ζ)

theorem airyAiD_airyZp_ne {ζ : ℂ} (hζ : ζ ∈ closedRHP ∨ ζ ∈ slitPlane) :
    airyAiD (airyZp ζ) ≠ 0 := by
  rcases hζ with h | h
  · rcases slit_or_zero_of_closedRHP h with h0 | hs
    · rw [h0, airyZp_zero]; exact airyAiD_zero_ne
    · exact airyAiD_ne_zero_of_slit (airyZp_mem_slitPlane hs)
  · exact airyAiD_ne_zero_of_slit (airyZp_mem_slitPlane h)

theorem airyAiD_airyZm_ne {ζ : ℂ} (hζ : ζ ∈ closedRHP ∨ ζ ∈ slitPlane) :
    airyAiD (airyZm ζ) ≠ 0 := by
  rcases hζ with h | h
  · rcases slit_or_zero_of_closedRHP h with h0 | hs
    · rw [h0, airyZm_zero]; exact airyAiD_zero_ne
    · exact airyAiD_ne_zero_of_slit (airyZm_mem_slitPlane hs)
  · exact airyAiD_ne_zero_of_slit (airyZm_mem_slitPlane h)

theorem differentiable_airyAiD : Differentiable ℂ airyAiD := fun z =>
  (hasDerivAt_airyAiD z).differentiableAt

theorem continuousOn_airyQD : ContinuousOn airyQD closedRHP := by
  have h1 : ContinuousOn (fun ζ => airyAiD (airyZm ζ)) closedRHP :=
    differentiable_airyAiD.continuous.comp_continuousOn continuousOn_airyZm
  have h2 : ContinuousOn (fun ζ => airyAiD (airyZp ζ)) closedRHP :=
    differentiable_airyAiD.continuous.comp_continuousOn continuousOn_airyZp
  exact ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul h1).div h2
    fun ζ hζ => airyAiD_airyZp_ne (Or.inl hζ)

theorem differentiableOn_airyQD : DifferentiableOn ℂ airyQD slitPlane := fun ζ hζ => by
  have h1 := (differentiable_airyAiD _).comp ζ (differentiableAt_airyZm hζ)
  have h2 := (differentiable_airyAiD _).comp ζ (differentiableAt_airyZp hζ)
  exact (((differentiableAt_const _).mul (by fun_prop)).mul h1).div h2
    (airyAiD_airyZp_ne (Or.inr hζ)) |>.differentiableWithinAt

theorem airyQD_ne_zero {ζ : ℂ} (hζ : ζ ∈ closedRHP ∨ ζ ∈ slitPlane) : airyQD ζ ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (airyAiD_airyZm_ne hζ)) (airyAiD_airyZp_ne hζ)

/-- The constant `K̃₀ = (u₁ + u₀/6)/(sin³(π/6) sin^{1/2}(π/6))` of the rotated 9.7.6. -/
noncomputable def airyK0D : ℝ := (airyU 1 + 1 / 6 * airyU 0) / ((1 / 2) ^ 3 * Real.sqrt (1 / 2))

theorem airyK0D_pos : 0 < airyK0D := by
  unfold airyK0D; have := airyU_pos 1; have := airyU_pos 0; positivity

/-- **`Q̃ = 1 + O(1/ζ)`.** For `ℜζ ≥ 0`, `|ζ| ≥ 8K̃₀ + 1`: `|Q̃(ζ) − 1| ≤ 4K̃₀/|ζ|`. -/
theorem norm_airyQD_sub_one_le {ζ : ℂ} (hre : 0 ≤ ζ.re) (hR : 8 * airyK0D + 1 ≤ ‖ζ‖) :
    ‖airyQD ζ - 1‖ ≤ 4 * airyK0D / ‖ζ‖ := by
  have hK := airyK0D_pos
  have hζn : 0 < ‖ζ‖ := by linarith
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hζn
  have hs : ζ ∈ slitPlane := rhp_mem_slitPlane hre hζ0
  have hy := airyY_ne_zero hζ0
  have harg : |arg (airyY ζ)| ≤ π / 3 := by
    rw [arg_airyY hζ0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have := abs_arg_le_pi_div_two_iff.2 hre
    nlinarith
  obtain ⟨rp, hrp, hp⟩ := airyAiD_rot_eq hy (θ := π / 3) (δ := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by
      rw [abs_le] at harg ⊢; constructor <;> linarith) 0
  obtain ⟨rm, hrm, hm⟩ := airyAiD_rot_eq hy (θ := -(π / 3)) (δ := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by
      rw [abs_le] at harg ⊢; constructor <;> linarith) 0
  rw [airyZeta_airyY] at hp hm
  rw [airyZeta_airyY, sin_pi_third_half] at hrp hrm
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, div_one,
    airyV_zero, ofReal_one] at hp hm
  have hb : ∀ r : ℂ, ‖r‖ ≤ (airyU (0 + 1) + (6 * ((0 : ℕ) : ℝ) + 1) / 6 * airyU 0) /
      (‖ζ‖ ^ (0 + 1) * (1 / 2) ^ (3 * (0 + 1)) * Real.sqrt (1 / 2)) →
      ‖r‖ ≤ airyK0D / ‖ζ‖ := fun r h => by
    refine h.trans (le_of_eq ?_)
    unfold airyK0D; push_cast; field_simp; ring
  have hrp' := hb rp hrp
  have hrm' := hb rm hrm
  have hIp : cexp (3 / 2 * ((π / 3 : ℝ) : ℂ) * I) = I := by
    rw [show (3 / 2 : ℂ) * ((π / 3 : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      cexp_pi_div_two_I]
  have hIm : cexp (3 / 2 * ((-(π / 3) : ℝ) : ℂ) * I) = -I := by
    rw [show (3 / 2 : ℂ) * ((-(π / 3) : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
      cexp_neg_pi_div_two_I]
  rw [hIp] at hp
  rw [hIm] at hm
  have hAp := airyAiD_airyZp_ne (Or.inr hs)
  have hy4 : airyY ζ ^ (1 / 4 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hy h.1
  have hexp : cexp (π * I / 6) * cexp (-(2 * ζ * I)) * cexp (ζ * I) *
      cexp (1 / 4 * ((-(π / 3) : ℝ) : ℂ) * I) =
      cexp (ζ * -I) * cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) := by
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have hkey : airyQD ζ * (1 + rp) = 1 + rm := by
    rw [← hp, ← hm, airyQD, airyZp, airyZm]
    rw [airyZp] at hAp
    have hE1 := Complex.exp_ne_zero (1 / 4 * ((π / 3 : ℝ) : ℂ) * I)
    have hE2 := Complex.exp_ne_zero (1 / 4 * ((-(π / 3) : ℝ) : ℂ) * I)
    generalize airyAiD (airyY ζ * cexp (((-(π / 3) : ℝ) : ℂ) * I)) = A at *
    generalize airyAiD (airyY ζ * cexp (((π / 3 : ℝ) : ℂ) * I)) = B at *
    generalize cexp (π * I / 6) = E1 at *
    generalize cexp (-(2 * ζ * I)) = E2 at *
    generalize cexp (1 / 4 * ((π / 3 : ℝ) : ℂ) * I) = E3 at *
    generalize cexp (ζ * I) = E4 at *
    generalize cexp (1 / 4 * ((-(π / 3) : ℝ) : ℂ) * I) = E5 at *
    generalize cexp (ζ * -I) = E6 at *
    generalize airyY ζ ^ (1 / 4 : ℂ) = Y at *
    field_simp
    linear_combination (-A) * hexp
  have hrp8 : ‖rp‖ ≤ 1 / 2 := by
    refine hrp'.trans ?_
    rw [div_le_iff₀ hζn]; linarith
  have h1p : 1 / 2 ≤ ‖1 + rp‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-rp)
    rw [norm_neg, sub_neg_eq_add, norm_one] at this
    linarith
  have h1p0 : 1 + rp ≠ 0 := fun h => by rw [h, norm_zero] at h1p; norm_num at h1p
  have hQ : airyQD ζ - 1 = (rm - rp) / (1 + rp) := by
    rw [eq_div_iff h1p0, sub_mul, hkey]; ring
  rw [hQ, norm_div]
  rw [div_le_iff₀ (by linarith)]
  calc ‖rm - rp‖ ≤ ‖rm‖ + ‖rp‖ := norm_sub_le _ _
    _ ≤ airyK0D / ‖ζ‖ + airyK0D / ‖ζ‖ := add_le_add hrm' hrp'
    _ = 4 * airyK0D / ‖ζ‖ * (1 / 2) := by ring
    _ ≤ 4 * airyK0D / ‖ζ‖ * ‖1 + rp‖ := by gcongr

/-! ### The logarithm of `Q̃` -/

theorem exists_airyQD_log : ∃ L : ℂ → ℂ, ContinuousOn L closedRHP ∧
    DifferentiableOn ℂ L openRHP ∧ (∀ ζ ∈ closedRHP, cexp (L ζ) = airyQD ζ) ∧
    ∀ ζ : ℂ, 0 ≤ ζ.re → 8 * airyK0D + 1 ≤ ‖ζ‖ → ‖L ζ‖ ≤ 3 / 2 * (4 * airyK0D / ‖ζ‖) :=
  exists_log_closedRHP continuousOn_airyQD differentiableOn_airyQD
    (fun _ h => airyQD_ne_zero (Or.inl h)) (fun _ h => airyQD_ne_zero (Or.inr h))
    (by linarith [airyK0D_pos]) (by linarith [airyK0D_pos])
    fun _ h1 h2 => norm_airyQD_sub_one_le h1 h2

/-- A continuous logarithm of `Q̃` on `ℜζ ≥ 0`. -/
noncomputable def airyQDLog : ℂ → ℂ := exists_airyQD_log.choose

theorem continuousOn_airyQDLog : ContinuousOn airyQDLog closedRHP :=
  exists_airyQD_log.choose_spec.1
theorem differentiableOn_airyQDLog : DifferentiableOn ℂ airyQDLog openRHP :=
  exists_airyQD_log.choose_spec.2.1
theorem exp_airyQDLog {ζ : ℂ} (hζ : ζ ∈ closedRHP) : cexp (airyQDLog ζ) = airyQD ζ :=
  exists_airyQD_log.choose_spec.2.2.1 ζ hζ
theorem norm_airyQDLog_le {ζ : ℂ} (hre : 0 ≤ ζ.re) (hR : 8 * airyK0D + 1 ≤ ‖ζ‖) :
    ‖airyQDLog ζ‖ ≤ 3 / 2 * (4 * airyK0D / ‖ζ‖) :=
  exists_airyQD_log.choose_spec.2.2.2 ζ hre hR

/-! ### The positive axis -/

theorem airyPhiD_nemesX {ξ : ℝ} (hξ : 0 ≤ ξ) :
    airyPhiD (nemesX ξ) = airyPhi (nemesX ξ) - ξ := by
  rw [airyPhiD, nemesX_rpow hξ]

/-- **`Q̃` on the positive axis**: `Q̃(ξ) = e^{2i(ϕ(x) + π/4 − ξ)}`. -/
theorem airyQD_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) :
    airyQD ξ = cexp (2 * I * ((airyPhi (nemesX ξ) : ℂ) + π / 4 - ξ)) := by
  set x := nemesX ξ
  have hzm : airyZm ξ = (x : ℂ) * cexp (2 * π * I / 3) := by
    rw [airyZm, airyY_ofReal hξ, cexp_neg_pi_third]; push_cast; ring
  have hzp : airyZp ξ = (x : ℂ) * cexp (-(2 * π * I / 3)) := by
    rw [airyZp, airyY_ofReal hξ, cexp_pi_third]; push_cast; ring
  have hp0 := airyAiD_airyZp_ne (ζ := ξ) (Or.inl (by simp [closedRHP, hξ]))
  have h1 := dlmf_9_2_11_lower_deriv (x : ℂ)
  have h2 := dlmf_9_2_11_upper_deriv (x : ℂ)
  rw [hzp] at hp0
  rw [airyQD, hzm, hzp, div_eq_iff hp0]
  rw [airyAiD_ofReal, airyBiD_ofReal, dlmf_9_8_5, dlmf_9_8_6] at h1 h2
  have hk : cexp (π * I / 6) * cexp (π * I / 3) * I * cexp (-(2 * π * I / 3)) =
      cexp (-(π * I / 3)) * cexp (2 * π * I / 3) := by
    rw [show cexp (π * I / 6) * cexp (π * I / 3) * I * cexp (-(2 * π * I / 3)) =
      cexp (π * I / 6) * cexp (π * I / 3) * cexp (((π / 2 : ℝ) : ℂ) * I) *
        cexp (-(2 * π * I / 3)) by rw [cexp_pi_div_two_I]]
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have hcc : cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hθ : cexp (2 * I * ((airyPhi x : ℂ) + π / 4 - ξ)) =
      cexp ((airyPhi x : ℂ) * I) ^ 2 * cexp (-(2 * ξ * I)) * I := by
    have : cexp (2 * I * ((airyPhi x : ℂ) + π / 4 - ξ)) =
        cexp ((airyPhi x : ℂ) * I) ^ 2 * cexp (-(2 * ξ * I)) * cexp (((π / 2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]; simp only [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [this, cexp_pi_div_two_I]
  rw [hθ, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hcs := Real.cos_sq_add_sin_sq (airyPhi x)
  generalize airyAiD ((x : ℂ) * cexp (2 * π * I / 3)) = Am at *
  generalize airyAiD ((x : ℂ) * cexp (-(2 * π * I / 3))) = Ap at *
  generalize airyN x = N at *
  generalize Real.cos (airyPhi x) = c at *
  generalize Real.sin (airyPhi x) = s at *
  generalize cexp (-(2 * ξ * I)) = E at *
  generalize cexp (π * I / 3) = P at *
  generalize cexp (-(π * I / 3)) = P' at *
  generalize cexp (π * I / 6) = P6 at *
  generalize cexp (2 * π * I / 3) = C at *
  generalize cexp (-(2 * π * I / 3)) = C' at *
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  push_cast at h1 h2
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  linear_combination (norm := ring_nf) (P6 * E * C' / 2) * h1 - ((c + s * I) ^ 2 * E * I * C / 2) * h2 -
    (E * N * (s - I * c) * I / 2) * hk + (P' * C * E * N * (c + s * I) / 2) * hcs' -
    (P6 * E * Am - (c + s * I) ^ 2 * E * I * Ap) * hcc
  simp only [I_sq, I_pow_four, hI3]
  ring_nf

theorem tendsto_airyQDLog_ofReal : Tendsto (fun t : ℝ => airyQDLog t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto (fun t : ℝ => 3 / 2 * (4 * airyK0D / t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (3 / 2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [eventually_ge_atTop (8 * airyK0D + 1)] with t ht
  have hK := airyK0D_pos
  have h0 : 0 ≤ t := by linarith
  have hn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg h0]
  have := norm_airyQDLog_le (ζ := t) (by simpa using h0) (by rw [hn]; exact ht)
  rwa [hn] at this

/-- **`L̃` on the positive axis**: `L̃(ξ) = 2i(ϕ(x) − ⅔(−x)^{3/2} + π/4)`. -/
theorem airyQDLog_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) :
    airyQDLog ξ = 2 * I * ((airyPhiD (nemesX ξ) : ℂ) + π / 4) := by
  set S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ici 0 with hSdef
  set f : ℂ → ℂ := fun ζ => airyQDLog ζ - 2 * I * ((airyPhi (nemesX ζ.re) : ℂ) + π / 4 - ζ.re)
    with hfdef
  have hS : IsPreconnected S := isPreconnected_Ici.image _ continuous_ofReal.continuousOn
  have hSsub : S ⊆ closedRHP := by
    rintro _ ⟨t, ht, rfl⟩; simpa [closedRHP] using ht
  have hfc : ContinuousOn f S := by
    have h1 : Continuous fun ζ : ℂ => (airyPhi (nemesX ζ.re) : ℂ) :=
      continuous_ofReal.comp (continuous_airyPhi.comp (continuous_nemesX.comp continuous_re))
    exact (continuousOn_airyQDLog.mono hSsub).sub (Continuous.continuousOn (by fun_prop))
  have hfe : ∀ ζ ∈ S, cexp (f ζ) = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [hfdef, Complex.exp_sub, exp_airyQDLog (hSsub ⟨t, ht, rfl⟩), ofReal_re,
      airyQD_ofReal (show (0 : ℝ) ≤ t from ht)]
    exact div_self (Complex.exp_ne_zero _)
  have hconst : ∀ t : ℝ, 0 ≤ t → f t = f 0 := fun t ht =>
    eq_of_exp_eq_one hS hfc hfe ⟨t, ht, rfl⟩ ⟨0, le_rfl, by simp⟩
  have h2 : Tendsto (fun t : ℝ => airyPhi (nemesX t) - t) atTop (𝓝 (-(π / 4))) := by
    refine (tendsto_airyPhiD.comp tendsto_nemesX).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact airyPhiD_nemesX ht
  have h3 : Tendsto (fun t : ℝ => ((airyPhi (nemesX t) - t : ℝ) : ℂ)) atTop
      (𝓝 ((-(π / 4) : ℝ) : ℂ)) := (continuous_ofReal.tendsto _).comp h2
  have hlim : Tendsto (fun t : ℝ => f t) atTop (𝓝 0) := by
    have := tendsto_airyQDLog_ofReal.sub ((h3.add_const ((π / 4 : ℝ) : ℂ)).const_mul (2 * I))
    simp only [ofReal_neg, neg_add_cancel, mul_zero, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hfdef, ofReal_re]; push_cast; ring
  have h0 : f 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hconst t ht).symm
  have := hconst ξ hξ
  rw [h0] at this
  simp only [hfdef, ofReal_re] at this
  rw [airyPhiD_nemesX hξ]; push_cast
  linear_combination this

/-! ### Reflection symmetry -/

theorem airyQD_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) : airyQD (conj ζ) = (conj (airyQD ζ))⁻¹ := by
  have hp := airyAiD_airyZp_ne (ζ := ζ) (Or.inl hζ)
  have hm := airyAiD_airyZm_ne (ζ := ζ) (Or.inl hζ)
  rw [airyQD, airyQD, airyZm_conj hζ, airyZp_conj hζ, airyAiD_conj, airyAiD_conj]
  simp only [map_div₀, map_mul, ← Complex.exp_conj, map_neg, conj_I, conj_ofReal, map_ofNat]
  rw [inv_div]
  have hp' : conj (airyAiD (airyZp ζ)) ≠ 0 := (map_ne_zero _).2 hp
  have hm' : conj (airyAiD (airyZm ζ)) ≠ 0 := (map_ne_zero _).2 hm
  field_simp
  simp only [← Complex.exp_add]
  convert Complex.exp_zero using 2; ring

/-- `L̃(ζ̄) = −conj L̃(ζ)`. -/
theorem airyQDLog_conj {ζ : ℂ} (hζ : ζ ∈ closedRHP) :
    airyQDLog (conj ζ) = -conj (airyQDLog ζ) := by
  set f : ℂ → ℂ := fun w => airyQDLog w + conj (airyQDLog (conj w)) with hfdef
  have hfc : ContinuousOn f closedRHP := by
    refine continuousOn_airyQDLog.add (continuous_conj.comp_continuousOn ?_)
    exact continuousOn_airyQDLog.comp continuous_conj.continuousOn fun w hw => closedRHP_conj hw
  have hfe : ∀ w ∈ closedRHP, cexp (f w) = 1 := fun w hw => by
    simp only [hfdef, Complex.exp_add, Complex.exp_conj, exp_airyQDLog hw,
      exp_airyQDLog (closedRHP_conj hw)]
    have hw' : 0 ≤ w.re := hw
    rw [airyQD_conj hw', map_inv₀, Complex.conj_conj]
    exact mul_inv_cancel₀ (airyQD_ne_zero (Or.inl hw))
  have h0 : (0 : ℂ) ∈ closedRHP := by simp [closedRHP]
  have hf0 : f 0 = 0 := by
    have h := airyQDLog_ofReal (ξ := 0) le_rfl
    push_cast at h
    simp only [hfdef, map_zero, h, map_mul, map_add, conj_ofReal, conj_I, map_ofNat, map_div₀]
    ring
  have := eq_of_exp_eq_one isPreconnected_closedRHP hfc hfe (closedRHP_conj hζ) h0
  rw [hf0] at this
  simp only [hfdef, Complex.conj_conj] at this
  rw [← sub_eq_zero, sub_neg_eq_add]; exact this

/-! ### The imaginary axis -/

theorem airyAiD_nemesR_neg {s : ℝ} (hs : 0 ≤ s) : Airy.AiD (nemesR s) < 0 := by
  have h0 := nemesR_nonneg hs
  have hne : ∀ r : ℝ, 0 ≤ r → Airy.AiD r ≠ 0 := fun r hr h => by
    have := airyAiD_ne_zero (z₀ := (r : ℂ)) (Or.inl (by simpa using hr))
    rw [airyAiD_ofReal, h, ofReal_zero] at this; exact this rfl
  by_contra hc
  push Not at hc
  have hA0 : Airy.AiD 0 < 0 := by rw [Airy.AiD_zero]; linarith [Airy.c₂_pos]
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc h0 continuous_airyAiD_real.continuousOn
    ⟨hA0.le, hc⟩
  exact hne c hc1.1 hc2

theorem airyBiD_nemesR_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Airy.BiD (nemesR s) :=
  lt_of_lt_of_le airyBiD_zero_pos (airyBiD_ge (nemesR_nonneg hs))

/-- **`Q̃` on the imaginary axis**: `Q̃(is) = 2e^{2s}(−Ai′(r))/(Bi′(r) + iAi′(r))`. -/
theorem airyQD_mul_I {s : ℝ} (hs : 0 ≤ s) :
    airyQD ((s : ℂ) * I) = 2 * Real.exp (2 * s) * (-Airy.AiD (nemesR s)) /
      (Airy.BiD (nemesR s) + I * Airy.AiD (nemesR s)) := by
  have hB := airyBiD_nemesR_pos hs
  have hden : (Airy.BiD (nemesR s) : ℂ) + I * Airy.AiD (nemesR s) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hp0 := airyAiD_airyZp_ne (ζ := (s : ℂ) * I) (Or.inl (by simp [closedRHP]))
  have h1 := dlmf_9_2_11_lower_deriv (nemesR s : ℂ)
  rw [airyAiD_ofReal, airyBiD_ofReal] at h1
  rw [airyZp_mul_I hs] at hp0
  rw [airyQD, airyZm_mul_I hs, airyZp_mul_I hs, airyAiD_ofReal, div_eq_div_iff hp0 hden]
  have hk : cexp (π * I / 6) * cexp (2 * π * I / 3) = I * cexp (π * I / 3) := by
    rw [show I * cexp (π * I / 3) = cexp (((π / 2 : ℝ) : ℂ) * I) * cexp (π * I / 3) by
      rw [cexp_pi_div_two_I]]
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have hcc : cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hE : cexp (-(2 * ((s : ℂ) * I) * I)) = (Real.exp (2 * s) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  rw [hE]
  clear hE
  generalize (Real.exp (2 * s) : ℂ) = E at *
  generalize airyAiD ((nemesR s : ℂ) * cexp (2 * π * I / 3)) = Ap at *
  generalize cexp (π * I / 3) = P at *
  generalize cexp (π * I / 6) = P6 at *
  generalize cexp (2 * π * I / 3) = C at *
  generalize cexp (-(2 * π * I / 3)) = C' at *
  generalize (Airy.AiD (nemesR s) : ℂ) = A at *
  generalize (Airy.BiD (nemesR s) : ℂ) = B at *
  linear_combination (norm := ring_nf) (C' * E * A) * h1 + (C' * E * A * (B + I * A)) * hk -
    (P6 * E * A * (B + I * A) - 2 * E * -A * Ap) * hcc
  simp only [I_sq]
  ring_nf

/-- `β(s) = arctan(−Ai′(r)/Bi′(r))`, `r = (3s/2)^{2/3}`: Nemes's weight for `ϕ`. -/
noncomputable def nemesBeta (s : ℝ) : ℝ :=
  Real.arctan (-Airy.AiD (nemesR s) / Airy.BiD (nemesR s))

/-- `ρ̃(s) = 2e^{2s}|Ai′(r)|/√(Ai′(r)² + Bi′(r)²) = |Q̃(is)|`. -/
noncomputable def nemesRhoD (s : ℝ) : ℝ :=
  2 * Real.exp (2 * s) * (-Airy.AiD (nemesR s)) /
    Real.sqrt (Airy.AiD (nemesR s) ^ 2 + Airy.BiD (nemesR s) ^ 2)

theorem nemesRhoD_pos {s : ℝ} (hs : 0 ≤ s) : 0 < nemesRhoD s := by
  have := airyAiD_nemesR_neg hs
  have := airy_sum_sqD_pos (nemesR s)
  have : 0 < -Airy.AiD (nemesR s) := by linarith
  unfold nemesRhoD; positivity

theorem continuous_nemesRhoD : Continuous nemesRhoD := by
  have hA := continuous_airyAiD_real.comp continuous_nemesR
  have hB := continuous_airyBiD_real.comp continuous_nemesR
  unfold nemesRhoD
  refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
  exact (Real.sqrt_pos.2 (airy_sum_sqD_pos _)).ne'

theorem continuousOn_nemesBeta : ContinuousOn nemesBeta (Ici 0) := by
  have hA := continuous_airyAiD_real.comp continuous_nemesR
  have hB := continuous_airyBiD_real.comp continuous_nemesR
  exact Real.continuous_arctan.comp_continuousOn
    (hA.neg.continuousOn.div hB.continuousOn fun s hs => (airyBiD_nemesR_pos hs).ne')

/-- `Q̃(is) = ρ̃(s) e^{iβ(s)}`. -/
theorem airyQD_mul_I_polar {s : ℝ} (hs : 0 ≤ s) :
    airyQD ((s : ℂ) * I) = (nemesRhoD s : ℂ) * cexp ((nemesBeta s : ℂ) * I) := by
  have hA := airyAiD_nemesR_neg hs
  have hB := airyBiD_nemesR_pos hs
  rw [airyQD_mul_I hs, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    nemesBeta, Real.cos_arctan, Real.sin_arctan, nemesRhoD]
  obtain ⟨P, hPdef⟩ : ∃ P, P = -Airy.AiD (nemesR s) := ⟨_, rfl⟩
  have hA' : Airy.AiD (nemesR s) = -P := by linarith
  have hP : 0 < P := by linarith
  rw [hA', neg_neg, neg_sq]
  have hM : Real.sqrt (P ^ 2 + Airy.BiD (nemesR s) ^ 2) =
      Airy.BiD (nemesR s) * Real.sqrt (1 + (P / Airy.BiD (nemesR s)) ^ 2) := by
    rw [show Airy.BiD (nemesR s) * Real.sqrt (1 + (P / Airy.BiD (nemesR s)) ^ 2) =
        Real.sqrt (Airy.BiD (nemesR s) ^ 2 * (1 + (P / Airy.BiD (nemesR s)) ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB.le]]
    congr 1; field_simp; ring
  rw [hM]
  have hN : 0 < Real.sqrt (1 + (P / Airy.BiD (nemesR s)) ^ 2) := by positivity
  have hden : (Airy.BiD (nemesR s) : ℂ) + I * ((-P : ℝ) : ℂ) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hNsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (P / Airy.BiD (nemesR s)) ^ 2)
  generalize Real.sqrt (1 + (P / Airy.BiD (nemesR s)) ^ 2) = N at *
  generalize Airy.BiD (nemesR s) = B at *
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.2 hB.ne'
  have hN' : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hNsq' : (B : ℂ) ^ 2 * (N : ℂ) ^ 2 = (P : ℂ) ^ 2 + (B : ℂ) ^ 2 := by
    have : B ^ 2 * N ^ 2 = P ^ 2 + B ^ 2 := by rw [hNsq]; field_simp; ring
    exact_mod_cast this
  rw [div_eq_iff hden]
  push_cast
  field_simp
  linear_combination (P : ℂ) ^ 3 * I_sq + (P : ℂ) * hNsq'

theorem im_airyQDLog_zero : (airyQDLog 0).im = π / 6 := by
  have h := airyQDLog_ofReal (ξ := 0) le_rfl
  simp only [nemesX, mul_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), neg_zero,
    airyPhiD_zero, ofReal_zero] at h
  rw [h]; simp; ring

theorem nemesBeta_zero : nemesBeta 0 = π / 6 := by
  simp only [nemesBeta, nemesR, mul_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
    Airy.AiD_zero, Airy.BiD_zero, neg_neg]
  rw [div_mul_cancel_right₀ Airy.c₂_pos.ne', ← one_div, one_div, Real.arctan_inv_sqrt_three]

/-- **`L̃` on the imaginary axis**: `L̃(is) = log ρ̃(s) + iβ(s)`. -/
theorem airyQDLog_mul_I {s : ℝ} (hs : 0 ≤ s) :
    airyQDLog ((s : ℂ) * I) = (Real.log (nemesRhoD s) : ℂ) + (nemesBeta s : ℂ) * I := by
  set S : Set ℂ := (fun t : ℝ => (t : ℂ) * I) '' Ici 0 with hSdef
  set g : ℂ → ℂ := fun ζ => airyQDLog ζ -
    ((Real.log (nemesRhoD ζ.im) : ℂ) + (nemesBeta ζ.im : ℂ) * I) with hgdef
  have hS : IsPreconnected S := isPreconnected_Ici.image _ (by fun_prop : Continuous
    fun t : ℝ => (t : ℂ) * I).continuousOn
  have hSsub : S ⊆ closedRHP := by rintro _ ⟨t, -, rfl⟩; simp [closedRHP]
  have him : MapsTo (fun ζ : ℂ => ζ.im) S (Ici 0) := by rintro _ ⟨t, ht, rfl⟩; simpa using ht
  have hgc : ContinuousOn g S := by
    refine (continuousOn_airyQDLog.mono hSsub).sub (ContinuousOn.add ?_ ?_)
    · refine continuous_ofReal.comp_continuousOn ?_
      refine (continuous_nemesRhoD.comp continuous_im).continuousOn.log fun ζ hζ => ?_
      exact (nemesRhoD_pos (him hζ)).ne'
    · refine ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) continuousOn_const
      exact continuousOn_nemesBeta.comp continuous_im.continuousOn him
  have hge : ∀ ζ ∈ S, cexp (g ζ) = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (0 : ℝ) ≤ t := ht
    simp only [hgdef, Complex.exp_sub, Complex.exp_add, exp_airyQDLog (hSsub ⟨t, ht, rfl⟩),
      mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
      airyQD_mul_I_polar ht', ← ofReal_exp, Real.exp_log (nemesRhoD_pos ht')]
    exact div_self (mul_ne_zero (ofReal_ne_zero.2 (nemesRhoD_pos ht').ne') (Complex.exp_ne_zero _))
  have h0S : (0 : ℂ) ∈ S := ⟨0, le_rfl, by simp⟩
  have hg0 : g 0 = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hge 0 h0S)
    have hi := congrArg im hn
    have hr : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
    rw [hr] at hi
    simp only [hgdef, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
      mul_one, add_zero, im_airyQDLog_zero, zero_im, nemesBeta_zero] at hi
    have hn0 : (n : ℝ) = 0 := by
      have := Real.pi_pos
      have h2 : (n : ℝ) * (2 * π) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · linarith
    have hn0' : n = 0 := by exact_mod_cast hn0
    rw [hn, hn0']; simp
  have := eq_of_exp_eq_one hS hgc hge ⟨s, hs, rfl⟩ h0S
  rw [hg0] at this
  simp only [hgdef, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] at this
  exact sub_eq_zero.1 this

/-! ### The representation -/

/-- `Φ̃ = L̃/(2i)`, so that `Φ̃(ξ) = ϕ(x) − ⅔(−x)^{3/2} + π/4` on the positive axis. -/
noncomputable def nemesPhiD (ζ : ℂ) : ℂ := airyQDLog ζ / (2 * I)

theorem nemesPhiD_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) :
    nemesPhiD ξ = ((airyPhiD (nemesX ξ) + π / 4 : ℝ) : ℂ) := by
  rw [nemesPhiD, airyQDLog_ofReal hξ, mul_div_cancel_left₀ _ two_I_ne_zero]; push_cast; ring

theorem re_nemesPhiD_mul_I {s : ℝ} (hs : 0 ≤ s) :
    (nemesPhiD ((s : ℂ) * I)).re = nemesBeta s / 2 := by
  rw [nemesPhiD, airyQDLog_mul_I hs]
  have : ((Real.log (nemesRhoD s) : ℝ) : ℂ) + ((nemesBeta s : ℝ) : ℂ) * I =
      (2 * I) * (((nemesBeta s / 2 : ℝ) : ℂ) + ((-(Real.log (nemesRhoD s)) / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, mul_div_cancel_left₀ _ two_I_ne_zero]
  simp

theorem nemesPhiD_conj {z : ℂ} (hz : 0 ≤ z.re) : nemesPhiD (conj z) = conj (nemesPhiD z) := by
  rw [nemesPhiD, nemesPhiD, airyQDLog_conj hz, map_div₀, map_mul, conj_I, nemes_conj_two, mul_neg,
    div_neg, neg_div]

theorem continuousOn_nemesPhiD : ContinuousOn nemesPhiD closedRHP :=
  continuousOn_airyQDLog.div_const _

theorem differentiableOn_nemesPhiD : DifferentiableOn ℂ nemesPhiD openRHP :=
  differentiableOn_airyQDLog.div_const _

theorem nemesPhiD_bound : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖nemesPhiD z‖ ≤ C / ‖z‖ := by
  refine rhp_bound_of_far continuousOn_nemesPhiD (C := 3 * airyK0D) (R := 8 * airyK0D + 1)
    fun z hz hR => ?_
  rw [nemesPhiD, norm_div, norm_mul, Complex.norm_two, norm_I, mul_one]
  have := norm_airyQDLog_le hz hR
  rw [div_le_iff₀ two_pos]
  calc ‖airyQDLog z‖ ≤ 3 / 2 * (4 * airyK0D / ‖z‖) := this
    _ = 3 * airyK0D / ‖z‖ * 2 := by ring

/-- **Nemes's representation of the phase `ϕ`**: for `ξ > 0`,
`ϕ(x) − ⅔(−x)^{3/2} + π/4 = (ξ/π) ∫₀^∞ β(s)/(ξ² + s²) ds`, `x = −(3ξ/2)^{2/3}`,
`β(s) = arctan(−Ai′(r)/Bi′(r))`, `r = (3s/2)^{2/3}`. -/
theorem nemes_phi_repr {ξ : ℝ} (hξ : 0 < ξ) :
    airyPhiD (nemesX ξ) + π / 4 = ξ / π * ∫ s in Ioi (0 : ℝ), nemesBeta s / (ξ ^ 2 + s ^ 2) := by
  obtain ⟨C, hC⟩ := nemesPhiD_bound
  have h := halfPlane_repr_re continuousOn_nemesPhiD differentiableOn_nemesPhiD hC
    (fun z hz => nemesPhiD_conj hz) (u := (ξ : ℂ)) (by simpa using hξ)
  have hint : ∫ y in Ioi (0 : ℝ), ((nemesPhiD (y * I)).re : ℂ) / ((ξ : ℂ) ^ 2 + (y : ℂ) ^ 2) =
      (((1 / 2) * ∫ y in Ioi (0 : ℝ), nemesBeta y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul, ← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [re_nemesPhiD_mul_I (le_of_lt hy)]; push_cast; ring
  rw [nemesPhiD_ofReal hξ.le, hint] at h
  have h' : airyPhiD (nemesX ξ) + π / 4 =
      2 * ξ / π * ((1 / 2) * ∫ y in Ioi (0 : ℝ), nemesBeta y / (ξ ^ 2 + y ^ 2)) := by
    exact_mod_cast h
  rw [h']; ring

end Azurite.DLMF
