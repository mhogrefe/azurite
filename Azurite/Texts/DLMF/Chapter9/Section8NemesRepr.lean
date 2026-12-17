/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8NemesQ
public import Azurite.Texts.DLMF.Chapter9.Section8Phase

@[expose] public section

/-!
# Nemes's integral representation of the phase `θ`

`L = log Q` (`airyQLog`, continuous on `ℜζ ≥ 0`, `O(1/ζ)`). On the positive axis
`L(ξ) = 2i(θ(x) − π/4 − ξ)` with `x = −(3ξ/2)^{2/3}` (`nemesX`).
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### The logarithm of `Q` -/

theorem exists_airyQ_log : ∃ L : ℂ → ℂ, ContinuousOn L closedRHP ∧
    DifferentiableOn ℂ L openRHP ∧ (∀ ζ ∈ closedRHP, cexp (L ζ) = airyQ ζ) ∧
    ∀ ζ : ℂ, 0 ≤ ζ.re → 8 * airyK0 + 1 ≤ ‖ζ‖ → ‖L ζ‖ ≤ 3 / 2 * (4 * airyK0 / ‖ζ‖) :=
  exists_log_closedRHP continuousOn_airyQ differentiableOn_airyQ
    (fun _ h => airyQ_ne_zero (Or.inl h)) (fun _ h => airyQ_ne_zero (Or.inr h))
    (by linarith [airyK0_pos]) (by linarith [airyK0_pos]) fun _ h1 h2 => norm_airyQ_sub_one_le h1 h2

/-- A continuous logarithm of `Q` on `ℜζ ≥ 0`. -/
noncomputable def airyQLog : ℂ → ℂ := exists_airyQ_log.choose

theorem continuousOn_airyQLog : ContinuousOn airyQLog closedRHP :=
  exists_airyQ_log.choose_spec.1
theorem differentiableOn_airyQLog : DifferentiableOn ℂ airyQLog openRHP :=
  exists_airyQ_log.choose_spec.2.1
theorem exp_airyQLog {ζ : ℂ} (hζ : ζ ∈ closedRHP) : cexp (airyQLog ζ) = airyQ ζ :=
  exists_airyQ_log.choose_spec.2.2.1 ζ hζ
theorem norm_airyQLog_le {ζ : ℂ} (hre : 0 ≤ ζ.re) (hR : 8 * airyK0 + 1 ≤ ‖ζ‖) :
    ‖airyQLog ζ‖ ≤ 3 / 2 * (4 * airyK0 / ‖ζ‖) :=
  exists_airyQ_log.choose_spec.2.2.2 ζ hre hR

/-! ### The positive axis -/

/-- `x = −(3ξ/2)^{2/3}`, so that `ξ = ⅔(−x)^{3/2}`. -/
noncomputable def nemesX (ξ : ℝ) : ℝ := -((3 / 2 * ξ) ^ (2 / 3 : ℝ))

theorem continuous_nemesX : Continuous nemesX := by
  unfold nemesX
  exact (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop) |>.neg

theorem nemesX_rpow {ξ : ℝ} (hξ : 0 ≤ ξ) : 2 / 3 * (-nemesX ξ) ^ (3 / 2 : ℝ) = ξ := by
  rw [nemesX, neg_neg, ← Real.rpow_mul (by positivity)]; norm_num; ring

theorem airyThetaD_nemesX {ξ : ℝ} (hξ : 0 ≤ ξ) :
    airyThetaD (nemesX ξ) = airyTheta (nemesX ξ) - ξ := by
  rw [airyThetaD, nemesX_rpow hξ]

theorem tendsto_nemesX : Tendsto nemesX atTop atBot := by
  unfold nemesX
  refine tendsto_neg_atTop_atBot.comp ?_
  exact (tendsto_rpow_atTop (by norm_num)).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2))

theorem airyY_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) : airyY ξ = ((-nemesX ξ : ℝ) : ℂ) := by
  rw [nemesX, neg_neg, ofReal_cpow (by positivity), airyY]; push_cast; ring_nf

theorem cexp_neg_pi_third : cexp (((-(π / 3) : ℝ) : ℂ) * I) = -cexp (2 * π * I / 3) := by
  rw [show ((-(π / 3) : ℝ) : ℂ) * I = 2 * π * I / 3 + -(π * I) by push_cast; ring,
    Complex.exp_add, exp_neg_pi_mul_I]; ring

theorem cexp_pi_third : cexp (((π / 3 : ℝ) : ℂ) * I) = -cexp (-(2 * π * I / 3)) := by
  rw [show ((π / 3 : ℝ) : ℂ) * I = -(2 * π * I / 3) + π * I by push_cast; ring,
    Complex.exp_add, exp_pi_mul_I]; ring

/-- **`Q` on the positive axis**: `Q(ξ) = e^{2i(θ(x) − π/4 − ξ)}`. -/
theorem airyQ_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) :
    airyQ ξ = cexp (2 * I * ((airyTheta (nemesX ξ) : ℂ) - π / 4 - ξ)) := by
  set x := nemesX ξ
  have hzm : airyZm ξ = (x : ℂ) * cexp (2 * π * I / 3) := by
    rw [airyZm, airyY_ofReal hξ, cexp_neg_pi_third]; push_cast; ring
  have hzp : airyZp ξ = (x : ℂ) * cexp (-(2 * π * I / 3)) := by
    rw [airyZp, airyY_ofReal hξ, cexp_pi_third]; push_cast; ring
  have hp0 := airyAi_airyZp_ne (ζ := ξ) (Or.inl (by simp [closedRHP, hξ]))
  have h1 := dlmf_9_2_11_lower (x : ℂ)
  have h2 := dlmf_9_2_11_upper (x : ℂ)
  rw [hzp] at hp0
  rw [airyQ, hzm, hzp, div_eq_iff hp0]
  rw [airyAi_ofReal, airyBi_ofReal, dlmf_9_8_1, dlmf_9_8_2] at h1 h2
  have hk : cexp (-(π * I / 6)) * cexp (π * I / 3) = I * cexp (-(π * I / 3)) := by
    rw [show I * cexp (-(π * I / 3)) = cexp (((π / 2 : ℝ) : ℂ) * I) * cexp (-(π * I / 3)) by
      rw [cexp_pi_div_two_I]]
    simp only [← Complex.exp_add]; congr 1; push_cast; ring
  have hθ : cexp (2 * I * ((airyTheta x : ℂ) - π / 4 - ξ)) =
      cexp ((airyTheta x : ℂ) * I) ^ 2 * cexp (-(2 * ξ * I)) * (-I) := by
    rw [← cexp_neg_pi_div_two_I, ← Complex.exp_nat_mul]; simp only [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hθ, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hcs := Real.cos_sq_add_sin_sq (airyTheta x)
  generalize airyAi ((x : ℂ) * cexp (2 * π * I / 3)) = Am at *
  generalize airyAi ((x : ℂ) * cexp (-(2 * π * I / 3))) = Ap at *
  generalize airyM x = M at *
  generalize Real.cos (airyTheta x) = c at *
  generalize Real.sin (airyTheta x) = s at *
  generalize cexp (-(2 * ξ * I)) = E at *
  generalize cexp (π * I / 3) = P at *
  generalize cexp (-(π * I / 3)) = P' at *
  generalize cexp (-(π * I / 6)) = P6 at *
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  push_cast at h1 h2
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  linear_combination (norm := ring_nf) (P6 * E / 2) * h1 - ((c + s * I) ^ 2 * E * (-I) / 2) * h2 +
    (E * M * (s - I * c) / 2) * hk - (E * M * P' * (c + s * I) / 2) * hcs'
  simp only [I_sq, I_pow_four, hI3]
  ring

theorem tendsto_airyQLog_ofReal : Tendsto (fun t : ℝ => airyQLog t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto (fun t : ℝ => 3 / 2 * (4 * airyK0 / t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (3 / 2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [eventually_ge_atTop (8 * airyK0 + 1)] with t ht
  have hK := airyK0_pos
  have h0 : 0 ≤ t := by linarith
  have hn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg h0]
  have := norm_airyQLog_le (ζ := t) (by simpa using h0) (by rw [hn]; exact ht)
  rwa [hn] at this

/-- **`L` on the positive axis**: `L(ξ) = 2i(θ(x) − ⅔(−x)^{3/2} − π/4)`, `x = −(3ξ/2)^{2/3}`. -/
theorem airyQLog_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) :
    airyQLog ξ = 2 * I * ((airyThetaD (nemesX ξ) : ℂ) - π / 4) := by
  set S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ici 0 with hSdef
  set f : ℂ → ℂ := fun ζ => airyQLog ζ - 2 * I * ((airyTheta (nemesX ζ.re) : ℂ) - π / 4 - ζ.re)
    with hfdef
  have hS : IsPreconnected S := isPreconnected_Ici.image _ continuous_ofReal.continuousOn
  have hSsub : S ⊆ closedRHP := by
    rintro _ ⟨t, ht, rfl⟩; simpa [closedRHP] using ht
  have hfc : ContinuousOn f S := by
    have h1 : Continuous fun ζ : ℂ => (airyTheta (nemesX ζ.re) : ℂ) :=
      continuous_ofReal.comp (continuous_airyTheta.comp (continuous_nemesX.comp continuous_re))
    exact (continuousOn_airyQLog.mono hSsub).sub (Continuous.continuousOn (by fun_prop))
  have hfe : ∀ ζ ∈ S, cexp (f ζ) = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [hfdef, Complex.exp_sub, exp_airyQLog (hSsub ⟨t, ht, rfl⟩), ofReal_re,
      airyQ_ofReal (show (0 : ℝ) ≤ t from ht)]
    exact div_self (Complex.exp_ne_zero _)
  have hconst : ∀ t : ℝ, 0 ≤ t → f t = f 0 := fun t ht =>
    eq_of_exp_eq_one hS hfc hfe ⟨t, ht, rfl⟩ ⟨0, le_rfl, by simp⟩
  have h2 : Tendsto (fun t : ℝ => airyTheta (nemesX t) - t) atTop (𝓝 (π / 4)) := by
    refine (tendsto_airyThetaD.comp tendsto_nemesX).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact airyThetaD_nemesX ht
  have h3 : Tendsto (fun t : ℝ => ((airyTheta (nemesX t) - t : ℝ) : ℂ)) atTop
      (𝓝 ((π / 4 : ℝ) : ℂ)) := (continuous_ofReal.tendsto _).comp h2
  have hlim : Tendsto (fun t : ℝ => f t) atTop (𝓝 0) := by
    have := tendsto_airyQLog_ofReal.sub ((h3.sub_const ((π / 4 : ℝ) : ℂ)).const_mul (2 * I))
    simp only [sub_self, mul_zero] at this
    refine this.congr fun t => ?_
    simp only [hfdef, ofReal_re]; push_cast; ring
  have h0 : f 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hconst t ht).symm
  have := hconst ξ hξ
  rw [h0] at this
  simp only [hfdef, ofReal_re] at this
  rw [airyThetaD_nemesX hξ]; push_cast
  linear_combination this

/-! ### Reflection symmetry -/

theorem nemes_conj_two : conj (2 : ℂ) = 2 := map_ofNat _ 2
theorem nemes_conj_three : conj (3 : ℂ) = 3 := map_ofNat _ 3

theorem airyY_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) : airyY (conj ζ) = conj (airyY ζ) := by
  have harg : arg (3 / 2 * ζ) ≠ π := by
    rw [arg_three_halves_mul]
    have := abs_arg_le_pi_div_two_iff.2 hζ
    intro h; rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  rw [airyY, airyY, show 3 / 2 * conj ζ = conj (3 / 2 * ζ) by simp [nemes_conj_two, nemes_conj_three],
    conj_cpow _ _ harg]
  congr 2; simp [map_div₀, nemes_conj_two, nemes_conj_three]

theorem airyZm_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) : airyZm (conj ζ) = conj (airyZp ζ) := by
  rw [airyZm, airyZp, airyY_conj hζ, map_mul, ← Complex.exp_conj]
  congr 2; simp [conj_ofReal, nemes_conj_three]

theorem airyZp_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) : airyZp (conj ζ) = conj (airyZm ζ) := by
  rw [airyZm, airyZp, airyY_conj hζ, map_mul, ← Complex.exp_conj]
  congr 2; simp [conj_ofReal, nemes_conj_three]

theorem airyQ_conj {ζ : ℂ} (hζ : 0 ≤ ζ.re) : airyQ (conj ζ) = (conj (airyQ ζ))⁻¹ := by
  have hp := airyAi_airyZp_ne (ζ := ζ) (Or.inl hζ)
  have hm := airyAi_airyZm_ne (ζ := ζ) (Or.inl hζ)
  rw [airyQ, airyQ, airyZm_conj hζ, airyZp_conj hζ, airyAi_conj, airyAi_conj]
  simp only [map_div₀, map_mul, ← Complex.exp_conj, map_neg, conj_I, conj_ofReal, map_ofNat]
  rw [inv_div]
  have hp' : conj (airyAi (airyZp ζ)) ≠ 0 := (map_ne_zero _).2 hp
  have hm' : conj (airyAi (airyZm ζ)) ≠ 0 := (map_ne_zero _).2 hm
  field_simp
  simp only [← Complex.exp_add]
  convert Complex.exp_zero using 2; ring

theorem closedRHP_conj {ζ : ℂ} (hζ : ζ ∈ closedRHP) : conj ζ ∈ closedRHP := by
  simpa [closedRHP] using hζ

theorem isPreconnected_closedRHP : IsPreconnected closedRHP :=
  (convex_halfSpace_re_ge 0).isPreconnected

/-- `L(ζ̄) = −conj L(ζ)`. -/
theorem airyQLog_conj {ζ : ℂ} (hζ : ζ ∈ closedRHP) : airyQLog (conj ζ) = -conj (airyQLog ζ) := by
  set f : ℂ → ℂ := fun w => airyQLog w + conj (airyQLog (conj w)) with hfdef
  have hfc : ContinuousOn f closedRHP := by
    refine continuousOn_airyQLog.add (continuous_conj.comp_continuousOn ?_)
    exact continuousOn_airyQLog.comp continuous_conj.continuousOn fun w hw => closedRHP_conj hw
  have hfe : ∀ w ∈ closedRHP, cexp (f w) = 1 := fun w hw => by
    simp only [hfdef, Complex.exp_add, Complex.exp_conj, exp_airyQLog hw,
      exp_airyQLog (closedRHP_conj hw)]
    have hw' : 0 ≤ w.re := hw
    rw [airyQ_conj hw', map_inv₀, Complex.conj_conj]
    exact mul_inv_cancel₀ (airyQ_ne_zero (Or.inl hw))
  have h0 : (0 : ℂ) ∈ closedRHP := by simp [closedRHP]
  have hf0 : f 0 = 0 := by
    have h := airyQLog_ofReal (ξ := 0) le_rfl
    push_cast at h
    simp only [hfdef, map_zero, h, map_mul, map_sub, conj_ofReal, conj_I, map_ofNat, map_div₀]
    ring
  have := eq_of_exp_eq_one isPreconnected_closedRHP hfc hfe (closedRHP_conj hζ) h0
  rw [hf0] at this
  simp only [hfdef, Complex.conj_conj] at this
  rw [← sub_eq_zero, sub_neg_eq_add]; exact this

/-! ### The imaginary axis -/

/-- `r = (3s/2)^{2/3}`. -/
noncomputable def nemesR (s : ℝ) : ℝ := (3 / 2 * s) ^ (2 / 3 : ℝ)

theorem nemesR_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ nemesR s := by unfold nemesR; positivity

theorem continuous_nemesR : Continuous nemesR :=
  (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)

theorem airyY_mul_I {s : ℝ} (hs : 0 ≤ s) :
    airyY ((s : ℂ) * I) = (nemesR s : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I) := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp [airyY_zero, nemesR, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have ha : (0 : ℝ) < 3 / 2 * s := by positivity
  rw [airyY, show 3 / 2 * ((s : ℂ) * I) = ((3 / 2 * s : ℝ) : ℂ) * I by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ha.ne') I_ne_zero),
    log_ofReal_mul ha I_ne_zero, log_I, nemesR, ofReal_cpow ha.le,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 ha.ne'), ← Complex.exp_add, ofReal_log ha.le]
  congr 1; push_cast; ring

theorem airyZm_mul_I {s : ℝ} (hs : 0 ≤ s) : airyZm ((s : ℂ) * I) = (nemesR s : ℂ) := by
  rw [airyZm, airyY_mul_I hs, mul_assoc, ← Complex.exp_add]
  rw [show ((π / 3 : ℝ) : ℂ) * I + ((-(π / 3) : ℝ) : ℂ) * I = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

theorem airyZp_mul_I {s : ℝ} (hs : 0 ≤ s) :
    airyZp ((s : ℂ) * I) = (nemesR s : ℂ) * cexp (2 * π * I / 3) := by
  rw [airyZp, airyY_mul_I hs, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem airyAi_nemesR_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Airy.Ai (nemesR s) := by
  have h0 := nemesR_nonneg hs
  have hne : Airy.Ai (nemesR s) ≠ 0 := fun h => by
    have := airyAi_ne_zero (z₀ := (nemesR s : ℂ)) (Or.inl (by simpa using h0))
    rw [airyAi_ofReal, h, ofReal_zero] at this; exact this rfl
  rcases h0.eq_or_lt with h | h
  · rw [← h, Airy.Ai_zero]; exact Airy.c₁_pos
  · exact lt_of_le_of_ne (airyAi_nonneg h) hne.symm

theorem airyBi_nemesR_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Airy.Bi (nemesR s) := by
  have h0 := nemesR_nonneg hs
  have := airyBi_ge h0
  have := airyBi_zero_pos
  have := Airy.c₂_pos
  have : 0 ≤ Real.sqrt 3 * Airy.c₂ * nemesR s := by positivity
  linarith

/-- **`Q` on the imaginary axis**: `Q(is) = 2e^{2s}Ai(r)/(Bi(r) + iAi(r))`. -/
theorem airyQ_mul_I {s : ℝ} (hs : 0 ≤ s) :
    airyQ ((s : ℂ) * I) = 2 * Real.exp (2 * s) * Airy.Ai (nemesR s) /
      (Airy.Bi (nemesR s) + I * Airy.Ai (nemesR s)) := by
  have hB := airyBi_nemesR_pos hs
  have hden : (Airy.Bi (nemesR s) : ℂ) + I * Airy.Ai (nemesR s) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hp0 := airyAi_airyZp_ne (ζ := (s : ℂ) * I) (Or.inl (by simp [closedRHP]))
  have h1 := dlmf_9_2_11_lower (nemesR s : ℂ)
  rw [airyAi_ofReal, airyBi_ofReal] at h1
  rw [airyZp_mul_I hs] at hp0
  rw [airyQ, airyZm_mul_I hs, airyZp_mul_I hs, airyAi_ofReal, div_eq_div_iff hp0 hden]
  have hk : cexp (-(π * I / 6)) = -I * cexp (π * I / 3) := by
    rw [show -I * cexp (π * I / 3) = cexp (((-(π / 2) : ℝ) : ℂ) * I) * cexp (π * I / 3) by
      rw [cexp_neg_pi_div_two_I]]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE : cexp (-(2 * ((s : ℂ) * I) * I)) = (Real.exp (2 * s) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  rw [hk, hE]
  generalize airyAi ((nemesR s : ℂ) * cexp (2 * π * I / 3)) = Ap at *
  generalize cexp (π * I / 3) = P at *
  linear_combination (-(Real.exp (2 * s) : ℂ) * Airy.Ai (nemesR s)) * h1 +
    (-(P * Real.exp (2 * s) * Airy.Ai (nemesR s) * Airy.Ai (nemesR s))) * I_sq

/-- `α(s) = arctan(Ai(r)/Bi(r))`, `r = (3s/2)^{2/3}`: Nemes's weight (`−2ℜ` of the phase on
the imaginary axis). -/
noncomputable def nemesAlpha (s : ℝ) : ℝ := Real.arctan (Airy.Ai (nemesR s) / Airy.Bi (nemesR s))

/-- `ρ(s) = 2e^{2s}Ai(r)/√(Ai(r)² + Bi(r)²) = |Q(is)|`. -/
noncomputable def nemesRho (s : ℝ) : ℝ :=
  2 * Real.exp (2 * s) * Airy.Ai (nemesR s) /
    Real.sqrt (Airy.Ai (nemesR s) ^ 2 + Airy.Bi (nemesR s) ^ 2)

theorem nemesRho_pos {s : ℝ} (hs : 0 ≤ s) : 0 < nemesRho s := by
  have := airyAi_nemesR_pos hs
  have := airy_sum_sq_pos (nemesR s)
  unfold nemesRho; positivity

theorem continuous_nemesRho : Continuous nemesRho := by
  have hA := continuous_airyAi_real.comp continuous_nemesR
  have hB := continuous_airyBi_real.comp continuous_nemesR
  unfold nemesRho
  refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
  exact (Real.sqrt_pos.2 (airy_sum_sq_pos _)).ne'

theorem continuousOn_nemesAlpha : ContinuousOn nemesAlpha (Ici 0) := by
  have hA := continuous_airyAi_real.comp continuous_nemesR
  have hB := continuous_airyBi_real.comp continuous_nemesR
  exact Real.continuous_arctan.comp_continuousOn
    (hA.continuousOn.div hB.continuousOn fun s hs => (airyBi_nemesR_pos hs).ne')

/-- `Q(is) = ρ(s) e^{−iα(s)}`. -/
theorem airyQ_mul_I_polar {s : ℝ} (hs : 0 ≤ s) :
    airyQ ((s : ℂ) * I) = (nemesRho s : ℂ) * cexp (((-nemesAlpha s : ℝ) : ℂ) * I) := by
  have hA := airyAi_nemesR_pos hs
  have hB := airyBi_nemesR_pos hs
  rw [airyQ_mul_I hs, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    nemesAlpha, Real.cos_arctan, Real.sin_arctan, nemesRho]
  have hM : Real.sqrt (Airy.Ai (nemesR s) ^ 2 + Airy.Bi (nemesR s) ^ 2) =
      Airy.Bi (nemesR s) * Real.sqrt (1 + (Airy.Ai (nemesR s) / Airy.Bi (nemesR s)) ^ 2) := by
    rw [show Airy.Bi (nemesR s) * Real.sqrt (1 + (Airy.Ai (nemesR s) / Airy.Bi (nemesR s)) ^ 2) =
        Real.sqrt (Airy.Bi (nemesR s) ^ 2 * (1 + (Airy.Ai (nemesR s) / Airy.Bi (nemesR s)) ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB.le]]
    congr 1; field_simp; ring
  rw [hM]
  have hN : 0 < Real.sqrt (1 + (Airy.Ai (nemesR s) / Airy.Bi (nemesR s)) ^ 2) := by positivity
  have hden : (Airy.Bi (nemesR s) : ℂ) + I * Airy.Ai (nemesR s) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hNsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (Airy.Ai (nemesR s) / Airy.Bi (nemesR s)) ^ 2)
  generalize Real.sqrt (1 + (Airy.Ai (nemesR s) / Airy.Bi (nemesR s)) ^ 2) = N at *
  generalize Airy.Ai (nemesR s) = A at *
  generalize Airy.Bi (nemesR s) = B at *
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.2 hB.ne'
  have hN' : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hNsq' : (B : ℂ) ^ 2 * (N : ℂ) ^ 2 = (A : ℂ) ^ 2 + (B : ℂ) ^ 2 := by
    have : B ^ 2 * N ^ 2 = A ^ 2 + B ^ 2 := by rw [hNsq]; field_simp; ring
    exact_mod_cast this
  rw [div_eq_iff hden]
  push_cast
  field_simp
  linear_combination (A : ℂ) ^ 3 * I_sq + (A : ℂ) * hNsq'

theorem im_airyQLog_zero : (airyQLog 0).im = -(π / 6) := by
  have h := airyQLog_ofReal (ξ := 0) le_rfl
  simp only [nemesX, mul_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), neg_zero,
    airyThetaD_zero, ofReal_zero] at h
  rw [h]; simp; ring

theorem nemesAlpha_zero : nemesAlpha 0 = π / 6 := by
  simp only [nemesAlpha, nemesR, mul_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0),
    Airy.Ai_zero, Airy.Bi_zero]
  rw [div_mul_cancel_right₀ Airy.c₁_pos.ne', ← one_div, one_div, Real.arctan_inv_sqrt_three]

/-- **`L` on the imaginary axis**: `L(is) = log ρ(s) − iα(s)`. -/
theorem airyQLog_mul_I {s : ℝ} (hs : 0 ≤ s) :
    airyQLog ((s : ℂ) * I) = (Real.log (nemesRho s) : ℂ) + ((-nemesAlpha s : ℝ) : ℂ) * I := by
  set S : Set ℂ := (fun t : ℝ => (t : ℂ) * I) '' Ici 0 with hSdef
  set g : ℂ → ℂ := fun ζ => airyQLog ζ -
    ((Real.log (nemesRho ζ.im) : ℂ) + ((-nemesAlpha ζ.im : ℝ) : ℂ) * I) with hgdef
  have hS : IsPreconnected S := isPreconnected_Ici.image _ (by fun_prop : Continuous
    fun t : ℝ => (t : ℂ) * I).continuousOn
  have hSsub : S ⊆ closedRHP := by rintro _ ⟨t, -, rfl⟩; simp [closedRHP]
  have him : MapsTo (fun ζ : ℂ => ζ.im) S (Ici 0) := by rintro _ ⟨t, ht, rfl⟩; simpa using ht
  have hgc : ContinuousOn g S := by
    refine (continuousOn_airyQLog.mono hSsub).sub (ContinuousOn.add ?_ ?_)
    · refine continuous_ofReal.comp_continuousOn ?_
      refine (continuous_nemesRho.comp continuous_im).continuousOn.log fun ζ hζ => ?_
      exact (nemesRho_pos (him hζ)).ne'
    · refine ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) continuousOn_const
      exact (continuousOn_nemesAlpha.comp continuous_im.continuousOn him).neg
  have hge : ∀ ζ ∈ S, cexp (g ζ) = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (0 : ℝ) ≤ t := ht
    simp only [hgdef, Complex.exp_sub, Complex.exp_add, exp_airyQLog (hSsub ⟨t, ht, rfl⟩),
      mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
      airyQ_mul_I_polar ht', ← ofReal_exp, Real.exp_log (nemesRho_pos ht')]
    exact div_self (mul_ne_zero (ofReal_ne_zero.2 (nemesRho_pos ht').ne') (Complex.exp_ne_zero _))
  have h0S : (0 : ℂ) ∈ S := ⟨0, le_rfl, by simp⟩
  have hg0 : g 0 = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hge 0 h0S)
    have hi := congrArg im hn
    have hr : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
    rw [hr] at hi
    simp only [hgdef, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
      mul_one, add_zero, im_airyQLog_zero, zero_im, nemesAlpha_zero] at hi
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

/-- `Φ = L/(2i)`, so that `Φ(ξ) = θ(x) − ⅔(−x)^{3/2} − π/4` on the positive axis. -/
noncomputable def nemesPhi (ζ : ℂ) : ℂ := airyQLog ζ / (2 * I)

theorem two_I_ne_zero : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero

theorem nemesPhi_ofReal {ξ : ℝ} (hξ : 0 ≤ ξ) :
    nemesPhi ξ = ((airyThetaD (nemesX ξ) - π / 4 : ℝ) : ℂ) := by
  rw [nemesPhi, airyQLog_ofReal hξ, mul_div_cancel_left₀ _ two_I_ne_zero]; push_cast; ring

theorem re_nemesPhi_mul_I {s : ℝ} (hs : 0 ≤ s) :
    (nemesPhi ((s : ℂ) * I)).re = -(nemesAlpha s / 2) := by
  rw [nemesPhi, airyQLog_mul_I hs]
  have : ((Real.log (nemesRho s) : ℝ) : ℂ) + ((-nemesAlpha s : ℝ) : ℂ) * I =
      (2 * I) * (((-nemesAlpha s / 2 : ℝ) : ℂ) + ((-(Real.log (nemesRho s)) / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, mul_div_cancel_left₀ _ two_I_ne_zero]
  simp; ring

theorem nemesPhi_conj {z : ℂ} (hz : 0 ≤ z.re) : nemesPhi (conj z) = conj (nemesPhi z) := by
  rw [nemesPhi, nemesPhi, airyQLog_conj hz, map_div₀, map_mul, conj_I, nemes_conj_two, mul_neg,
    div_neg, neg_div]

theorem continuousOn_nemesPhi : ContinuousOn nemesPhi closedRHP :=
  continuousOn_airyQLog.div_const _

theorem differentiableOn_nemesPhi : DifferentiableOn ℂ nemesPhi openRHP :=
  differentiableOn_airyQLog.div_const _

theorem nemesPhi_bound : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖nemesPhi z‖ ≤ C / ‖z‖ := by
  refine rhp_bound_of_far continuousOn_nemesPhi (C := 3 * airyK0) (R := 8 * airyK0 + 1)
    fun z hz hR => ?_
  rw [nemesPhi, norm_div, norm_mul, Complex.norm_two, norm_I, mul_one]
  have := norm_airyQLog_le hz hR
  have hn : 0 < ‖z‖ := by linarith [airyK0_pos]
  rw [div_le_iff₀ two_pos]
  calc ‖airyQLog z‖ ≤ 3 / 2 * (4 * airyK0 / ‖z‖) := this
    _ = 3 * airyK0 / ‖z‖ * 2 := by ring

/-- **Nemes's representation of the phase** (Nemes 2021, after (2.5)): for `ξ > 0`,
`θ(x) − ⅔(−x)^{3/2} − π/4 = −(ξ/π) ∫₀^∞ α(s)/(ξ² + s²) ds`, `x = −(3ξ/2)^{2/3}`,
`α(s) = arctan(Ai(r)/Bi(r))`, `r = (3s/2)^{2/3}`. -/
theorem nemes_theta_repr {ξ : ℝ} (hξ : 0 < ξ) :
    airyThetaD (nemesX ξ) - π / 4 = -(ξ / π) * ∫ s in Ioi (0 : ℝ), nemesAlpha s / (ξ ^ 2 + s ^ 2) := by
  obtain ⟨C, hC⟩ := nemesPhi_bound
  have h := halfPlane_repr_re continuousOn_nemesPhi differentiableOn_nemesPhi hC
    (fun z hz => nemesPhi_conj hz) (u := (ξ : ℂ)) (by simpa using hξ)
  have hint : ∫ y in Ioi (0 : ℝ), ((nemesPhi (y * I)).re : ℂ) / ((ξ : ℂ) ^ 2 + (y : ℂ) ^ 2) =
      ((-(1 / 2) * ∫ y in Ioi (0 : ℝ), nemesAlpha y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul, ← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [re_nemesPhi_mul_I (le_of_lt hy)]; push_cast; ring
  rw [nemesPhi_ofReal hξ.le, hint] at h
  have h' : airyThetaD (nemesX ξ) - π / 4 =
      2 * ξ / π * (-(1 / 2) * ∫ y in Ioi (0 : ℝ), nemesAlpha y / (ξ ^ 2 + y ^ 2)) := by
    exact_mod_cast h
  rw [h']; ring

end Azurite.DLMF
