/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19Liouville

@[expose] public section

/-!
# The two Liouville–Green setups for Debye's expansions

* `σ = 1` (`I_ν(νz)`): `I = ℝ`, `S = debyeSI`, `p = 1/q` decreasing from `1` (`ξ → −∞`) to `0`
  (`ξ → +∞`) (`debyeCaseIData_I`).
* `σ = −1` (`J_ν(νz)`, `z < 1`): `I = (−∞, ξ(s₂))`, `s₂ < 0`, `S` the inverse of the coordinate
  glued at `s₂/2`; `p` increasing from `1` to `1/q(s₂)` (`debyeCaseIData_J`).

In both cases `dp/dξ` is integrable since `p` is monotone with finite limits
(`integrableOn_Iic_of_hasDerivAt_nonneg`).
-/

open Real Filter Topology Set MeasureTheory

namespace Azurite.DLMF

/-- The derivative of a nondecreasing function with a finite limit at `−∞` is integrable on
`(−∞, b]`. -/
theorem integrableOn_Iic_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {b L : ℝ}
    (hd : ∀ x ∈ Iic b, HasDerivAt g (g' x) x) (hc : ContinuousOn g' (Iic b))
    (hpos : ∀ x ∈ Iic b, 0 ≤ g' x) (hlim : Tendsto g atBot (𝓝 L)) :
    IntegrableOn g' (Iic b) := by
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (g b - L) b (a := id) (fun a => ?_)
    tendsto_id ?_
  · rcases le_or_gt a b with hab | hab
    · exact ((hc.mono Icc_subset_Iic_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    · simp [Ioc_eq_empty_of_le hab.le]
  · refine ((tendsto_const_nhds (x := g b)).sub hlim).congr' ?_
    filter_upwards [eventually_le_atBot b] with a hab
    simp only [id]
    have hsub : uIcc a b ⊆ Iic b := by rw [uIcc_of_le hab]; exact Icc_subset_Iic_self
    rw [intervalIntegral.integral_congr (g := g') fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos x (hsub hx))]]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub hx))
      ((hc.mono hsub).intervalIntegrable)]

theorem integrableOn_Iic_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {b L : ℝ}
    (hd : ∀ x ∈ Iic b, HasDerivAt g (g' x) x) (hc : ContinuousOn g' (Iic b))
    (hneg : ∀ x ∈ Iic b, g' x ≤ 0) (hlim : Tendsto g atBot (𝓝 L)) :
    IntegrableOn g' (Iic b) := by
  have := integrableOn_Iic_of_hasDerivAt_nonneg (g := fun x => -g x) (g' := fun x => -g' x)
    (fun x hx => (hd x hx).neg) hc.neg (fun x hx => neg_nonneg.2 (hneg x hx)) hlim.neg
  simpa using this.neg

/-! ### Limits of `q` -/

theorem continuous_debyeQ (σ : ℝ) : Continuous (debyeQ σ) := by unfold debyeQ; fun_prop

theorem tendsto_debyeQ_atBot (σ : ℝ) : Tendsto (debyeQ σ) atBot (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => 1 + σ * exp (2 * s)) atBot (𝓝 (1 + σ * 0)) :=
    tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot two_pos)).const_mul σ)
  rw [mul_zero, add_zero] at h
  have := (continuous_sqrt.tendsto 1).comp h
  rw [sqrt_one] at this
  exact this

theorem tendsto_debyeQ_one_atTop : Tendsto (debyeQ 1) atTop atTop := by
  refine tendsto_atTop_mono (fun s => ?_) tendsto_exp_atTop
  rw [debyeQ, show exp s = √(exp (2 * s)) by
    rw [show 2 * s = s + s by ring, exp_add, sqrt_mul_self (exp_pos s).le]]
  exact sqrt_le_sqrt (by linarith)

theorem one_le_debyeQ_one (s : ℝ) : 1 ≤ debyeQ 1 s := by
  have := sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 1 * exp (2 * s) by linarith [exp_pos (2 * s)])
  rwa [sqrt_one] at this

/-! ### `σ = 1` -/

theorem hasDerivAt_debyeQ_one (ξ : ℝ) :
    HasDerivAt (debyeQ 1) ((debyeQ 1 (debyeSI ξ) ^ 2 - 1) / debyeQ 1 (debyeSI ξ)) (debyeSI ξ) :=
  hasDerivAt_debyeQ (debye_one_add_exp_pos _)

theorem debyeQ_one_pos (s : ℝ) : 0 < debyeQ 1 s := debyeQ_pos (debye_one_add_exp_pos s)

theorem integrable_debyeH_I :
    IntegrableOn (fun ξ => debyeH (debyeQ 1 (debyeSI ξ))⁻¹) univ := by
  have hd := fun ξ => hasDerivAt_debyeP (hasDerivAt_debyeSI ξ) (hasDerivAt_debyeQ_one ξ)
    (debyeQ_one_pos _)
  have hc : Continuous fun ξ => debyeH (debyeQ 1 (debyeSI ξ))⁻¹ :=
    continuous_iff_continuousAt.2 fun ξ =>
      (contDiff_debyeH.continuous.continuousAt).comp (hd ξ).continuousAt
  have hneg : ∀ ξ, debyeH (debyeQ 1 (debyeSI ξ))⁻¹ ≤ 0 := fun ξ => by
    have h1 := one_le_debyeQ_one (debyeSI ξ)
    have h0 : 0 < (debyeQ 1 (debyeSI ξ))⁻¹ := inv_pos.2 (debyeQ_one_pos _)
    have h2 : (debyeQ 1 (debyeSI ξ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    simp only [debyeH]
    have : 0 ≤ 1 - ((debyeQ 1 (debyeSI ξ))⁻¹) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (debyeQ 1 (debyeSI ξ))⁻¹]
  have hbot : Tendsto (fun ξ => (debyeQ 1 (debyeSI ξ))⁻¹) atBot (𝓝 1) := by
    have := ((tendsto_debyeQ_atBot 1).comp tendsto_debyeSI_atBot).inv₀ one_ne_zero
    simpa using this
  have htop : Tendsto (fun ξ => (debyeQ 1 (debyeSI ξ))⁻¹) atTop (𝓝 0) :=
    (tendsto_debyeQ_one_atTop.comp tendsto_debyeSI_atTop).inv_tendsto_atTop
  rw [← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_Iic_of_hasDerivAt_nonpos (fun ξ _ => hd ξ) hc.continuousOn
    (fun ξ _ => hneg ξ) hbot).union
    (integrableOn_Ioi_deriv_of_nonpos' (fun ξ _ => hd ξ) (fun ξ _ => hneg ξ) htop)

/-- **The Liouville–Green data for `I_ν(νz)`.** -/
theorem debyeCaseIData_I (n : ℕ) :
    CaseIData univ (fun ξ => debyePsi (debyeQ 1 (debyeSI ξ))) (debyeA (debyeQ 1) debyeSI)
      (debyeA' (debyeQ 1) debyeSI) (debyeA'' (debyeQ 1) debyeSI) n :=
  debye_caseIData n isOpen_univ ordConnected_univ univ_nonempty
    (fun ξ _ => hasDerivAt_debyeSI ξ) (fun ξ _ => hasDerivAt_debyeQ_one ξ)
    (fun _ξ _ => debyeQ_one_pos _) integrable_debyeH_I (M := 1)
    (fun _ξ _ => inv_le_one_of_one_le₀ (one_le_debyeQ_one _))

/-! ### `σ = −1` -/

/-- The inverse coordinate `s(ξ)` for `σ = −1`, valid for `ξ ≤ ξ(s₂)` (glued at `s₂/2`). -/
noncomputable def debyeSJ {s₂ : ℝ} (hs₂ : s₂ < 0) : ℝ → ℝ :=
  (debyeIsoJ (show s₂ / 2 < 0 by linarith)).symm

theorem debyeXiGlue_debyeSJ {s₂ : ℝ} (hs₂ : s₂ < 0) (ξ : ℝ) :
    debyeXiGlue (s₂ / 2) (debyeSJ hs₂ ξ) = ξ :=
  apply_orderIsoOfTendsto_symm _ _ _ _ ξ

theorem debyeSJ_le {s₂ : ℝ} (hs₂ : s₂ < 0) {ξ : ℝ} (hξ : ξ ≤ debyeXi (-1) s₂) :
    debyeSJ hs₂ ξ ≤ s₂ := by
  have hg := strictMono_debyeXiGlue (show s₂ / 2 < 0 by linarith)
  rw [← hg.le_iff_le, debyeXiGlue_debyeSJ, debyeXiGlue_of_le (by linarith)]
  exact hξ

theorem debyeXi_debyeSJ {s₂ : ℝ} (hs₂ : s₂ < 0) {ξ : ℝ} (hξ : ξ ≤ debyeXi (-1) s₂) :
    debyeXi (-1) (debyeSJ hs₂ ξ) = ξ := by
  have := debyeXiGlue_debyeSJ hs₂ ξ
  rwa [debyeXiGlue_of_le (by linarith [debyeSJ_le hs₂ hξ])] at this

theorem hasDerivAt_debyeSJ {s₂ : ℝ} (hs₂ : s₂ < 0) {ξ : ℝ} (hξ : ξ ≤ debyeXi (-1) s₂) :
    HasDerivAt (debyeSJ hs₂) (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ ξ := by
  have hle := debyeSJ_le hs₂ hξ
  have hlt : debyeSJ hs₂ ξ < s₂ / 2 := by linarith
  have hd : HasDerivAt (debyeXiGlue (s₂ / 2)) (debyeQ (-1) (debyeSJ hs₂ ξ)) (debyeSJ hs₂ ξ) := by
    refine (hasDerivAt_debyeXi (debye_one_sub_exp_pos (by linarith))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact debyeXiGlue_of_le hs.le
  exact hasDerivAt_orderIsoOfTendsto_symm _ _ _ _ hd
    (debyeQ_pos (debye_one_sub_exp_pos (by linarith))).ne'

theorem debyeQ_neg_le_one (s : ℝ) : debyeQ (-1) s ≤ 1 := by
  have := sqrt_le_sqrt (show 1 + -1 * exp (2 * s) ≤ 1 by linarith [exp_pos (2 * s)])
  rwa [sqrt_one] at this

theorem debyeQ_neg_anti {s t : ℝ} (hst : s ≤ t) : debyeQ (-1) t ≤ debyeQ (-1) s :=
  sqrt_le_sqrt (by have := exp_le_exp.2 (show 2 * s ≤ 2 * t by linarith); linarith)

/-- **The Liouville–Green data for `J_ν(νz)`**, on `(−∞, ξ(s₂))`. -/
theorem debyeCaseIData_J {s₂ : ℝ} (hs₂ : s₂ < 0) (n : ℕ) :
    CaseIData (Iio (debyeXi (-1) s₂)) (fun ξ => debyePsi (debyeQ (-1) (debyeSJ hs₂ ξ)))
      (debyeA (debyeQ (-1)) (debyeSJ hs₂)) (debyeA' (debyeQ (-1)) (debyeSJ hs₂))
      (debyeA'' (debyeQ (-1)) (debyeSJ hs₂)) n := by
  have hneg : ∀ ξ ∈ Iic (debyeXi (-1) s₂), debyeSJ hs₂ ξ < 0 := fun ξ hξ =>
    lt_of_le_of_lt (debyeSJ_le hs₂ hξ) hs₂
  have hS := fun ξ (hξ : ξ ∈ Iic (debyeXi (-1) s₂)) => hasDerivAt_debyeSJ hs₂ hξ
  have hQ := fun ξ (hξ : ξ ∈ Iic (debyeXi (-1) s₂)) =>
    hasDerivAt_debyeQ (debye_one_sub_exp_pos (hneg ξ hξ))
  have hq := fun ξ (hξ : ξ ∈ Iic (debyeXi (-1) s₂)) => debyeQ_pos (debye_one_sub_exp_pos (hneg ξ hξ))
  have hq2 : 0 < debyeQ (-1) s₂ := debyeQ_pos (debye_one_sub_exp_pos hs₂)
  have hd := fun ξ (hξ : ξ ∈ Iic (debyeXi (-1) s₂)) => hasDerivAt_debyeP (hS ξ hξ) (hQ ξ hξ) (hq ξ hξ)
  have hpos : ∀ ξ ∈ Iic (debyeXi (-1) s₂), 0 ≤ debyeH (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ := by
    intro ξ hξ
    have h1 : 1 ≤ (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ :=
      one_le_inv₀ (hq ξ hξ) |>.2 (debyeQ_neg_le_one _)
    simp only [debyeH]
    have h2 : 1 ≤ (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ ^ 2 := one_le_pow₀ h1
    have h3 : 0 ≤ (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹ ^ 2 := sq_nonneg _
    nlinarith
  have hint : IntegrableOn (fun ξ => debyeH (debyeQ (-1) (debyeSJ hs₂ ξ))⁻¹)
      (Iio (debyeXi (-1) s₂)) := by
    refine (integrableOn_Iic_of_hasDerivAt_nonneg (L := 1) hd ?_ hpos ?_).mono_set Iio_subset_Iic_self
    · exact fun ξ hξ => ((contDiff_debyeH.continuous.continuousAt).comp
        (hd ξ hξ).continuousAt).continuousWithinAt
    · have hbot : Tendsto (debyeSJ hs₂) atBot atBot :=
        (debyeIsoJ _).symm.monotone.tendsto_atBot_atBot fun b =>
          ⟨debyeXiGlue (s₂ / 2) b, ((debyeIsoJ _).symm_apply_apply b).le⟩
      have := ((tendsto_debyeQ_atBot (-1)).comp hbot).inv₀ one_ne_zero
      simpa using this
  refine debye_caseIData n isOpen_Iio ordConnected_Iio ⟨debyeXi (-1) s₂ - 1, by simp⟩
    (fun ξ hξ => hS ξ (le_of_lt hξ)) (fun ξ hξ => hQ ξ (le_of_lt hξ))
    (fun ξ hξ => hq ξ (le_of_lt hξ)) hint (M := (debyeQ (-1) s₂)⁻¹) fun ξ hξ => ?_
  exact inv_anti₀ hq2 (debyeQ_neg_anti (debyeSJ_le hs₂ (le_of_lt hξ)))

end Azurite.DLMF
