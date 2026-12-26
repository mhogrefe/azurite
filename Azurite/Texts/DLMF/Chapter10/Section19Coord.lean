/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Debye's Liouville coordinates (for DLMF 10.19.3–10.19.4)

With `s = ln z` and `σ = +1` (modified Bessel, `I_ν(νz)`) or `σ = −1` (Bessel, `J_ν(νz)`, `z < 1`):
`q = (1 + σe^{2s})^{1/2}` (`= 1/p` in DLMF's notation 10.41.8), `q_s = (q² − 1)/q`, and
`ξ = q + s − ln(1 + q)` (10.41.7 for `σ = 1`; `tanh α − α` at `z = sech α` for `σ = −1`), with
`ξ_s = q > 0`. A continuous strictly increasing `f : ℝ → ℝ` tending to `±∞` is an order
isomorphism (`orderIsoOfTendsto`), whose inverse is differentiable where `f` is, with
derivative `1/f′` (`hasDerivAt_orderIsoOfTendsto_symm`). For `σ = −1` the coordinate is glued
to a linear tail beyond `s₁ < 0` (`debyeXiGlue`) so that it is defined on all of `ℝ`.
-/

open Real Filter Topology Set

namespace Azurite.DLMF

/-! ### Inverses of increasing maps `ℝ → ℝ` -/

theorem surjective_of_tendsto {f : ℝ → ℝ} (hc : Continuous f) (hbot : Tendsto f atBot atBot)
    (htop : Tendsto f atTop atTop) : Function.Surjective f := fun y => by
  obtain ⟨a, ha⟩ := (hbot.eventually (eventually_le_atBot y)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (eventually_ge_atTop y)).exists
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := a) (b := b) hc.continuousOn
    (show y ∈ uIcc (f a) (f b) from mem_uIcc.2 (Or.inl ⟨ha, hb⟩))
  exact ⟨x, hx⟩

/-- A continuous strictly increasing `f : ℝ → ℝ` with `f → ±∞` at `±∞`, as `ℝ ≃o ℝ`. -/
noncomputable def orderIsoOfTendsto {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f)
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective f hf (surjective_of_tendsto hc hbot htop)

theorem orderIsoOfTendsto_apply {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f)
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) (x : ℝ) :
    orderIsoOfTendsto hf hc hbot htop x = f x := rfl

theorem apply_orderIsoOfTendsto_symm {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f)
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) (y : ℝ) :
    f ((orderIsoOfTendsto hf hc hbot htop).symm y) = y :=
  (orderIsoOfTendsto hf hc hbot htop).apply_symm_apply y

theorem hasDerivAt_orderIsoOfTendsto_symm {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f)
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) {y f' : ℝ}
    (hd : HasDerivAt f f' ((orderIsoOfTendsto hf hc hbot htop).symm y)) (hf' : f' ≠ 0) :
    HasDerivAt (orderIsoOfTendsto hf hc hbot htop).symm f'⁻¹ y :=
  hd.of_local_left_inverse (orderIsoOfTendsto hf hc hbot htop).symm.continuous.continuousAt hf'
    (Eventually.of_forall fun y => apply_orderIsoOfTendsto_symm hf hc hbot htop y)

/-! ### The coordinates `q`, `ξ` -/

/-- `q = (1 + σe^{2s})^{1/2}` (`= 1/p`). -/
noncomputable def debyeQ (σ s : ℝ) : ℝ := √(1 + σ * exp (2 * s))

/-- `ξ = q + s − ln(1 + q)`. -/
noncomputable def debyeXi (σ s : ℝ) : ℝ := debyeQ σ s + s - log (1 + debyeQ σ s)

theorem debyeQ_sq {σ s : ℝ} (h : 0 ≤ 1 + σ * exp (2 * s)) :
    debyeQ σ s ^ 2 = 1 + σ * exp (2 * s) := sq_sqrt h

theorem debyeQ_pos {σ s : ℝ} (h : 0 < 1 + σ * exp (2 * s)) : 0 < debyeQ σ s := sqrt_pos.2 h

theorem debyeQ_nonneg (σ s : ℝ) : 0 ≤ debyeQ σ s := sqrt_nonneg _

theorem hasDerivAt_debyeQ {σ s : ℝ} (h : 0 < 1 + σ * exp (2 * s)) :
    HasDerivAt (debyeQ σ) ((debyeQ σ s ^ 2 - 1) / debyeQ σ s) s := by
  have hq := debyeQ_pos h
  have h1 : HasDerivAt (fun s => 1 + σ * exp (2 * s)) (σ * (exp (2 * s) * 2)) s := by
    have := ((hasDerivAt_id s).const_mul 2).exp.const_mul σ |>.const_add 1
    simpa using this
  have h2 := (hasDerivAt_sqrt h.ne').comp s h1
  convert h2 using 1
  · rfl
  · rw [debyeQ_sq h.le]
    simp only [debyeQ] at hq ⊢
    field_simp
    ring

theorem hasDerivAt_debyeXi {σ s : ℝ} (h : 0 < 1 + σ * exp (2 * s)) :
    HasDerivAt (debyeXi σ) (debyeQ σ s) s := by
  have hq := debyeQ_pos h
  have hQ := hasDerivAt_debyeQ h
  have hl := (hQ.const_add 1).log (by positivity)
  have := (hQ.add (hasDerivAt_id s)).sub hl
  convert this using 1
  · funext y; simp [debyeXi]
  · have h1 : 0 < 1 + debyeQ σ s := by linarith
    field_simp
    ring

theorem debyeXi_le (σ s : ℝ) : debyeXi σ s ≤ debyeQ σ s + s := by
  have : 0 ≤ log (1 + debyeQ σ s) := log_nonneg (by linarith [debyeQ_nonneg σ s])
  simp only [debyeXi]; linarith

theorem le_debyeXi (σ s : ℝ) : s ≤ debyeXi σ s := by
  have h := log_le_sub_one_of_pos (show 0 < 1 + debyeQ σ s by linarith [debyeQ_nonneg σ s])
  simp only [debyeXi]; linarith

/-! ### `σ = 1`: the modified Bessel side -/

theorem debye_one_add_exp_pos (s : ℝ) : 0 < 1 + 1 * exp (2 * s) := by positivity

theorem strictMono_debyeXi_one : StrictMono (debyeXi 1) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_debyeXi (debye_one_add_exp_pos s)).deriv]; exact debyeQ_pos (debye_one_add_exp_pos s)

theorem continuous_debyeXi_one : Continuous (debyeXi 1) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_debyeXi (debye_one_add_exp_pos s)).continuousAt

theorem tendsto_debyeXi_one_atBot : Tendsto (debyeXi 1) atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_left atBot (√2) tendsto_id)
  filter_upwards [eventually_le_atBot 0] with s hs
  have hq : debyeQ 1 s ≤ √2 := by
    refine sqrt_le_sqrt ?_
    have : exp (2 * s) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  have := debyeXi_le 1 s
  simp only [id]; linarith

theorem tendsto_debyeXi_one_atTop : Tendsto (debyeXi 1) atTop atTop :=
  tendsto_atTop_mono (le_debyeXi 1) tendsto_id

/-- `ξ ↦ s` on the modified Bessel side, `ℝ ≃o ℝ`. -/
noncomputable def debyeIsoI : ℝ ≃o ℝ :=
  orderIsoOfTendsto strictMono_debyeXi_one continuous_debyeXi_one tendsto_debyeXi_one_atBot
    tendsto_debyeXi_one_atTop

/-- The inverse coordinate `s(ξ)` for `σ = 1`. -/
noncomputable def debyeSI (ξ : ℝ) : ℝ := debyeIsoI.symm ξ

theorem debyeXi_debyeSI (ξ : ℝ) : debyeXi 1 (debyeSI ξ) = ξ :=
  apply_orderIsoOfTendsto_symm _ _ _ _ ξ

theorem debyeSI_debyeXi (s : ℝ) : debyeSI (debyeXi 1 s) = s :=
  debyeIsoI.symm_apply_apply s

theorem hasDerivAt_debyeSI (ξ : ℝ) :
    HasDerivAt debyeSI (debyeQ 1 (debyeSI ξ))⁻¹ ξ :=
  hasDerivAt_orderIsoOfTendsto_symm _ _ _ _ (hasDerivAt_debyeXi (debye_one_add_exp_pos _))
    (debyeQ_pos (debye_one_add_exp_pos _)).ne'

theorem tendsto_debyeSI_atBot : Tendsto debyeSI atBot atBot :=
  debyeIsoI.symm.monotone.tendsto_atBot_atBot fun b => ⟨debyeXi 1 b, (debyeSI_debyeXi b).le⟩

theorem tendsto_debyeSI_atTop : Tendsto debyeSI atTop atTop :=
  debyeIsoI.symm.monotone.tendsto_atTop_atTop fun b => ⟨debyeXi 1 b, (debyeSI_debyeXi b).ge⟩

/-! ### `σ = −1`: the Bessel side, glued beyond `s₁ < 0` -/

theorem debye_one_sub_exp_pos {s : ℝ} (hs : s < 0) : 0 < 1 + -1 * exp (2 * s) := by
  have : exp (2 * s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

theorem strictMonoOn_debyeXi_neg : StrictMonoOn (debyeXi (-1)) (Iio 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 0) (fun s hs =>
    (hasDerivAt_debyeXi (debye_one_sub_exp_pos hs)).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Iio] at hs
  rw [(hasDerivAt_debyeXi (debye_one_sub_exp_pos hs)).deriv]
  exact debyeQ_pos (debye_one_sub_exp_pos hs)

/-- `ξ` for `σ = −1` on `(−∞, s₁]`, continued linearly with slope `1` beyond `s₁`. -/
noncomputable def debyeXiGlue (s₁ s : ℝ) : ℝ := debyeXi (-1) (min s s₁) + (max s s₁ - s₁)

theorem debyeXiGlue_of_le {s₁ s : ℝ} (h : s ≤ s₁) : debyeXiGlue s₁ s = debyeXi (-1) s := by
  simp [debyeXiGlue, min_eq_left h, max_eq_right h]

theorem continuous_debyeXiGlue {s₁ : ℝ} (hs₁ : s₁ < 0) : Continuous (debyeXiGlue s₁) := by
  have hm : Continuous fun s : ℝ => min s s₁ := continuous_id.min continuous_const
  have h1 : Continuous fun s => debyeXi (-1) (min s s₁) :=
    continuous_iff_continuousAt.2 fun s =>
      ((hasDerivAt_debyeXi (s := min s s₁)
        (debye_one_sub_exp_pos (lt_of_le_of_lt (min_le_right s s₁) hs₁))).continuousAt).comp
        (f := fun s : ℝ => min s s₁) hm.continuousAt
  exact h1.add ((continuous_id.max continuous_const).sub continuous_const)

theorem strictMono_debyeXiGlue {s₁ : ℝ} (hs₁ : s₁ < 0) : StrictMono (debyeXiGlue s₁) := by
  intro a b hab
  simp only [debyeXiGlue]
  have hm : min a s₁ ≤ min b s₁ := min_le_min_right _ hab.le
  have hM : max a s₁ ≤ max b s₁ := max_le_max_right _ hab.le
  have hmem : ∀ x : ℝ, min x s₁ ∈ Iio (0 : ℝ) := fun x => lt_of_le_of_lt (min_le_right _ _) hs₁
  rcases hm.lt_or_eq with hlt | heq
  · have := strictMonoOn_debyeXi_neg (hmem a) (hmem b) hlt
    linarith
  · have hb : s₁ < b := by
      by_contra h; push Not at h
      have : min a s₁ = a := min_eq_left (by linarith)
      rw [this, min_eq_left h] at heq; linarith
    have : max a s₁ < max b s₁ := by
      rw [max_eq_left hb.le]; exact max_lt hab hb
    rw [heq]; linarith

theorem tendsto_debyeXiGlue_atBot {s₁ : ℝ} (_hs₁ : s₁ < 0) : Tendsto (debyeXiGlue s₁) atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_left atBot 1 tendsto_id)
  filter_upwards [eventually_le_atBot s₁] with s hs
  rw [debyeXiGlue_of_le hs]
  have hq : debyeQ (-1) s ≤ 1 := by
    have := sqrt_le_sqrt (show 1 + -1 * exp (2 * s) ≤ 1 by have := exp_pos (2 * s); linarith)
    rwa [sqrt_one] at this
  have := debyeXi_le (-1) s
  simp only [id]; linarith

theorem tendsto_debyeXiGlue_atTop (s₁ : ℝ) : Tendsto (debyeXiGlue s₁) atTop atTop := by
  refine (tendsto_atTop_add_const_right atTop (debyeXi (-1) s₁ - s₁) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop s₁] with s hs
  simp only [debyeXiGlue, min_eq_right hs, max_eq_left hs, id]
  ring

/-- `ξ ↦ s` on the Bessel side (glued at `s₁`), `ℝ ≃o ℝ`. -/
noncomputable def debyeIsoJ {s₁ : ℝ} (hs₁ : s₁ < 0) : ℝ ≃o ℝ :=
  orderIsoOfTendsto (strictMono_debyeXiGlue hs₁) (continuous_debyeXiGlue hs₁)
    (tendsto_debyeXiGlue_atBot hs₁) (tendsto_debyeXiGlue_atTop s₁)

end Azurite.DLMF
