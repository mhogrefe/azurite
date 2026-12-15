/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11Saddle
public import Azurite.Texts.DLMF.Chapter7.Section20

@[expose] public section

/-!
# §8.11(iv): large `a`, bounded `(x − a)/(2a)^{1/2}` (8.10.10)

With `p(τ) = τ − 1 − ln τ`, `P(a + 1, x) = ∫₀^{x/a} e^{−ap} / ∫₀^∞ e^{−ap}`
(`incGammaP_self_eq`). In `τ = 1 + w/√a` with `x = a + (2a)^{1/2} y`:
* `√a ∫₀^∞ e^{−ap} = √(2π) + O(1/a)` (Laplace's method, §5.11);
* `√a ∫₀^{x/a} e^{−ap} = ∫_{−√a}^{√2 y} e^{−a p(1 + w/√a)} dw`, and
  `a p(1 + w/√a) = w²/2 − w³/(3√a) + O(w⁴/a)` for `|w| ≤ √a/4` (`abs_log_one_add_sub_le`), so
  `|e^{−a p} − e^{−w²/2}(1 + w³/(3√a))| ≤ (w⁶ + 2w⁴) e^{−w²/4}/a`
  (`abs_exp_sub_one_sub_le_sq_mul_exp`); the tails are exponentially small;
* `∫_{−∞}^{√2 y} e^{−w²/2} dw = √(2π) · ½ erfc(−y)` (7.20.1) and
  `∫_{−∞}^{b} w³ e^{−w²/2} dw = −(b² + 2) e^{−b²/2}`.

8.11.11 (`γ*(1 − a, −x)` with Dawson's integral) is in `Section11Tricomi.lean`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Elementary inequalities -/

/-- `|e^u − 1 − u| ≤ u² e^{|u|}` for every real `u`. -/
theorem abs_exp_sub_one_sub_le_sq_mul_exp (u : ℝ) :
    |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have h0 : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg h0]
  have hneg := Real.add_one_le_exp (-u)
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos u
  have h1 : Real.exp u - 1 ≤ u * Real.exp u := by nlinarith
  have h2 : Real.exp u - 1 - u ≤ u * (Real.exp u - 1) := by nlinarith
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    calc Real.exp u - 1 - u ≤ u * (Real.exp u - 1) := h2
      _ ≤ u * (u * Real.exp u) := mul_le_mul_of_nonneg_left h1 hu
      _ = u ^ 2 * Real.exp u := by ring
  · have h3 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    have h4 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    calc Real.exp u - 1 - u ≤ u * (Real.exp u - 1) := h2
      _ = (-u) * (1 - Real.exp u) := by ring
      _ ≤ (-u) * (-u) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = u ^ 2 * 1 := by ring
      _ ≤ u ^ 2 * Real.exp |u| := mul_le_mul_of_nonneg_left h4 (sq_nonneg u)

/-- `|ln(1 + v) − v + v²/2 − v³/3| ≤ 2v⁴` for `|v| ≤ ½`. -/
theorem abs_log_one_add_sub_le {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |Real.log (1 + v) - v + v ^ 2 / 2 - v ^ 3 / 3| ≤ 2 * v ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, abs_neg, sub_neg_eq_add]
    at h
  norm_num at h
  have h1 : 0 < 1 - |v| := by linarith
  have h2 : |v| ^ 4 / (1 - |v|) ≤ 2 * v ^ 4 := by
    rw [div_le_iff₀ h1, show |v| ^ 4 = v ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    nlinarith [pow_nonneg (sq_nonneg v) 2, abs_nonneg v]
  refine le_trans (le_of_eq ?_) (h.trans h2)
  congr 1
  rw [add_comm 1 v]
  ring

theorem integrable_pow_mul_exp_neg_mul_sq' {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb
    (show (-1 : ℝ) < (k : ℝ) by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith)
  simp only [Real.rpow_natCast] at h
  exact h

/-! ### The central region -/

/-- The exponent in `v = w/√a`: `|s²(v³/3 + E)| ≤ s²v²/4` and `(s²(v³/3 + E))² ≤ s⁴v⁶`. -/
theorem shift_u_bounds {v s E : ℝ} (hv : |v| ≤ 1 / 4) (hE : |E| ≤ 2 * v ^ 4) :
    |s ^ 2 * (v ^ 3 / 3 + E)| ≤ s ^ 2 * v ^ 2 / 4 ∧ (s ^ 2 * (v ^ 3 / 3 + E)) ^ 2 ≤ s ^ 4 * v ^ 6 := by
  set t := |v| with ht
  have ht0 : 0 ≤ t := abs_nonneg v
  have hv2 : v ^ 2 = t ^ 2 := (sq_abs v).symm
  have hv3 : |v ^ 3| = t ^ 3 := abs_pow v 3
  have hv4 : v ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hv6 : v ^ 6 = t ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hX : |v ^ 3 / 3 + E| ≤ t ^ 3 / 3 + 2 * t ^ 4 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hE.trans (by rw [hv4])))
    rw [abs_div, hv3]; norm_num
  have hX2 : t ^ 3 / 3 + 2 * t ^ 4 ≤ t ^ 2 / 4 := by
    have : t ^ 3 / 3 + 2 * t ^ 4 = t ^ 2 * (t / 3 + 2 * t ^ 2) := by ring
    rw [this]
    have : t / 3 + 2 * t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg t]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  constructor
  · rw [abs_mul, abs_of_nonneg hs2, hv2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hX.trans hX2) hs2
  · have hY : (v ^ 3 / 3 + E) ^ 2 ≤ t ^ 6 := by
      rw [← sq_abs]
      have h0 : 0 ≤ |v ^ 3 / 3 + E| := abs_nonneg _
      have h1 : t ^ 3 / 3 + 2 * t ^ 4 ≤ t ^ 3 := by nlinarith [pow_nonneg ht0 3]
      calc |v ^ 3 / 3 + E| ^ 2 ≤ (t ^ 3) ^ 2 := pow_le_pow_left₀ h0 (hX.trans h1) 2
        _ = t ^ 6 := by ring
    rw [mul_pow, show (s ^ 2) ^ 2 = s ^ 4 by ring, hv6]
    exact mul_le_mul_of_nonneg_left hY (by positivity)

/-- `|e^{−a p(1 + w/√a)} − e^{−w²/2}(1 + w³/(3√a))| ≤ (w⁶ + 2w⁴) e^{−w²/4}/a`, `|w| ≤ √a/4`. -/
theorem laplace_shift_bound {a w : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ Real.sqrt a / 4) :
    |Real.exp (-(a * laplaceP (1 + w / Real.sqrt a))) -
        Real.exp (-(w ^ 2 / 2)) * (1 + w ^ 3 / (3 * Real.sqrt a))| ≤
      (w ^ 6 + 2 * w ^ 4) * Real.exp (-(w ^ 2 / 4)) / a := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt a := ⟨_, rfl⟩
  rw [← hs] at hw ⊢
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by linarith)
  have hsa : a = s ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  subst hsa
  obtain ⟨v, hv⟩ : ∃ v, v = w / s := ⟨_, rfl⟩
  have hvw : w = v * s := by rw [hv]; field_simp
  rw [← hv]
  subst hvw
  have hv4 : |v| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hs0] at hw
    nlinarith [abs_nonneg v]
  have hv1 : 0 < 1 + v := by linarith [neg_abs_le v]
  have hE := abs_log_one_add_sub_le (show |v| ≤ 1 / 2 by linarith)
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.log (1 + v) - v + v ^ 2 / 2 - v ^ 3 / 3 := ⟨_, rfl⟩
  rw [← hEdef] at hE
  obtain ⟨hu1, hu2⟩ := shift_u_bounds (s := s) hv4 hE
  set u := s ^ 2 * (v ^ 3 / 3 + E) with hu
  have hp : -(s ^ 2 * laplaceP (1 + v)) = -((v * s) ^ 2 / 2) + u := by
    rw [laplaceP, hu, hEdef]; ring
  have h3 : (v * s) ^ 3 / (3 * s) = s ^ 2 * (v ^ 3 / 3) := by field_simp
  have hdiff : Real.exp (-(s ^ 2 * laplaceP (1 + v))) -
      Real.exp (-((v * s) ^ 2 / 2)) * (1 + (v * s) ^ 3 / (3 * s)) =
      Real.exp (-((v * s) ^ 2 / 2)) * ((Real.exp u - 1 - u) + s ^ 2 * E) := by
    rw [hp, Real.exp_add, h3, hu]; ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hs2 : 0 < s ^ 2 := by positivity
  have haE : |s ^ 2 * E| ≤ 2 * (v * s) ^ 4 / s ^ 2 := by
    rw [abs_mul, abs_of_pos hs2]
    calc s ^ 2 * |E| ≤ s ^ 2 * (2 * v ^ 4) := mul_le_mul_of_nonneg_left hE hs2.le
      _ = 2 * (v * s) ^ 4 / s ^ 2 := by field_simp
  have hu1' : |u| ≤ (v * s) ^ 2 / 4 := by rw [mul_pow]; linarith
  have hu2' : u ^ 2 ≤ (v * s) ^ 6 / s ^ 2 := by
    have : (v * s) ^ 6 / s ^ 2 = s ^ 4 * v ^ 6 := by rw [div_eq_iff hs2.ne']; ring
    rw [this]; exact hu2
  have hq : |(Real.exp u - 1 - u) + s ^ 2 * E| ≤
      (v * s) ^ 6 / s ^ 2 * Real.exp ((v * s) ^ 2 / 4) + 2 * (v * s) ^ 4 / s ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_exp_sub_one_sub_le_sq_mul_exp u).trans ?_) haE)
    exact mul_le_mul hu2' (Real.exp_le_exp.2 hu1') (Real.exp_pos _).le (by positivity)
  generalize v * s = w at *
  have hm : Real.exp (-(w ^ 2 / 2)) * Real.exp (w ^ 2 / 4) = Real.exp (-(w ^ 2 / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have hm2 : Real.exp (-(w ^ 2 / 2)) ≤ Real.exp (-(w ^ 2 / 4)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg w])
  calc Real.exp (-(w ^ 2 / 2)) * |(Real.exp u - 1 - u) + s ^ 2 * E| ≤
      Real.exp (-(w ^ 2 / 2)) * (w ^ 6 / s ^ 2 * Real.exp (w ^ 2 / 4) + 2 * w ^ 4 / s ^ 2) :=
        mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    _ = w ^ 6 / s ^ 2 * (Real.exp (-(w ^ 2 / 2)) * Real.exp (w ^ 2 / 4)) +
        2 * w ^ 4 / s ^ 2 * Real.exp (-(w ^ 2 / 2)) := by ring
    _ ≤ w ^ 6 / s ^ 2 * Real.exp (-(w ^ 2 / 4)) + 2 * w ^ 4 / s ^ 2 * Real.exp (-(w ^ 2 / 4)) := by
        rw [hm]; gcongr
    _ = (w ^ 6 + 2 * w ^ 4) * Real.exp (-(w ^ 2 / 4)) / s ^ 2 := by ring

/-! ### Integrals of the model and of the comparison bound -/

/-- `(w⁶ + 2w⁴) e^{−w²/4}`. -/
noncomputable def shiftBound (w : ℝ) : ℝ := (w ^ 6 + 2 * w ^ 4) * Real.exp (-(w ^ 2 / 4))

theorem integrable_pow_mul_exp_quarter (k : ℕ) :
    Integrable fun w : ℝ => w ^ k * Real.exp (-(w ^ 2 / 4)) := by
  refine (integrable_pow_mul_exp_neg_mul_sq' (b := 1 / 4) (by norm_num) k).congr
    (ae_of_all _ fun w => ?_)
  simp only; congr 1; ring_nf

theorem integrable_shiftBound : Integrable shiftBound := by
  refine ((integrable_pow_mul_exp_quarter 6).add
    ((integrable_pow_mul_exp_quarter 4).const_mul 2)).congr (ae_of_all _ fun w => ?_)
  simp only [shiftBound, Pi.add_apply]; ring

theorem shiftBound_nonneg (w : ℝ) : 0 ≤ shiftBound w := by
  unfold shiftBound; positivity

/-- `K₁ = ∫ (w⁶ + 2w⁴) e^{−w²/4}`. -/
noncomputable def shiftK : ℝ := ∫ w, shiftBound w

/-- `(1 + |w|³) e^{−w²/4}`. -/
noncomputable def tailBound (w : ℝ) : ℝ := (1 + |w| ^ 3) * Real.exp (-(w ^ 2 / 4))

theorem integrable_tailBound : Integrable tailBound := by
  have h3 := (integrable_pow_mul_exp_quarter 3).norm
  refine ((integrable_pow_mul_exp_quarter 0).add h3).congr (ae_of_all _ fun w => ?_)
  simp only [tailBound, Pi.add_apply, pow_zero, one_mul, norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_pos (Real.exp_pos _)]
  ring

theorem tailBound_nonneg (w : ℝ) : 0 ≤ tailBound w := by
  unfold tailBound; positivity

/-- The model `e^{−w²/2}(1 + w³/(3√a))`. -/
noncomputable def shiftModel (a w : ℝ) : ℝ :=
  Real.exp (-(w ^ 2 / 2)) * (1 + w ^ 3 / (3 * Real.sqrt a))

theorem integrable_shiftModel (a : ℝ) : Integrable (shiftModel a) := by
  have h0 := integrable_pow_mul_exp_neg_mul_sq' (b := 1 / 2) (by norm_num) 0
  have h3 := integrable_pow_mul_exp_neg_mul_sq' (b := 1 / 2) (by norm_num) 3
  refine (h0.add (h3.div_const (3 * Real.sqrt a))).congr (ae_of_all _ fun w => ?_)
  simp only [shiftModel, Pi.add_apply, pow_zero, one_mul]
  rw [show -(1 / 2) * w ^ 2 = -(w ^ 2 / 2) by ring]
  ring

theorem abs_shiftModel_le {a : ℝ} (ha : 1 ≤ a) (w : ℝ) :
    |shiftModel a w| ≤ Real.exp (-(w ^ 2 / 2)) * (1 + |w| ^ 3) := by
  have hs : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 ha
  rw [shiftModel, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.sqrt a)]
  have : |w| ^ 3 / (3 * Real.sqrt a) ≤ |w| ^ 3 :=
    div_le_self (by positivity) (by linarith)
  linarith

/-! ### `∫₀^u e^{−ap}` and the substitution `τ = 1 + w/√a` -/

theorem measurable_laplaceP : Measurable laplaceP := by
  unfold laplaceP; fun_prop

theorem intervalIntegrable_exp_neg_laplaceP {a : ℝ} (ha : 0 ≤ a) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    IntervalIntegrable (fun τ => Real.exp (-(a * laplaceP τ))) volume u v := by
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (g := fun _ => (1 : ℝ))
    ((continuous_const.integrableOn_uIcc (a := u) (b := v)).mono_set uIoc_subset_uIcc)
    ((Real.measurable_exp.comp (measurable_const.mul measurable_laplaceP).neg).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun τ hτ => ?_))
  have hτ0 : 0 < τ := by
    rcases hτ with ⟨h1, _⟩
    exact lt_of_le_of_lt (le_min hu hv) h1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := laplaceP_nonneg hτ0
  nlinarith

/-- `∫_{−√a}^{b} e^{−a p(1 + w/√a)} dw = √a ∫₀^{1 + b/√a} e^{−ap}`. -/
theorem integral_shift {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ w in (-Real.sqrt a)..b, Real.exp (-(a * laplaceP (1 + w / Real.sqrt a))) =
      Real.sqrt a * ∫ τ in (0 : ℝ)..(1 + b / Real.sqrt a), Real.exp (-(a * laplaceP τ)) := by
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have h := intervalIntegral.integral_comp_div_add (f := fun τ => Real.exp (-(a * laplaceP τ)))
    (a := -Real.sqrt a) (b := b) hs0.ne' 1
  simp only [neg_div, div_self hs0.ne', neg_add_cancel, smul_eq_mul] at h
  rw [add_comm 1 (b / Real.sqrt a), ← h]
  refine intervalIntegral.integral_congr fun w _ => ?_
  simp only [add_comm]

/-- `γ(a + 1, x) = a^{a+1} e^{−a} ∫₀^{x/a} e^{−ap}` (`t = aτ`). -/
theorem incGammaLowerR_add_one_eq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    incGammaLowerR (a + 1) x =
      a ^ (a + 1) * Real.exp (-a) * ∫ τ in (0 : ℝ)..(x / a), Real.exp (-(a * laplaceP τ)) := by
  have h := intervalIntegral.integral_comp_mul_left (fun t : ℝ => t ^ a * Real.exp (-t))
    (c := a) ha.ne' (a := 0) (b := x / a)
  simp only [mul_zero, mul_div_cancel₀ x ha.ne', smul_eq_mul] at h
  have hpt : ∀ τ ∈ uIcc (0 : ℝ) (x / a), 0 < τ →
      (a * τ) ^ a * Real.exp (-(a * τ)) = a ^ a * Real.exp (-a) * Real.exp (-(a * laplaceP τ)) := by
    intro τ _ hτ
    rw [Real.mul_rpow ha.le hτ.le, Real.rpow_def_of_pos hτ, laplaceP]
    have : Real.exp (Real.log τ * a) * Real.exp (-(a * τ)) =
        Real.exp (-a) * Real.exp (-(a * (τ - 1 - Real.log τ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc a ^ a * Real.exp (Real.log τ * a) * Real.exp (-(a * τ)) =
        a ^ a * (Real.exp (Real.log τ * a) * Real.exp (-(a * τ))) := by ring
      _ = _ := by rw [this]; ring
  have hcongr : ∫ τ in (0 : ℝ)..(x / a), (a * τ) ^ a * Real.exp (-(a * τ)) =
      a ^ a * Real.exp (-a) * ∫ τ in (0 : ℝ)..(x / a), Real.exp (-(a * laplaceP τ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => ?_)
    have hxa : 0 ≤ x / a := div_nonneg hx ha.le
    rw [uIoc_of_le hxa] at hτ
    exact hpt τ (Ioc_subset_Icc_self.trans (uIcc_of_le hxa ▸ le_rfl) hτ) hτ.1
  rw [incGammaLowerR, show a + 1 - 1 = a by ring]
  rw [hcongr] at h
  have hpow : a ^ (a + 1) = a * a ^ a := by rw [Real.rpow_add_one ha.ne']; ring
  rw [hpow]
  have : ∫ t in (0 : ℝ)..x, t ^ a * Real.exp (-t) =
      a * (a⁻¹ * ∫ t in (0 : ℝ)..x, t ^ a * Real.exp (-t)) := by
    field_simp
  rw [this, ← h]
  ring

theorem intervalIntegrable_shift {a : ℝ} (ha : 0 < a) {u v : ℝ} (hu : -Real.sqrt a ≤ u)
    (hv : -Real.sqrt a ≤ v) :
    IntervalIntegrable (fun w => Real.exp (-(a * laplaceP (1 + w / Real.sqrt a)))) volume u v := by
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (g := fun _ => (1 : ℝ))
    ((continuous_const.integrableOn_uIcc (a := u) (b := v)).mono_set uIoc_subset_uIcc)
    ((Real.measurable_exp.comp (measurable_const.mul (measurable_laplaceP.comp
      (measurable_const.add (measurable_id.div_const _)))).neg).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun w hw => ?_))
  have hw0 : -Real.sqrt a < w := by
    rcases hw with ⟨h1, _⟩
    exact lt_of_le_of_lt (le_min hu hv) h1
  have hτ : 0 < 1 + w / Real.sqrt a := by
    have : -1 < w / Real.sqrt a := by rw [lt_div_iff₀ hs0]; linarith
    linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := laplaceP_nonneg hτ
  nlinarith

/-- The central region: `|∫_c^d (e^{−a p(1 + w/√a)} − model)| ≤ K₁/a`. -/
theorem central_bound {a c d : ℝ} (ha : 1 ≤ a) (hcd : c ≤ d) (hc : -(Real.sqrt a / 4) ≤ c)
    (hd : d ≤ Real.sqrt a / 4) :
    |(∫ w in c..d, Real.exp (-(a * laplaceP (1 + w / Real.sqrt a)))) -
      ∫ w in c..d, shiftModel a w| ≤ shiftK / a := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hf := intervalIntegrable_shift ha0 (u := c) (v := d) (by linarith) (by linarith)
  have hg := (integrable_shiftModel a).intervalIntegrable (a := c) (b := d)
  rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hcd (ae_of_all _ fun w hw => ?_)
    ((integrable_shiftBound.div_const a).intervalIntegrable)).trans ?_
  · have hw : |w| ≤ Real.sqrt a / 4 := abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [Real.norm_eq_abs, shiftModel]
    exact laplace_shift_bound ha hw
  · rw [intervalIntegral.integral_of_le hcd, integral_div]
    refine div_le_div_of_nonneg_right ?_ ha0.le
    exact setIntegral_le_integral integrable_shiftBound (ae_of_all _ shiftBound_nonneg)

theorem laplaceP_ge_three_quarters {τ : ℝ} (h0 : 0 < τ) (h : τ ≤ 3 / 4) :
    laplaceP (3 / 4) ≤ laplaceP τ := by
  have hl := Real.one_sub_inv_le_log_of_pos (show 0 < (3 / 4) / τ by positivity)
  rw [Real.log_div (by norm_num) h0.ne', inv_div] at hl
  rw [laplaceP, laplaceP]
  have : 1 - τ / (3 / 4) ≤ Real.log (3 / 4) - Real.log τ := hl
  nlinarith

/-- The left tail `w ∈ (−√a, −√a/4]`: `τ ∈ (0, ¾]`. -/
theorem left_tail_bound {a : ℝ} (ha : 1 ≤ a) :
    |∫ w in (-Real.sqrt a)..(-(Real.sqrt a / 4)),
      Real.exp (-(a * laplaceP (1 + w / Real.sqrt a)))| ≤
      Real.sqrt a * Real.exp (-(a * laplaceP (3 / 4))) := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-(a * laplaceP (3 / 4))))
    fun w hw => ?_).trans ?_
  · rw [uIoc_of_le (by linarith)] at hw
    have hτ0 : 0 < 1 + w / Real.sqrt a := by
      have : -1 < w / Real.sqrt a := by rw [lt_div_iff₀ hs0]; linarith [hw.1]
      linarith
    have hτ1 : 1 + w / Real.sqrt a ≤ 3 / 4 := by
      have : w / Real.sqrt a ≤ -(1 / 4) := by rw [div_le_iff₀ hs0]; linarith [hw.2]
      linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have := laplaceP_ge_three_quarters hτ0 hτ1
    nlinarith
  · rw [abs_of_nonneg (by linarith)]
    have := Real.exp_pos (-(a * laplaceP (3 / 4)))
    nlinarith

/-- The tail of the model: `|∫_{−∞}^{−√a/4} model| ≤ e^{−a/64} ∫ (1 + |w|³) e^{−w²/4}`. -/
theorem model_tail_bound {a : ℝ} (ha : 1 ≤ a) :
    |∫ w in Iic (-(Real.sqrt a / 4)), shiftModel a w| ≤
      Real.exp (-(a / 64)) * ∫ w, tailBound w := by
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 (by linarith)
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun w => Real.exp (-(a / 64)) * tailBound w)
    ((integrable_tailBound.const_mul _).integrableOn)
    ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun w hw => ?_))).trans ?_
  · rw [Real.norm_eq_abs]
    refine (abs_shiftModel_le ha w).trans ?_
    have hw2 : a / 16 ≤ w ^ 2 := by
      have hw' : w ≤ -(Real.sqrt a / 4) := hw
      nlinarith
    have he : Real.exp (-(w ^ 2 / 2)) ≤ Real.exp (-(a / 64)) * Real.exp (-(w ^ 2 / 4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    rw [tailBound]
    calc Real.exp (-(w ^ 2 / 2)) * (1 + |w| ^ 3) ≤
        Real.exp (-(a / 64)) * Real.exp (-(w ^ 2 / 4)) * (1 + |w| ^ 3) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral integrable_tailBound (ae_of_all _ tailBound_nonneg))
      (Real.exp_pos _).le

/-- `|∫_{−∞}^b model| ≤ ∫ (1 + |w|³) e^{−w²/4}`. -/
theorem abs_integral_model_le {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    |∫ w in Iic b, shiftModel a w| ≤ ∫ w, tailBound w := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le integrable_tailBound.integrableOn
    (ae_of_all _ fun w => ?_)).trans
    (setIntegral_le_integral integrable_tailBound (ae_of_all _ tailBound_nonneg))
  rw [Real.norm_eq_abs, tailBound]
  refine (abs_shiftModel_le ha w).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg w]))
    (by positivity)

/-! ### Closed forms -/

theorem integral_Iic_gauss (b : ℝ) :
    ∫ w in Iic b, Real.exp (-(w ^ 2 / 2)) = Real.sqrt (2 * π) * (1 / 2 * BZ.erfc (-b / √2)) := by
  have h := normal_cdf_eq_erfc b 0 one_pos
  simp only [sub_zero, one_pow, mul_one, one_mul, zero_sub] at h
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [← h]
  field_simp

theorem tendsto_sq_mul_exp_atBot :
    Tendsto (fun w : ℝ => (w ^ 2 + 2) * Real.exp (-(w ^ 2 / 2))) atBot (𝓝 0) := by
  have hq : Tendsto (fun w : ℝ => w ^ 2 / 2) atBot atTop := by
    have := ((tendsto_pow_atTop (two_ne_zero)).atTop_div_const (two_pos : (0 : ℝ) < 2)).comp
      tendsto_neg_atBot_atTop
    refine this.congr fun w => ?_
    simp [Function.comp_apply]
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hq
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hq
  have := (h1.const_mul 2).add (h0.const_mul 2)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun w => ?_
  simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
  ring

theorem integral_Iic_cube_gauss (b : ℝ) :
    ∫ w in Iic b, w ^ 3 * Real.exp (-(w ^ 2 / 2)) = -((b ^ 2 + 2) * Real.exp (-(b ^ 2 / 2))) := by
  have hF : ∀ x : ℝ, HasDerivAt (fun w : ℝ => -((w ^ 2 + 2) * Real.exp (-(w ^ 2 / 2))))
      (x ^ 3 * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).add_const 2).mul
      ((((hasDerivAt_pow 2 x).div_const 2).neg).exp)).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hint : IntegrableOn (fun w : ℝ => w ^ 3 * Real.exp (-(w ^ 2 / 2))) (Iic b) := by
    refine ((integrable_pow_mul_exp_neg_mul_sq' (b := 1 / 2) (by norm_num) 3).congr
      (ae_of_all _ fun w => ?_)).integrableOn
    simp only; congr 1; ring_nf
  have h := integral_Iic_of_hasDerivAt_of_tendsto (m := 0)
    ((hF b).continuousAt.continuousWithinAt) (fun x _ => hF x) hint
    (by simpa using tendsto_sq_mul_exp_atBot.neg)
  rw [h, sub_zero]

/-- `∫_{−∞}^b model = √(2π) · ½ erfc(−b/√2) − (b² + 2) e^{−b²/2}/(3√a)`. -/
theorem integral_Iic_model (a b : ℝ) :
    ∫ w in Iic b, shiftModel a w = Real.sqrt (2 * π) * (1 / 2 * BZ.erfc (-b / √2)) -
      (b ^ 2 + 2) * Real.exp (-(b ^ 2 / 2)) / (3 * Real.sqrt a) := by
  have h0 : IntegrableOn (fun w : ℝ => Real.exp (-(w ^ 2 / 2))) (Iic b) := by
    refine ((integrable_pow_mul_exp_neg_mul_sq' (b := 1 / 2) (by norm_num) 0).congr
      (ae_of_all _ fun w => ?_)).integrableOn
    simp only [pow_zero, one_mul]; congr 1; ring_nf
  have h3 : IntegrableOn (fun w : ℝ => w ^ 3 * Real.exp (-(w ^ 2 / 2)) / (3 * Real.sqrt a)) (Iic b) := by
    refine (((integrable_pow_mul_exp_neg_mul_sq' (b := 1 / 2) (by norm_num) 3).div_const
      (3 * Real.sqrt a)).congr (ae_of_all _ fun w => ?_)).integrableOn
    simp only; congr 2; ring_nf
  have hsplit : ∀ w, shiftModel a w =
      Real.exp (-(w ^ 2 / 2)) + w ^ 3 * Real.exp (-(w ^ 2 / 2)) / (3 * Real.sqrt a) := by
    intro w; rw [shiftModel]; ring
  simp_rw [hsplit]
  rw [integral_add h0 h3, integral_div, integral_Iic_gauss, integral_Iic_cube_gauss]
  ring

/-! ### The denominator `√a ∫₀^∞ e^{−ap} = √(2π) + O(1/a)` -/

theorem laplace_full_bound :
    ∃ K A : ℝ, 1 ≤ A ∧ ∀ a : ℝ, A ≤ a →
      |Real.sqrt a * (∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ))) - Real.sqrt (2 * π)| ≤ K / a := by
  obtain ⟨C1, X1, hX1, hL⟩ := laplace_bound laplace_left 2
  obtain ⟨C2, X2, hX2, hR⟩ := laplace_bound laplace_right 2
  refine ⟨C1 + C2, max (max X1 X2) 1, le_max_right _ _, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_of_max_le_right ha
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hbL := hL a ((le_max_left _ _).trans (le_of_max_le_left ha))
  have hbR := hR a ((le_max_right _ _).trans (le_of_max_le_left ha))
  have hsplit := integral_laplace_split ha1
  have hsc : (Real.sqrt a : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hw2 : a ^ (-watsonExp 1 2 2) = (Real.sqrt a ^ 3)⁻¹ := rpow_neg_half_succ ha0 2
  rw [hw2] at hbL hbR
  have hsum : ∑ s ∈ Finset.range 2, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB 1 s *
      ((a ^ (-watsonExp 1 2 s) : ℝ) : ℂ) +
      ∑ s ∈ Finset.range 2, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB (-1) s *
      ((a ^ (-watsonExp 1 2 s) : ℝ) : ℂ) = ((Real.sqrt (2 * π) / Real.sqrt a : ℝ) : ℂ) := by
    simp only [laplaceCoeff_one, laplaceCoeff_neg_one, rpow_neg_half_succ ha0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, watsonExp]
    norm_num [Real.Gamma_one_half_eq, stirlingA_zero]
    field_simp
    ring
  have hreal : ((Real.sqrt a * (∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ))) -
      Real.sqrt (2 * π) : ℝ) : ℂ) = (Real.sqrt a : ℂ) *
      (((∫ t in Ioo (-1 : ℝ) 0, (Real.exp (-(a * laplaceP (-t))) : ℂ) * 1) -
        ∑ s ∈ Finset.range 2, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB 1 s *
          ((a ^ (-watsonExp 1 2 s) : ℝ) : ℂ)) +
      ((∫ t in Ioi (1 : ℝ), (Real.exp (-(a * laplaceP t)) : ℂ) * 1) -
        ∑ s ∈ Finset.range 2, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB (-1) s *
          ((a ^ (-watsonExp 1 2 s) : ℝ) : ℂ))) := by
    rw [ofReal_sub, ofReal_mul, hsplit]
    have : (Real.sqrt a : ℂ) * ((Real.sqrt (2 * π) / Real.sqrt a : ℝ) : ℂ) = Real.sqrt (2 * π) := by
      push_cast; field_simp
    rw [← this, ← hsum]
    ring
  have hn := congrArg norm hreal
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs0.le] at hn
  rw [hn]
  calc Real.sqrt a * ‖_‖ ≤ Real.sqrt a * (C1 * (Real.sqrt a ^ 3)⁻¹ + C2 * (Real.sqrt a ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hbL hbR)) hs0.le
    _ = (C1 + C2) / a := by
        rw [show Real.sqrt a ^ 3 = Real.sqrt a * a by rw [pow_succ, hsa]; ring]; field_simp

/-! ### 8.11.10 -/

/-- `P(a + 1, x) = ∫₀^{x/a} e^{−ap} / ∫₀^∞ e^{−ap}`. -/
theorem incGammaP_self_eq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    incGammaLowerR (a + 1) x / Real.Gamma (a + 1) =
      (∫ τ in (0 : ℝ)..(x / a), Real.exp (-(a * laplaceP τ))) /
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ)) := by
  rw [incGammaLowerR_add_one_eq ha hx, Gamma_add_one_eq_laplace ha]
  have : a ^ (a + 1) * Real.exp (-a) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ this

/-- The final algebra: `|N/D − M/r| ≤ (E r + K κ)/((r/2) r)/a` from `|N − M| ≤ E/a`,
`|D − r| ≤ κ/a`, `D ≥ r/2`, `|M| ≤ K`. -/
theorem abs_div_sub_div_le {N D M r E K κ a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hNM : |N - M| ≤ E / a) (hDr : |D - r| ≤ κ / a) (hD : r / 2 ≤ D) (hM : |M| ≤ K) :
    |N / D - M / r| ≤ (E * r + K * κ) / (r / 2 * r) / a := by
  have hD0 : 0 < D := by linarith
  have hE : 0 ≤ E / a := (abs_nonneg _).trans hNM
  have hκ : 0 ≤ κ / a := (abs_nonneg _).trans hDr
  have hK : 0 ≤ K := (abs_nonneg _).trans hM
  rw [show N / D - M / r = ((N - M) * r - M * (D - r)) / (D * r) by field_simp; ring,
    abs_div, abs_of_pos (mul_pos hD0 hr)]
  have hnum : |(N - M) * r - M * (D - r)| ≤ E / a * r + K * (κ / a) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_right hNM hr.le
    · rw [abs_mul]; exact mul_le_mul hM hDr (abs_nonneg _) hK
  calc |(N - M) * r - M * (D - r)| / (D * r) ≤ (E / a * r + K * (κ / a)) / (r / 2 * r) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_right hD hr.le)
    _ = (E * r + K * κ) / (r / 2 * r) / a := by field_simp

/-- **DLMF 8.11.10**: with `x = a + (2a)^{1/2} y`, as `a → +∞`,
`P(a + 1, x) = ½ erfc(−y) − ⅓ (2/(πa))^{1/2} (1 + y²) e^{−y²} + O(a^{−1})`, uniformly for bounded
real `y` (`|y| ≤ Y`). -/
theorem dlmf_8_11_10 (Y : ℝ) :
    ∃ C A₀ : ℝ, ∀ a : ℝ, A₀ ≤ a → ∀ y : ℝ, |y| ≤ Y →
      |incGammaLowerR (a + 1) (a + Real.sqrt (2 * a) * y) / Real.Gamma (a + 1) -
        (1 / 2 * BZ.erfc (-y) -
          1 / 3 * Real.sqrt (2 / (π * a)) * (1 + y ^ 2) * Real.exp (-y ^ 2))| ≤ C / a := by
  obtain ⟨KD, AD, hAD, hD⟩ := laplace_full_bound
  set K₂ := ∫ w, tailBound w with hK₂def
  have hK₂ : 0 ≤ K₂ := integral_nonneg tailBound_nonneg
  have hK₁ : 0 ≤ shiftK := integral_nonneg shiftBound_nonneg
  set c := laplaceP (3 / 4) with hc
  have hc0 : 0 < c := laplaceP_pos (by norm_num) (by norm_num)
  have e1 : ∀ᶠ a : ℝ in atTop, a ^ (3 / 2 : ℝ) * Real.exp (-c * a) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) c hc0).eventually (ge_mem_nhds one_pos)
  have e2 : ∀ᶠ a : ℝ in atTop, a ^ (1 : ℝ) * Real.exp (-(1 / 64) * a) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 64) (by norm_num)).eventually
      (ge_mem_nhds one_pos)
  obtain ⟨A1, hA1⟩ := eventually_atTop.1 (e1.and e2)
  set KD' := max KD 0 with hKD'
  set r := Real.sqrt (2 * π) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  refine ⟨((1 + shiftK + K₂) * r + K₂ * KD') / (r / 2 * r),
    max (max A1 AD) (max (32 * Y ^ 2 + 1) (4 * KD' / r + 1)), fun a ha y hy => ?_⟩
  have haA1 : A1 ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have haAD : AD ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have haY : 32 * Y ^ 2 + 1 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have haK : 4 * KD' / r + 1 ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have ha1 : 1 ≤ a := hAD.trans haAD
  have ha0 : 0 < a := by linarith
  obtain ⟨hT1a, hT2a⟩ := hA1 a haA1
  -- `s = √a`, `b = √2 y`
  set s := Real.sqrt a with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have hsa : s ^ 2 = a := Real.sq_sqrt ha0.le
  set b := Real.sqrt 2 * y with hb
  have hb4 : |b| ≤ s / 4 := by
    have h2 : |b| ^ 2 ≤ (s / 4) ^ 2 := by
      rw [sq_abs, hb, mul_pow, Real.sq_sqrt (by norm_num), div_pow, hsa]
      have : y ^ 2 ≤ Y ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h2
  have hxa : Real.sqrt (2 * a) * y = s * b := by
    rw [Real.sqrt_mul (by norm_num), hs, hb]; ring
  set x := a + Real.sqrt (2 * a) * y with hx
  have hx0 : 0 ≤ x := by
    rw [hx, hxa]
    have : -(s / 4) ≤ b := (abs_le.1 hb4).1
    nlinarith
  have hxa' : x / a = 1 + b / s := by
    rw [hx, hxa, ← hsa]; field_simp
  -- `P = N/D`
  set N := ∫ w in (-s)..b, Real.exp (-(a * laplaceP (1 + w / s))) with hN
  set D := s * ∫ τ in Ioi (0 : ℝ), Real.exp (-(a * laplaceP τ)) with hDdef
  have hNJ : N = s * ∫ τ in (0 : ℝ)..(1 + b / s), Real.exp (-(a * laplaceP τ)) :=
    integral_shift ha0 b
  have hP : incGammaLowerR (a + 1) x / Real.Gamma (a + 1) = N / D := by
    rw [incGammaP_self_eq ha0 hx0, hxa', hNJ, hDdef, mul_div_mul_left _ _ hs0.ne']
  -- the denominator
  have hDr : |D - r| ≤ KD' / a :=
    (hD a haAD).trans (div_le_div_of_nonneg_right (le_max_left _ _) ha0.le)
  have hDpos : r / 2 ≤ D := by
    have h1 : KD' / a ≤ r / 4 := by
      rw [div_le_iff₀ ha0]
      have : 4 * KD' / r ≤ a := by linarith
      rw [div_le_iff₀ hr0] at this
      linarith
    have := (abs_le.1 hDr).1
    linarith
  -- the numerator against the model
  set M := ∫ w in Iic b, shiftModel a w with hM
  have hb' : -(s / 4) ≤ b := (abs_le.1 hb4).1
  have hb'' : b ≤ s / 4 := (abs_le.1 hb4).2
  have hNsplit : N = (∫ w in (-s)..(-(s / 4)), Real.exp (-(a * laplaceP (1 + w / s)))) +
      ∫ w in (-(s / 4))..b, Real.exp (-(a * laplaceP (1 + w / s))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shift ha0 le_rfl (by linarith))
      (intervalIntegrable_shift ha0 (by linarith) (by linarith))).symm
  have hMsplit : M = (∫ w in Iic (-(s / 4)), shiftModel a w) + ∫ w in (-(s / 4))..b, shiftModel a w := by
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrable_shiftModel a).integrableOn
      (integrable_shiftModel a).integrableOn]
    ring
  have hT1 : |∫ w in (-s)..(-(s / 4)), Real.exp (-(a * laplaceP (1 + w / s)))| ≤ 1 / a := by
    refine (left_tail_bound ha1).trans ?_
    rw [le_div_iff₀ ha0]
    have h32 : a ^ (3 / 2 : ℝ) = s * a := by
      rw [hs, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.rpow_add_one ha0.ne']
    rw [show -c * a = -(a * c) by ring, h32] at hT1a
    linarith
  have hT2 : |∫ w in Iic (-(s / 4)), shiftModel a w| ≤ K₂ / a := by
    refine (model_tail_bound ha1).trans ?_
    rw [le_div_iff₀ ha0]
    rw [Real.rpow_one, show -(1 / 64) * a = -(a / 64) by ring] at hT2a
    have := Real.exp_pos (-(a / 64))
    nlinarith
  have hC := central_bound ha1 hb' (le_refl _) hb''
  have hNM : |N - M| ≤ (1 + shiftK + K₂) / a := by
    rw [hNsplit, hMsplit]
    calc |(∫ w in (-s)..(-(s / 4)), Real.exp (-(a * laplaceP (1 + w / s)))) +
          (∫ w in (-(s / 4))..b, Real.exp (-(a * laplaceP (1 + w / s)))) -
          ((∫ w in Iic (-(s / 4)), shiftModel a w) + ∫ w in (-(s / 4))..b, shiftModel a w)|
        ≤ |∫ w in (-s)..(-(s / 4)), Real.exp (-(a * laplaceP (1 + w / s)))| +
          |∫ w in Iic (-(s / 4)), shiftModel a w| +
          |(∫ w in (-(s / 4))..b, Real.exp (-(a * laplaceP (1 + w / s)))) -
            ∫ w in (-(s / 4))..b, shiftModel a w| := by
          have := abs_add_three
            (∫ w in (-s)..(-(s / 4)), Real.exp (-(a * laplaceP (1 + w / s))))
            (-(∫ w in Iic (-(s / 4)), shiftModel a w))
            ((∫ w in (-(s / 4))..b, Real.exp (-(a * laplaceP (1 + w / s)))) -
              ∫ w in (-(s / 4))..b, shiftModel a w)
          rw [abs_neg] at this
          exact le_of_eq_of_le (by congr 1; ring) this
      _ ≤ 1 / a + K₂ / a + shiftK / a := add_le_add (add_le_add hT1 hT2) hC
      _ = (1 + shiftK + K₂) / a := by ring
  -- the target is `M/√(2π)`
  have hMval := integral_Iic_model a b
  have hT : 1 / 2 * BZ.erfc (-y) -
      1 / 3 * Real.sqrt (2 / (π * a)) * (1 + y ^ 2) * Real.exp (-y ^ 2) = M / r := by
    rw [hM, hMval, hb]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2' : Real.sqrt 2 ≠ 0 := by positivity
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [show -(Real.sqrt 2 * y) / √2 = -y by field_simp, mul_pow, h2,
      show 2 * y ^ 2 / 2 = y ^ 2 by ring, hr, Real.sqrt_mul (by norm_num),
      Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le, ← hs]
    field_simp
    ring_nf
    rw [h2]
    ring
  rw [hP, hT]
  exact abs_div_sub_div_le hr0 ha0 hNM hDr hDpos (abs_integral_model_le ha1 b)

end Azurite.DLMF
