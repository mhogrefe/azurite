/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section16

@[expose] public section

/-!
# §7.17(i): the inverse error functions

The real error function (`BZ.erf`, which is `erf` on the real axis by `erf_ofReal`) is
continuous and strictly increasing, with limits `∓1` at `∓∞`. It is therefore an order
isomorphism `ℝ ≃o (−1, 1)` (`erfOrderIso`). This file defines:
* **7.17.1** `inverf x` for `x ∈ (−1, 1)` (`0` outside), with `erf(inverf x) = x` and
  `inverf(erf y) = y`;
* `inverfc x = inverf (1 − x)` for `x ∈ (0, 2)`, with `erfc(inverfc x) = x` and
  `inverfc(erfc y) = y`.

It also proves that `inverf` is odd, strictly increasing and continuous on `(−1, 1)`, with
`inverf′(x) = (√π/2) e^{inverf(x)²}`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem hasDerivAt_BZerf (y : ℝ) :
    HasDerivAt BZ.erf (2 / √π * Real.exp (-y ^ 2)) y := by
  have hc : Continuous fun u : ℝ => Real.exp (-u ^ 2) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have e : BZ.erf = fun y => 2 / √π * ∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2) :=
    funext BZ.erf_eq_integral
  rw [e]
  exact h.const_mul _

theorem BZerf_strictMono : StrictMono BZ.erf :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_BZerf y).deriv]
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity

theorem BZerfc_nonneg (y : ℝ) : 0 ≤ BZ.erfc y := by
  unfold BZ.erfc BZ.gaussTail
  have := Real.sqrt_pos.2 Real.pi_pos
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u _ => ?_)
  rw [mul_zero, pow_zero, div_one]; exact (Real.exp_pos _).le

theorem BZerf_le_one (y : ℝ) : BZ.erf y ≤ 1 := by
  unfold BZ.erf; linarith [BZerfc_nonneg y]

theorem BZerf_lt_one (y : ℝ) : BZ.erf y < 1 :=
  (BZerf_strictMono (lt_add_one y)).trans_le (BZerf_le_one _)

theorem neg_one_lt_BZerf (y : ℝ) : -1 < BZ.erf y := by
  have := BZerf_lt_one (-y); rw [BZ.erf_neg] at this; linarith

theorem tendsto_BZerf_atTop : Tendsto BZ.erf atTop (𝓝 1) := by
  have h0 : Tendsto BZ.erfc atTop (𝓝 0) := by
    have hπ := Real.sqrt_pos.2 Real.pi_pos
    have hb : Tendsto (fun x : ℝ => Real.exp (-x ^ 2) / (x * √π)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop two_ne_zero))
      have h2 : Tendsto (fun x : ℝ => x * √π) atTop atTop := tendsto_id.atTop_mul_const hπ
      have := h1.mul (tendsto_inv_atTop_zero.comp h2)
      simpa [div_eq_mul_inv] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall BZerfc_nonneg) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using BZ.erfc_le_leading hx
  have : BZ.erf = fun x => 1 - BZ.erfc x := funext fun x => rfl
  rw [this]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

theorem tendsto_BZerf_atBot : Tendsto BZ.erf atBot (𝓝 (-1)) := by
  have h := tendsto_BZerf_atTop.comp tendsto_neg_atBot_atTop
  have e : BZ.erf ∘ Neg.neg = fun y => -BZ.erf y := funext fun y => by simp [BZ.erf_neg]
  rw [e] at h
  simpa using h.neg

theorem BZerf_mem (y : ℝ) : BZ.erf y ∈ Ioo (-1 : ℝ) 1 := ⟨neg_one_lt_BZerf y, BZerf_lt_one y⟩

theorem BZerf_surj {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ∃ y, BZ.erf y = x := by
  obtain ⟨a, ha⟩ := (tendsto_BZerf_atBot.eventually (gt_mem_nhds hx.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_BZerf_atTop.eventually (lt_mem_nhds hx.2)).exists
  have hcont : Continuous BZ.erf :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_BZerf y).continuousAt
  have hab : a ≤ b := (BZerf_strictMono.lt_iff_lt.1 (ha.trans hb)).le
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨y, hy⟩

/-- The real error function as an order isomorphism `ℝ ≃o (−1, 1)`. -/
noncomputable def erfOrderIso : ℝ ≃o Ioo (-1 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective (fun y => ⟨BZ.erf y, BZerf_mem y⟩)
    (fun _ _ h => BZerf_strictMono h)
    (fun x => by
      obtain ⟨y, hy⟩ := BZerf_surj x.2
      exact ⟨y, Subtype.ext hy⟩)

/-- **DLMF 7.17.1**: the inverse error function, `y = inverf x ⟺ x = erf y` (`|x| < 1`;
`inverf x = 0` otherwise). -/
noncomputable def inverf (x : ℝ) : ℝ :=
  if h : x ∈ Ioo (-1 : ℝ) 1 then erfOrderIso.symm ⟨x, h⟩ else 0

/-- **DLMF 7.17.1**: the inverse complementary error function, `y = inverfc x ⟺ x = erfc y`
(`0 < x < 2`). -/
noncomputable def inverfc (x : ℝ) : ℝ := inverf (1 - x)

theorem BZerf_inverf {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : BZ.erf (inverf x) = x := by
  simp only [inverf, hx, ↓reduceDIte]
  exact congrArg Subtype.val (erfOrderIso.apply_symm_apply ⟨x, hx⟩)

theorem inverf_BZerf (y : ℝ) : inverf (BZ.erf y) = y := by
  simp only [inverf, BZerf_mem y, ↓reduceDIte]
  exact erfOrderIso.symm_apply_apply y

theorem inverf_eq_iff {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : inverf x = y ↔ BZ.erf y = x :=
  ⟨fun h => h ▸ BZerf_inverf hx, fun h => h ▸ inverf_BZerf y⟩

/-- **DLMF 7.17.1** (`erf`): `erf(inverf x) = x` for `|x| < 1`, `inverf(erf y) = y` for real `y`. -/
theorem dlmf_7_17_1_inverf :
    (∀ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → erf (inverf x) = x) ∧
      ∀ y : ℝ, inverf (erf y).re = y := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [erf_ofReal, BZerf_inverf hx]
  · rw [erf_ofReal, ofReal_re, inverf_BZerf]

theorem BZerfc_inverfc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) : BZ.erfc (inverfc x) = x := by
  have h : 1 - x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have := BZerf_inverf h
  unfold BZ.erf at this
  unfold inverfc
  linarith

theorem inverfc_BZerfc (y : ℝ) : inverfc (BZ.erfc y) = y := by
  unfold inverfc
  have : 1 - BZ.erfc y = BZ.erf y := rfl
  rw [this, inverf_BZerf]

/-- **DLMF 7.17.1** (`erfc`): `erfc(inverfc x) = x` for `0 < x < 2`, `inverfc(erfc y) = y`. -/
theorem dlmf_7_17_1_inverfc :
    (∀ x : ℝ, x ∈ Ioo (0 : ℝ) 2 → erfc (inverfc x) = x) ∧
      ∀ y : ℝ, inverfc (erfc y).re = y := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [erfc_ofReal, BZerfc_inverfc hx]
  · rw [erfc_ofReal, ofReal_re, inverfc_BZerfc]

theorem inverf_zero : inverf 0 = 0 := by
  rw [inverf_eq_iff ⟨by norm_num, by norm_num⟩, BZ.erf_zero]

theorem inverf_neg (x : ℝ) : inverf (-x) = -inverf x := by
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have hx' : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [inverf_eq_iff hx', BZ.erf_neg, BZerf_inverf hx]
  · have hx' : -x ∉ Ioo (-1 : ℝ) 1 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [inverf, hx, hx']

theorem inverf_strictMonoOn : StrictMonoOn inverf (Ioo (-1 : ℝ) 1) := by
  intro a ha b hb hab
  rw [← BZerf_strictMono.lt_iff_lt, BZerf_inverf ha, BZerf_inverf hb]
  exact hab

theorem inverf_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ inverf x := by
  rw [← inverf_zero]
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
  · exact (inverf_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], hx.2⟩ h).le

theorem continuousOn_inverf : ContinuousOn inverf (Ioo (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (Ioo (-1 : ℝ) 1).domRestrict inverf = fun x => (erfOrderIso.symm x : ℝ) := by
    funext x
    simp only [Set.domRestrict_apply, inverf, x.2, ↓reduceDIte]
  rw [e]
  exact erfOrderIso.symm.continuous

/-- `inverf′(x) = (√π/2) e^{inverf(x)²}` for `|x| < 1`. -/
theorem hasDerivAt_inverf {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt inverf (√π / 2 * Real.exp (inverf x ^ 2)) x := by
  have hc : ContinuousAt inverf x :=
    continuousOn_inverf.continuousAt (isOpen_Ioo.mem_nhds hx)
  have h := (hasDerivAt_BZerf (inverf x)).of_local_left_inverse hc
    (by have := Real.sqrt_pos.2 Real.pi_pos; positivity)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => BZerf_inverf hy)
  convert h using 1
  have := Real.sqrt_pos.2 Real.pi_pos
  rw [mul_inv, inv_div, ← Real.exp_neg, neg_neg]

end Azurite.DLMF
