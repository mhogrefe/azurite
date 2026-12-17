/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Stieltjes

@[expose] public section

/-!
# A Sokhotski–Plemelj limit on `(0, ∞)`

For `f` integrable on `(0, ∞)` and `D` increasing with a simple zero at `x`, Lipschitz-regular near
`x` (`|f(t) − k D′(t)| ≤ L|t − x|`, `k = f(x)/D′(x)`), the principal value
`⨍₀^∞ f/D = lim_{ε→0+} (∫₀^{x−ε} + ∫_{x+ε}^∞) f/D` exists, and as `η → 0` in the cone
`|ℜη| ≤ ℑη`, `∫₀^∞ f/(D + η) → ⨍₀^∞ f/D − kπi`. The window `[x − a, x + a]` is split as
`f = (f − kD′) + kD′`; the first part is bounded by `2L/m` (`|D(t)| ≥ m|t − x|`), and
`∫ D′/(D + η) = log(D + η)` is explicit.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- In the cone `|ℜη| ≤ ℑη`, `|D + η| ≥ |D|/2` for real `D`. -/
theorem norm_ofReal_add_ge {η : ℂ} (hη : |η.re| ≤ η.im) (D : ℝ) : |D| / 2 ≤ ‖(D : ℂ) + η‖ := by
  have him : η.im ≤ ‖(D : ℂ) + η‖ := by
    have := abs_im_le_norm ((D : ℂ) + η); simp at this; linarith [le_abs_self η.im]
  have hre : |D + η.re| ≤ ‖(D : ℂ) + η‖ := by
    have := abs_re_le_norm ((D : ℂ) + η); simpa using this
  rcases le_or_gt (2 * |η.re|) |D| with h | h
  · have : |D| / 2 ≤ |D + η.re| := by
      have := abs_sub_abs_le_abs_sub D (-η.re); rw [abs_neg, sub_neg_eq_add] at this; linarith
    linarith
  · linarith

theorem plemelj_ofReal_add_ne_zero {η : ℂ} (hη : 0 < η.im) (D : ℝ) : (D : ℂ) + η ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

theorem plemelj_ofReal_add_mem_slitPlane {η : ℂ} (hη : 0 < η.im) (D : ℝ) : (D : ℂ) + η ∈ slitPlane :=
  Or.inr (by simp; linarith)

/-- The cone `|ℜη| ≤ ℑη`, `ℑη > 0`. -/
def plemeljCone : Set ℂ := {η | 0 < η.im ∧ |η.re| ≤ η.im}

section Generic

variable {f D D' : ℝ → ℝ} {x a k L m : ℝ}
  (hx : 0 < x) (ha : 0 < a) (hax : a < x)
  (hfi : IntegrableOn f (Ioi 0)) (hfc : ContinuousOn f (Ioi 0))
  (hDc : ContinuousOn D (Ioi 0)) (hDmono : StrictMonoOn D (Ioi 0)) (hDx : D x = 0)
  (hDd : ∀ t ∈ Icc (x - a) (x + a), HasDerivAt D (D' t) t)
  (hD'c : ContinuousOn D' (Icc (x - a) (x + a)))
  (hm : 0 < m) (hDm : ∀ t ∈ Icc (x - a) (x + a), m * |t - x| ≤ |D t|)
  (hg : ∀ t ∈ Icc (x - a) (x + a), |f t - k * D' t| ≤ L * |t - x|)
  (hD'x : 0 < D' x)

include hx ha hax hDmono hDx in
theorem plemelj_D_left_neg : D (x - a) < 0 := by
  have := hDmono (show x - a ∈ Ioi 0 from by simp; linarith) (show x ∈ Ioi 0 from hx)
    (by linarith)
  linarith

include hx ha hDmono hDx in
theorem plemelj_D_right_pos : 0 < D (x + a) := by
  have := hDmono (show x ∈ Ioi 0 from hx) (show x + a ∈ Ioi 0 from by simp; linarith)
    (by linarith)
  linarith

include hx ha hax hDmono hDx in
/-- Outside the window, `|D| ≥ d = min(−D(x − a), D(x + a))`. -/
theorem plemelj_abs_D_ge {t : ℝ} (ht : 0 < t) (hout : t ≤ x - a ∨ x + a ≤ t) :
    min (-D (x - a)) (D (x + a)) ≤ |D t| := by
  rcases hout with h | h
  · have hD : D t ≤ D (x - a) := hDmono.monotoneOn ht (show x - a ∈ Ioi 0 by simp; linarith) h
    have := plemelj_D_left_neg hx ha hax hDmono hDx
    rw [abs_of_neg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have hD : D (x + a) ≤ D t := hDmono.monotoneOn (show x + a ∈ Ioi 0 by simp; linarith) ht h
    have := plemelj_D_right_pos hx ha hDmono hDx
    rw [abs_of_pos (by linarith)]
    exact (min_le_right _ _).trans hD

/-- The value of the principal value. -/
noncomputable def plemeljP (f D D' : ℝ → ℝ) (x a k : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(x - a), f t / D t) + (∫ t in (x - a)..(x + a), (f t - k * D' t) / D t) +
    k * (Real.log (D (x + a)) - Real.log (-D (x - a))) + ∫ t in Ioi (x + a), f t / D t

include hx ha hax hfi hfc hDc hDmono hDx in
theorem plemelj_integrableOn_left :
    IntegrableOn (fun t => f t / D t) (Ioc 0 (x - a)) := by
  set d := min (-D (x - a)) (D (x + a))
  have hd : 0 < d := lt_min (by linarith [plemelj_D_left_neg hx ha hax hDmono hDx])
    (plemelj_D_right_pos hx ha hDmono hDx)
  refine ((hfi.mono_set Ioc_subset_Ioi_self).norm.div_const d).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (hfc.mono Ioc_subset_Ioi_self).div (hDc.mono Ioc_subset_Ioi_self) fun t ht => ?_
    have := plemelj_abs_D_ge hx ha hax hDmono hDx ht.1 (Or.inl ht.2)
    intro h; rw [h, abs_zero] at this; linarith
  · have hb := plemelj_abs_D_ge hx ha hax hDmono hDx ht.1 (Or.inl ht.2)
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hd hb

include hx ha hax hfi hfc hDc hDmono hDx in
theorem plemelj_integrableOn_right :
    IntegrableOn (fun t => f t / D t) (Ioi (x + a)) := by
  set d := min (-D (x - a)) (D (x + a))
  have hd : 0 < d := lt_min (by linarith [plemelj_D_left_neg hx ha hax hDmono hDx])
    (plemelj_D_right_pos hx ha hDmono hDx)
  have hsub : Ioi (x + a) ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  refine ((hfi.mono_set hsub).norm.div_const d).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : x + a < t) => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (hfc.mono hsub).div (hDc.mono hsub) fun t (ht : x + a < t) => ?_
    have := plemelj_abs_D_ge hx ha hax hDmono hDx (t := t) (by linarith) (Or.inr ht.le)
    intro h; rw [h, abs_zero] at this; linarith
  · have hb := plemelj_abs_D_ge hx ha hax hDmono hDx (t := t) (by linarith) (Or.inr ht.le)
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hd hb

include ha hm hDm hg in
theorem plemelj_window_bound {t : ℝ} (ht : t ∈ Icc (x - a) (x + a)) :
    |(f t - k * D' t) / D t| ≤ L / m := by
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (hg (x + a) ⟨by linarith, le_rfl⟩)
    rw [show x + a - x = a by ring, abs_of_pos ha] at this
    by_contra h; push Not at h; nlinarith
  rcases eq_or_ne t x with rfl | htx
  · have := hg t ht; simp only [sub_self, abs_zero, mul_zero] at this
    have h0 : f t - k * D' t = 0 := abs_nonpos_iff.1 this
    rw [h0, zero_div, abs_zero]; positivity
  have h1 : 0 < |t - x| := abs_pos.2 (sub_ne_zero.2 htx)
  have hD := hDm t ht
  have hD0 : 0 < |D t| := lt_of_lt_of_le (by positivity) hD
  rw [abs_div, div_le_div_iff₀ hD0 hm]
  calc |f t - k * D' t| * m ≤ L * |t - x| * m := by gcongr; exact hg t ht
    _ = L * (m * |t - x|) := by ring
    _ ≤ L * |D t| := by gcongr

include hfc hDc hD'c hax in
theorem plemelj_window_aesm :
    AEStronglyMeasurable (fun t => (f t - k * D' t) / D t) (volume.restrict (Icc (x - a) (x + a))) := by
  have hsub : Icc (x - a) (x + a) ⊆ Ioi 0 := fun t ht => by simp; linarith [ht.1]
  have h1 := (hfc.mono hsub).aemeasurable (μ := volume) measurableSet_Icc
  have h2 := hD'c.aemeasurable (μ := volume) measurableSet_Icc
  have h3 := (hDc.mono hsub).aemeasurable (μ := volume) measurableSet_Icc
  exact ((h1.sub (h2.const_mul k)).div h3).aestronglyMeasurable

include ha hax hfc hDc hD'c hm hDm hg in
theorem plemelj_window_integrable :
    IntervalIntegrable (fun t => (f t - k * D' t) / D t) volume (x - a) (x + a) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  refine (integrableOn_const (C := L / m) (by simp)).mono' (plemelj_window_aesm hax hfc hDc hD'c)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_))
  rw [Real.norm_eq_abs]; exact plemelj_window_bound ha hm hDm hg ht

include hDd hD'c in
theorem plemelj_intervalIntegrable_D'_div {b c : ℝ} (hbc : b ≤ c)
    (hsub : Icc b c ⊆ Icc (x - a) (x + a)) (hne : ∀ t ∈ Icc b c, D t ≠ 0) :
    IntervalIntegrable (fun t => D' t / D t) volume b c := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hbc]
  refine (hD'c.mono hsub).div (fun t ht => (hDd t (hsub ht)).continuousAt.continuousWithinAt) hne

include hfc hDc in
theorem plemelj_intervalIntegrable_f_div {b c : ℝ} (hbc : b ≤ c) (hb : 0 < b)
    (hne : ∀ t ∈ Icc b c, D t ≠ 0) :
    IntervalIntegrable (fun t => f t / D t) volume b c := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hbc]
  have hsub : Icc b c ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hb ht.1
  exact (hfc.mono hsub).div (hDc.mono hsub) hne

include hx hDmono hDx in
theorem plemelj_D_neg_of_lt {t : ℝ} (ht0 : 0 < t) (ht : t < x) : D t < 0 := by
  have := hDmono (show t ∈ Ioi 0 from ht0) (show x ∈ Ioi 0 from hx) ht; linarith

include hx hDmono hDx in
theorem plemelj_D_pos_of_gt {t : ℝ} (ht : x < t) : 0 < D t := by
  have := hDmono (show x ∈ Ioi 0 from hx) (show t ∈ Ioi 0 from lt_trans hx ht) ht; linarith

include hDd in
theorem plemelj_hasDerivAt_log_neg {t : ℝ} (ht : t ∈ Icc (x - a) (x + a)) (hD : D t < 0) :
    HasDerivAt (fun t => Real.log (-D t)) (D' t / D t) t := by
  have := ((hDd t ht).neg).log (by simp only [Pi.neg_apply]; linarith)
  refine this.congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [neg_div_neg_eq]

include hDd in
theorem plemelj_hasDerivAt_log_pos {t : ℝ} (ht : t ∈ Icc (x - a) (x + a)) (hD : 0 < D t) :
    HasDerivAt (fun t => Real.log (D t)) (D' t / D t) t :=
  (hDd t ht).log hD.ne'

include hx ha hDmono hDd hD'x hDx in
theorem plemelj_tendsto_log_ratio :
    Tendsto (fun ε => Real.log (-D (x - ε)) - Real.log (D (x + ε))) (𝓝[>] 0) (𝓝 0) := by
  have hs := (hDd x ⟨by linarith [ha], by linarith [ha]⟩).tendsto_slope_zero
  have hR : Tendsto (fun ε : ℝ => D (x + ε) / ε) (𝓝[>] 0) (𝓝 (D' x)) := by
    refine (hs.mono_left (nhdsWithin_mono _ fun e (he : e ∈ Ioi (0 : ℝ)) =>
      (ne_of_gt he.out : e ≠ 0))).congr' ?_
    filter_upwards with e
    simp [hDx, smul_eq_mul, div_eq_inv_mul]
  have hL : Tendsto (fun ε : ℝ => -D (x - ε) / ε) (𝓝[>] 0) (𝓝 (D' x)) := by
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
        simp only [mem_compl_iff, mem_singleton_iff, neg_eq_zero]; exact ne_of_gt he
    refine (hs.comp hneg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    simp only [Function.comp, hDx, sub_zero, smul_eq_mul, ← sub_eq_add_neg]
    field_simp
  have hc := (Real.continuousAt_log hD'x.ne').tendsto
  have := ((hc.comp hL).sub (hc.comp hR))
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with e he
  simp only [Function.comp]
  have h1 : D (x - e) < 0 := plemelj_D_neg_of_lt hx hDmono hDx (by linarith [he.2]) (by
    linarith [he.1])
  have h2 : 0 < D (x + e) := plemelj_D_pos_of_gt hx hDmono hDx (by linarith [he.1])
  rw [Real.log_div (by linarith) he.1.ne', Real.log_div h2.ne' he.1.ne']
  ring

include hx ha hax hfi hfc hDc hDmono hDx hDd hD'c hm hDm hg in
theorem plemelj_pv_eq {ε : ℝ} (hε : ε ∈ Ioo 0 a) :
    (∫ t in (0 : ℝ)..(x - ε), f t / D t) + ∫ t in Ioi (x + ε), f t / D t =
      plemeljP f D D' x a k - (∫ t in (x - ε)..(x + ε), (f t - k * D' t) / D t) +
        k * (Real.log (-D (x - ε)) - Real.log (D (x + ε))) := by
  obtain ⟨hε0, hεa⟩ := hε
  set G : ℝ → ℝ := fun t => (f t - k * D' t) / D t with hGdef
  have hGi := plemelj_window_integrable ha hax hfc hDc hD'c hm hDm hg
  have hGsub : ∀ b c : ℝ, b ∈ Icc (x - a) (x + a) → c ∈ Icc (x - a) (x + a) →
      IntervalIntegrable G volume b c := fun b c hb hc =>
    hGi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact hb)
      (by rw [uIcc_of_le (by linarith)]; exact hc))
  have hneL : ∀ t ∈ Icc (x - a) (x - ε), D t ≠ 0 := fun t ht =>
    (plemelj_D_neg_of_lt hx hDmono hDx (by linarith [ht.1]) (by linarith [ht.2])).ne
  have hneR : ∀ t ∈ Icc (x + ε) (x + a), D t ≠ 0 := fun t ht =>
    (plemelj_D_pos_of_gt hx hDmono hDx (by linarith [ht.1])).ne'
  have hsubL : Icc (x - a) (x - ε) ⊆ Icc (x - a) (x + a) := Icc_subset_Icc le_rfl (by linarith)
  have hsubR : Icc (x + ε) (x + a) ⊆ Icc (x - a) (x + a) := Icc_subset_Icc (by linarith) le_rfl
  -- splitting the outer integrals
  have h01 : IntervalIntegrable (fun t => f t / D t) volume 0 (x - a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (plemelj_integrableOn_left hx ha hax hfi hfc hDc hDmono hDx)
  have h12 := plemelj_intervalIntegrable_f_div hfc hDc (by linarith : x - a ≤ x - ε)
    (by linarith) hneL
  have h23 := plemelj_intervalIntegrable_f_div hfc hDc (by linarith : x + ε ≤ x + a)
    (by linarith) hneR
  have h3 := plemelj_integrableOn_right hx ha hax hfi hfc hDc hDmono hDx
  rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12,
    ← intervalIntegral.integral_interval_add_Ioi' h23 h3]
  -- the window pieces
  have hL : ∫ t in (x - a)..(x - ε), f t / D t = (∫ t in (x - a)..(x - ε), G t) +
      k * (Real.log (-D (x - ε)) - Real.log (-D (x - a))) := by
    have hD'i := plemelj_intervalIntegrable_D'_div hDd hD'c (by linarith) hsubL hneL
    have hlog : ∫ t in (x - a)..(x - ε), D' t / D t = Real.log (-D (x - ε)) - Real.log (-D (x - a)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact plemelj_hasDerivAt_log_neg hDd (hsubL ht)
          (plemelj_D_neg_of_lt hx hDmono hDx (by linarith [ht.1]) (by linarith [ht.2]))) hD'i
    rw [← hlog, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hGsub _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩) (hD'i.const_mul k)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have := hneL t ht
    simp only [hGdef]; field_simp; ring
  have hR : ∫ t in (x + ε)..(x + a), f t / D t = (∫ t in (x + ε)..(x + a), G t) +
      k * (Real.log (D (x + a)) - Real.log (D (x + ε))) := by
    have hD'i := plemelj_intervalIntegrable_D'_div hDd hD'c (by linarith) hsubR hneR
    have hlog : ∫ t in (x + ε)..(x + a), D' t / D t = Real.log (D (x + a)) - Real.log (D (x + ε)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact plemelj_hasDerivAt_log_pos hDd (hsubR ht)
          (plemelj_D_pos_of_gt hx hDmono hDx (by linarith [ht.1]))) hD'i
    rw [← hlog, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hGsub _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩) (hD'i.const_mul k)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have := hneR t ht
    simp only [hGdef]; field_simp; ring
  have hsplit : ∫ t in (x - a)..(x + a), G t = (∫ t in (x - a)..(x - ε), G t) +
      (∫ t in (x - ε)..(x + ε), G t) + ∫ t in (x + ε)..(x + a), G t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hGsub _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
        (hGsub _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩),
      intervalIntegral.integral_add_adjacent_intervals
        (hGsub _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
        (hGsub _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)]
  rw [hL, hR, plemeljP]
  simp only [hGdef] at hsplit ⊢
  linarith

include hx ha hax hfi hfc hDc hDmono hDx hDd hD'c hm hDm hg hD'x in
/-- **The principal value exists**: `(∫₀^{x−ε} + ∫_{x+ε}^∞) f/D → plemeljP`. -/
theorem plemelj_pv :
    Tendsto (fun ε => (∫ t in (0 : ℝ)..(x - ε), f t / D t) + ∫ t in Ioi (x + ε), f t / D t)
      (𝓝[>] 0) (𝓝 (plemeljP f D D' x a k)) := by
  have hlog := plemelj_tendsto_log_ratio hx ha hDmono hDx hDd hD'x
  have hG : Tendsto (fun ε => ∫ t in (x - ε)..(x + ε), (f t - k * D' t) / D t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖∫ t in (x - ε)..(x + ε), (f t - k * D' t) / D t‖ ≤
        L / m * (2 * ε) := by
      filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - ε) (b := x + ε)
        (C := L / m) (f := fun t => (f t - k * D' t) / D t) fun t ht => by
          rw [uIoc_of_le (by linarith [hε.1])] at ht
          rw [Real.norm_eq_abs]
          exact plemelj_window_bound ha hm hDm hg ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
      rw [show x + ε - (x - ε) = 2 * ε by ring, abs_of_pos (by linarith [hε.1])] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
    have := ((continuous_const.mul (continuous_const.mul continuous_id)).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (f := fun ε : ℝ => L / m * (2 * ε))
    simpa using this
  have := (tendsto_const_nhds (x := plemeljP f D D' x a k)).sub hG |>.add (hlog.const_mul k)
  rw [sub_zero, mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
  exact (plemelj_pv_eq hx ha hax hfi hfc hDc hDmono hDx hDd hD'c hm hDm hg hε).symm

/-! #### The boundary values `∫ f/(D + η)` -/

theorem plemeljCone_im_pos {η : ℂ} (hη : η ∈ plemeljCone) : 0 < η.im := hη.1

include hfi hfc hDc in
theorem plemelj_integrableOn_eta {η : ℂ} (hη : 0 < η.im) :
    IntegrableOn (fun t => (f t : ℂ) / ((D t : ℂ) + η)) (Ioi 0) := by
  refine (hfi.norm.div_const η.im).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuous_ofReal.comp_continuousOn hfc).div
      ((continuous_ofReal.comp_continuousOn hDc).add continuousOn_const)
      fun t _ => plemelj_ofReal_add_ne_zero hη (D t)
  · rw [norm_div, Complex.norm_real]
    refine div_le_div_of_nonneg_left (norm_nonneg _) hη ?_
    have := abs_im_le_norm ((D t : ℂ) + η); simp at this; linarith [le_abs_self η.im]

theorem plemelj_tendsto_div {c d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun η : ℂ => (c : ℂ) / ((d : ℂ) + η)) (𝓝[plemeljCone] 0) (𝓝 ((c / d : ℝ) : ℂ)) := by
  have h : ContinuousAt (fun η : ℂ => (c : ℂ) / ((d : ℂ) + η)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hd)
  have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := plemeljCone))
  simpa using this

include hx ha hax hfi hfc hDc hDmono hDx in
theorem plemelj_tendsto_left :
    Tendsto (fun η : ℂ => ∫ t in (0 : ℝ)..(x - a), (f t : ℂ) / ((D t : ℂ) + η))
      (𝓝[plemeljCone] 0) (𝓝 ((∫ t in (0 : ℝ)..(x - a), f t / D t : ℝ) : ℂ)) := by
  set d := min (-D (x - a)) (D (x + a))
  have hd : 0 < d := lt_min (by linarith [plemelj_D_left_neg hx ha hax hDmono hDx])
    (plemelj_D_right_pos hx ha hDmono hDx)
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => 2 * ‖f t‖ / d) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ((plemelj_integrableOn_eta hfi hfc hDc hη.1).mono_set
      (by rw [uIoc_of_le (by linarith)]; exact Ioc_subset_Ioi_self)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hb := plemelj_abs_D_ge hx ha hax hDmono hDx ht.1 (Or.inl ht.2)
    have hn := norm_ofReal_add_ge hη.2 (D t)
    rw [norm_div, Complex.norm_real, div_le_div_iff₀ (by
      have : 0 < |D t| := lt_of_lt_of_le hd hb; linarith) hd]
    nlinarith [norm_nonneg (f t)]
  · refine IntervalIntegrable.div_const ?_ d
    refine (IntervalIntegrable.const_mul ?_ 2)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (hfi.mono_set Ioc_subset_Ioi_self)).norm
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hb := plemelj_abs_D_ge hx ha hax hDmono hDx ht.1 (Or.inl ht.2)
    have hD : D t ≠ 0 := fun h => by rw [h, abs_zero] at hb; linarith
    exact plemelj_tendsto_div hD

include hx ha hax hfi hfc hDc hDmono hDx in
theorem plemelj_tendsto_right :
    Tendsto (fun η : ℂ => ∫ t in Ioi (x + a), (f t : ℂ) / ((D t : ℂ) + η))
      (𝓝[plemeljCone] 0) (𝓝 ((∫ t in Ioi (x + a), f t / D t : ℝ) : ℂ)) := by
  set d := min (-D (x - a)) (D (x + a))
  have hd : 0 < d := lt_min (by linarith [plemelj_D_left_neg hx ha hax hDmono hDx])
    (plemelj_D_right_pos hx ha hDmono hDx)
  have hsub : Ioi (x + a) ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  rw [← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ‖f t‖ / d) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ((plemelj_integrableOn_eta hfi hfc hDc hη.1).mono_set hsub).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : x + a < t) => ?_)
    have hb := plemelj_abs_D_ge hx ha hax hDmono hDx (t := t) (by linarith) (Or.inr ht.le)
    have hn := norm_ofReal_add_ge hη.2 (D t)
    rw [norm_div, Complex.norm_real, div_le_div_iff₀ (by
      have : 0 < |D t| := lt_of_lt_of_le hd hb; linarith) hd]
    nlinarith [norm_nonneg (f t)]
  · exact ((hfi.mono_set hsub).norm.const_mul 2).div_const d
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : x + a < t) => ?_)
    have hb := plemelj_abs_D_ge hx ha hax hDmono hDx (t := t) (by linarith) (Or.inr ht.le)
    have hD : D t ≠ 0 := fun h => by rw [h, abs_zero] at hb; linarith
    exact plemelj_tendsto_div hD

include hx hDmono hDx in
theorem plemelj_D_ne_zero {t : ℝ} (ht0 : 0 < t) (htx : t ≠ x) : D t ≠ 0 := by
  rcases lt_or_gt_of_ne htx with h | h
  · exact (plemelj_D_neg_of_lt hx hDmono hDx ht0 h).ne
  · exact (plemelj_D_pos_of_gt hx hDmono hDx h).ne'

include hx ha hax hfc hDc hD'c hDmono hDx hm hDm hg in
theorem plemelj_tendsto_window :
    Tendsto (fun η : ℂ => ∫ t in (x - a)..(x + a), ((f t - k * D' t : ℝ) : ℂ) / ((D t : ℂ) + η))
      (𝓝[plemeljCone] 0) (𝓝 ((∫ t in (x - a)..(x + a), (f t - k * D' t) / D t : ℝ) : ℂ)) := by
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (hg (x + a) ⟨by linarith, le_rfl⟩)
    rw [show x + a - x = a by ring, abs_of_pos ha] at this
    by_contra h; push Not at h; nlinarith
  have hsub : Icc (x - a) (x + a) ⊆ Ioi 0 := fun t ht => by simp; linarith [ht.1]
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * L / m) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.div ?_ ?_ fun t _ => plemelj_ofReal_add_ne_zero hη.1 (D t)
    · refine continuous_ofReal.comp_continuousOn ?_
      refine ((hfc.mono hsub).sub (hD'c.const_smul k)).mono ?_
      rw [uIoc_of_le (by linarith)]; exact Ioc_subset_Icc_self
    · refine (continuous_ofReal.comp_continuousOn ((hDc.mono hsub).mono ?_)).add continuousOn_const
      rw [uIoc_of_le (by linarith)]; exact Ioc_subset_Icc_self
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have htw : t ∈ Icc (x - a) (x + a) := Ioc_subset_Icc_self ht
    have hn := norm_ofReal_add_ge hη.2 (D t)
    have hgt := hg t htw
    have hDt := hDm t htw
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne t x with rfl | htx
    · simp only [sub_self, abs_zero, mul_zero] at hgt
      rw [abs_nonpos_iff.1 hgt, abs_zero, zero_div]; positivity
    · have h1 : 0 < |t - x| := abs_pos.2 (sub_ne_zero.2 htx)
      have h2 : 0 < ‖(D t : ℂ) + η‖ := lt_of_lt_of_le (by
        have : 0 < m * |t - x| := by positivity
        have : 0 < |D t| := lt_of_lt_of_le this hDt
        linarith) hn
      rw [div_le_div_iff₀ h2 hm]
      nlinarith [mul_le_mul_of_nonneg_left hgt hm.le, mul_le_mul_of_nonneg_left hDt hL]
  · have hae : ∀ᵐ t ∂volume, t ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [hae] with t htx ht
    rw [uIoc_of_le (by linarith)] at ht
    have hD := plemelj_D_ne_zero hx hDmono hDx (t := t) (by linarith [ht.1]) htx
    exact plemelj_tendsto_div hD

include hfc hDc hDd hD'c ha hax in
theorem plemelj_window_eq {η : ℂ} (hη : 0 < η.im) :
    ∫ t in (x - a)..(x + a), (f t : ℂ) / ((D t : ℂ) + η) =
      (∫ t in (x - a)..(x + a), ((f t - k * D' t : ℝ) : ℂ) / ((D t : ℂ) + η)) +
        k * (log ((D (x + a) : ℂ) + η) - log ((D (x - a) : ℂ) + η)) := by
  have hsub : Icc (x - a) (x + a) ⊆ Ioi 0 := fun t ht => by simp; linarith [ht.1]
  have hle : x - a ≤ x + a := by linarith
  have hden : ContinuousOn (fun t => (D t : ℂ) + η) (uIcc (x - a) (x + a)) := by
    rw [uIcc_of_le hle]
    exact (continuous_ofReal.comp_continuousOn (hDc.mono hsub)).add continuousOn_const
  have hi1 : IntervalIntegrable (fun t => ((f t - k * D' t : ℝ) : ℂ) / ((D t : ℂ) + η))
      volume (x - a) (x + a) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div ?_ hden fun t _ => plemelj_ofReal_add_ne_zero hη _)
    rw [uIcc_of_le hle]
    exact continuous_ofReal.comp_continuousOn ((hfc.mono hsub).sub (hD'c.const_smul k))
  have hi2 : IntervalIntegrable (fun t => (D' t : ℂ) / ((D t : ℂ) + η)) volume (x - a) (x + a) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div ?_ hden fun t _ => plemelj_ofReal_add_ne_zero hη _)
    rw [uIcc_of_le hle]
    exact continuous_ofReal.comp_continuousOn hD'c
  have hlog : ∫ t in (x - a)..(x + a), (D' t : ℂ) / ((D t : ℂ) + η) =
      log ((D (x + a) : ℂ) + η) - log ((D (x - a) : ℂ) + η) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => log ((D t : ℂ) + η)) (fun t ht => ?_) hi2
    rw [uIcc_of_le hle] at ht
    exact ((hDd t ht).ofReal_comp.add_const η).clog_real (plemelj_ofReal_add_mem_slitPlane hη _)
  rw [← hlog, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 (hi2.const_mul _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := plemelj_ofReal_add_ne_zero hη (D t)
  push_cast
  field_simp
  ring

include hx ha hax hfi hfc hDc hDmono hDx hDd hD'c hm hDm hg in
/-- **Sokhotski–Plemelj**: `∫₀^∞ f/(D + η) → ⨍₀^∞ f/D − kπi` as `η → 0` in the cone. -/
theorem plemelj_tendsto :
    Tendsto (fun η : ℂ => ∫ t in Ioi (0 : ℝ), (f t : ℂ) / ((D t : ℂ) + η)) (𝓝[plemeljCone] 0)
      (𝓝 ((plemeljP f D D' x a k : ℂ) - k * π * I)) := by
  have hleft := plemelj_tendsto_left hx ha hax hfi hfc hDc hDmono hDx
  have hright := plemelj_tendsto_right hx ha hax hfi hfc hDc hDmono hDx
  have hwin := plemelj_tendsto_window hx ha hax hfc hDc hDmono hDx hD'c hm hDm hg
  have hpos := plemelj_D_right_pos hx ha hDmono hDx
  have hneg := plemelj_D_left_neg hx ha hax hDmono hDx
  have hlog1 : Tendsto (fun η : ℂ => log ((D (x + a) : ℂ) + η)) (𝓝[plemeljCone] 0)
      (𝓝 ((Real.log (D (x + a)) : ℝ) : ℂ)) := by
    have hc : ContinuousAt (fun η : ℂ => log ((D (x + a) : ℂ) + η)) 0 :=
      (continuousAt_clog (by simpa using ofReal_mem_slitPlane.2 hpos)).comp
        (continuousAt_const.add continuousAt_id)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := plemeljCone))
    rwa [add_zero, ← ofReal_log hpos.le] at this
  have hlog2 : Tendsto (fun η : ℂ => log ((D (x - a) : ℂ) + η)) (𝓝[plemeljCone] 0)
      (𝓝 ((Real.log (-D (x - a)) : ℝ) + π * I)) := by
    have hz := tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (D (x - a) : ℂ))
      (by simpa using hneg) (by simp)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg] at hz
    refine hz.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h0 : Tendsto (fun η : ℂ => (D (x - a) : ℂ) + η) (𝓝 0) (𝓝 ((D (x - a) : ℂ) + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      show 0 ≤ ((D (x - a) : ℂ) + η).im
      simp; exact hη.1.le
  have hsum := ((hleft.add (hwin.add ((hlog1.sub hlog2).const_mul (k : ℂ)))).add hright)
  have hlim : (((∫ t in (0 : ℝ)..(x - a), f t / D t : ℝ) : ℂ) +
      (((∫ t in (x - a)..(x + a), (f t - k * D' t) / D t : ℝ) : ℂ) +
        (k : ℂ) * (((Real.log (D (x + a)) : ℝ) : ℂ) - (((Real.log (-D (x - a)) : ℝ) : ℂ) + π * I))) +
      ((∫ t in Ioi (x + a), f t / D t : ℝ) : ℂ)) = (plemeljP f D D' x a k : ℂ) - k * π * I := by
    rw [plemeljP]; push_cast; ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hi := plemelj_integrableOn_eta hfi hfc hDc hη.1
  have h0a : IntervalIntegrable (fun t => (f t : ℂ) / ((D t : ℂ) + η)) volume 0 (x - a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hwa : IntervalIntegrable (fun t => (f t : ℂ) / ((D t : ℂ) + η)) volume (x - a) (x + a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (hi.mono_set fun t ht => by simp; linarith [ht.1])
  rw [← intervalIntegral.integral_interval_add_Ioi' h0a (hi.mono_set (Ioi_subset_Ioi (by linarith))),
    ← intervalIntegral.integral_interval_add_Ioi' hwa (hi.mono_set (Ioi_subset_Ioi (by linarith))),
    plemelj_window_eq ha hax hfc hDc hDd hD'c hη.1]
  ring

end Generic

end Azurite.DLMF
