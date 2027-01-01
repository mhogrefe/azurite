/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Derivs
public import Azurite.Texts.DLMF.Chapter11.Section2Surface
public import Azurite.Texts.DLMF.Chapter11.Section3KM
public import Azurite.Texts.DLMF.Chapter11.Section4
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-!
# DLMF §11.3 Graphics: further facts read from the figures

* `struveHr_frequently` (Figures 11.3.1, 11.3.3): for real `ν < ½`, `𝐇_ν(x)` takes both signs, and vanishes, for arbitrarily large `x`
  (for `ν ≥ ½` it is nonnegative, 11.4.13).
* `struveKr_unique_min` (Figures 11.3.2, 11.3.6): for `ν > 1`, `𝐊_ν(x)` decreases on `(0, x₀]` and increases on `[x₀, ∞)`; indeed `𝐊_ν(eᵘ)` is strictly convex
  (`struveKr_exp_strictConvexOn`, `ν > ½`).
* `struveMr_neg_two`, `struveMr_neg_three` (Figure 11.3.16): `𝐌_{−2}(x) < 0 < 𝐌_{−3}(x)`.
* `struveH_cut`, `struve_not_continuousAt_cut` (`ν ∉ ℤ`), `struve_half_not_continuousAt_cut` (`𝐊_½`, `𝐋_½`, `𝐌_½`; Figures 11.3.9, 11.3.10, 11.3.19, 11.3.20).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### `𝐇_ν(x)`, `ν < ½`, changes sign infinitely often -/

/-- `√(πx/2)𝐇_ν(x) − sin(x − ½νπ − ¼π) → 0`, `ν < ½`. -/
theorem tendsto_struveHr_sub_sin {ν : ℝ} (hν : ν < 1 / 2) :
    Tendsto (fun x : ℝ => √(π / 2) * x ^ (1 / 2 : ℝ) * struveHr ν x - Real.sin (x - ν * π / 2 - π / 4)) atTop (𝓝 0) := by
  have hY : Tendsto (fun x : ℝ => ((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselY ν x - Complex.sin (hankelOmega ν x)) atTop (𝓝 0) := by
    have h := (dlmf_10_7_8 (ν : ℂ)).2
    simp only [ofReal_im, abs_zero, Real.exp_zero, div_one] at h
    exact tendsto_zero_iff_norm_tendsto_zero.2 h
  have hYr := (continuous_re.tendsto _).comp hY
  rw [zero_re] at hYr
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hK : Tendsto (fun x : ℝ => √(π / 2) * x ^ (1 / 2 : ℝ) * struveKr ν x) atTop (𝓝 0) := by
    have h1 := (tendsto_struve_scaled ν).1
    have h2 : Tendsto (fun x : ℝ => (x / 2) ^ (ν - 1 / 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < 1 / 2 - ν by linarith)).comp hhalf
      refine this.congr fun x => ?_
      simp only [Function.comp_apply, neg_sub]
    have h3 := (h1.mul h2).const_mul (√(π / 2) * 2 ^ (1 / 2 : ℝ))
    rw [mul_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx2 : 0 < x / 2 := by positivity
    have e1 : (x / 2) ^ (ν - 1 / 2) = (x / 2) ^ (ν - 1) * (x / 2) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx2]; congr 1; ring
    have e2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (x / 2) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by rw [← Real.mul_rpow two_pos.le hx2.le]; congr 1; ring
    have e3 : (x / 2) ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hx2 _).ne'
    rw [e1, ← e2]; field_simp
  have h := hYr.add hK
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hYx : (besselY ν x).re = struveHr ν x - struveKr ν x := by rw [struveHr, struveKr, struveK, sub_re]; ring
  have e1 : ((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) = ((√(π / 2) * x ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow hx.le]; push_cast; rfl
  have e2 : Complex.sin (hankelOmega ν x) = ((Real.sin (x - ν * π / 2 - π / 4) : ℝ) : ℂ) := by rw [hankelOmega]; push_cast; rfl
  simp only [Function.comp_apply]
  rw [e1, e2, sub_re, ofReal_re, re_ofReal_mul, hYx]; ring

theorem continuousOn_struveHr (ν : ℝ) : ContinuousOn (struveHr ν) (Ioi 0) := fun x hx => by
  have h : ContinuousAt (struveH ν) (x : ℂ) := (dlmf_11_4_24 (ν : ℂ) (ofReal_mem_slitPlane hx)).1.continuousAt
  exact (continuous_re.continuousAt.comp (h.comp continuous_ofReal.continuousAt)).continuousWithinAt

/-- **Figures 11.3.1, 11.3.3**: for real `ν < ½`, `𝐇_ν(x)` is positive, negative, and zero for arbitrarily large `x`. -/
theorem struveHr_frequently {ν : ℝ} (hν : ν < 1 / 2) :
    (∃ᶠ x in atTop, 0 < struveHr ν x) ∧ (∃ᶠ x in atTop, struveHr ν x < 0) ∧ ∃ᶠ x in atTop, struveHr ν x = 0 := by
  have hlim := tendsto_struveHr_sub_sin hν
  have hpt (c : ℝ) : Tendsto (fun k : ℕ => c + k * (2 * π)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  -- at `c + 2πk` with `sin(c − ½νπ − ¼π) = σ`
  have hev (c σ : ℝ) (hσ : Real.sin (c - ν * π / 2 - π / 4) = σ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k : ℕ in atTop, ∃ p : ℝ, 0 ≤ p ∧ |p * struveHr ν (c + k * (2 * π)) - σ| < ε := by
    have h1 := (hlim.comp (hpt c)).eventually (Metric.ball_mem_nhds 0 hε)
    filter_upwards [h1, (hpt c).eventually (eventually_gt_atTop 0)] with k hk hk0
    refine ⟨√(π / 2) * (c + k * (2 * π)) ^ (1 / 2 : ℝ), mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk0.le _), ?_⟩
    simp only [Function.comp_apply, dist_zero_right, Real.norm_eq_abs] at hk
    rwa [show c + k * (2 * π) - ν * π / 2 - π / 4 = c - ν * π / 2 - π / 4 + k * (2 * π) by ring, Real.sin_add_nat_mul_two_pi, hσ] at hk
  have hpos : ∃ᶠ x in atTop, 0 < struveHr ν x := by
    refine (hpt (ν * π / 2 + π / 4 + π / 2)).frequently (Eventually.frequently ?_)
    filter_upwards [hev (ν * π / 2 + π / 4 + π / 2) 1 (by rw [← Real.sin_pi_div_two]; congr 1; ring) 1 one_pos] with k hk
    obtain ⟨p, hp, hk⟩ := hk
    exact pos_of_mul_pos_right (show 0 < p * _ by linarith [(abs_lt.1 hk).1]) hp
  have hneg : ∃ᶠ x in atTop, struveHr ν x < 0 := by
    refine (hpt (ν * π / 2 + π / 4 - π / 2)).frequently (Eventually.frequently ?_)
    filter_upwards [hev (ν * π / 2 + π / 4 - π / 2) (-1) (by rw [← Real.sin_pi_div_two, ← Real.sin_neg]; congr 1; ring) 1 one_pos] with k hk
    obtain ⟨p, hp, hk⟩ := hk
    exact neg_of_mul_neg_right (show p * _ < 0 by linarith [(abs_lt.1 hk).2]) hp
  refine ⟨hpos, hneg, frequently_atTop.2 fun X => ?_⟩
  obtain ⟨a, ha, ha'⟩ := frequently_atTop.1 hneg (max X 1)
  obtain ⟨b, hb, hb'⟩ := frequently_atTop.1 hpos a
  have ha1 : 0 < a := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ha)
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc hb ((continuousOn_struveHr ν).mono fun y hy => lt_of_lt_of_le ha1 hy.1) (show (0 : ℝ) ∈ Icc _ _ from ⟨ha'.le, hb'.le⟩)
  exact ⟨c, ((le_max_left _ _).trans ha).trans hc.1, hc'⟩

/-! ### The minimum of `𝐊_ν` for `ν > 1` -/

/-- `x^ν∫₀^∞(1 + t²)^{ν−½}e^{−xt}dt = ∫₀^∞x^{−ν}(x² + s²)^{ν−½}e^{−s}ds`. -/
theorem rpow_mul_struveKI (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => x ^ (-ν) * (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s)) (Ioi 0) ∧
    x ^ ν * struveKI (ν - 1 / 2) x = ∫ s in Ioi (0 : ℝ), x ^ (-ν) * (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
  obtain ⟨hi, he⟩ := struveKI_scale (ν - 1 / 2) hx
  have e1 (s : ℝ) : x ^ (-ν) * (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) = x ^ (ν - 1) * ((1 + (s / x) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s)) := by
    have h1 : x ^ 2 + s ^ 2 = x ^ 2 * (1 + (s / x) ^ 2) := by field_simp
    have h2 : x ^ (-ν) * x ^ (2 * ν - 1) = x ^ (ν - 1) := by rw [← Real.rpow_add hx]; congr 1; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
      show ((2 : ℕ) : ℝ) * (ν - 1 / 2) = 2 * ν - 1 by push_cast; ring, ← h2]; ring
  simp only [e1]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, ← he, ← mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel]

/-- `u ↦ e^{−νu}(e^{2u} + s²)^a` is strictly convex, `a > 0`, `s > 0`. -/
theorem strictConvexOn_kernel (ν : ℝ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    StrictConvexOn ℝ univ fun u : ℝ => Real.exp u ^ (-ν) * (Real.exp u ^ 2 + s ^ 2) ^ a := by
  set φ : ℝ → ℝ := fun u => a * Real.log (Real.exp u ^ 2 + s ^ 2) - ν * u with hφ
  have hd (u : ℝ) : HasDerivAt φ (2 * a - ν - 2 * a * s ^ 2 * (Real.exp u ^ 2 + s ^ 2)⁻¹) u := by
    have hp : Real.exp u ^ 2 + s ^ 2 ≠ 0 := by positivity
    have h1 := ((((Real.hasDerivAt_exp u).pow 2).add_const (s ^ 2)).log hp).const_mul a
    refine (h1.sub ((hasDerivAt_id u).const_mul ν)).congr_deriv ?_
    simp only [Pi.pow_apply]; push_cast; field_simp; ring
  have hsc : StrictConvexOn ℝ univ φ := by
    refine StrictMono.strictConvexOn_univ_of_deriv (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt) fun u v huv => ?_
    rw [(hd u).deriv, (hd v).deriv]
    have h1 : Real.exp u ^ 2 + s ^ 2 < Real.exp v ^ 2 + s ^ 2 := by have := Real.exp_lt_exp.2 huv; gcongr
    have h2 : (Real.exp v ^ 2 + s ^ 2)⁻¹ < (Real.exp u ^ 2 + s ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) h1
    have h3 : 0 < 2 * a * s ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left h2 h3
    linarith
  have e : (fun u : ℝ => Real.exp u ^ (-ν) * (Real.exp u ^ 2 + s ^ 2) ^ a) = fun u => Real.exp (φ u) := by
    funext u
    rw [← Real.exp_mul, Real.rpow_def_of_pos (by positivity : 0 < Real.exp u ^ 2 + s ^ 2), ← Real.exp_add]; congr 1; simp only [hφ]; ring
  rw [e]
  refine ⟨convex_univ, fun u _ v _ huv p q hp hq hpq => ?_⟩
  exact (Real.exp_lt_exp.2 (hsc.2 (mem_univ u) (mem_univ v) huv hp hq hpq)).trans_le (convexOn_exp.2 (mem_univ (φ u)) (mem_univ (φ v)) hp.le hq.le hpq)

/-- `𝐊_ν(eᵘ)` is strictly convex, `ν > ½`. -/
theorem struveKr_exp_strictConvexOn {ν : ℝ} (hν : 1 / 2 < ν) : StrictConvexOn ℝ univ fun u : ℝ => struveKr ν (Real.exp u) := by
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have hπ := Real.pi_pos
  set C := 2 / (√π * Real.Gamma (ν + 1 / 2)) / 2 ^ ν with hC
  have hC0 : 0 < C := by positivity
  set k : ℝ → ℝ → ℝ := fun u s => Real.exp u ^ (-ν) * (Real.exp u ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) with hk
  have hi (u : ℝ) : IntegrableOn (k u) (Ioi 0) := (rpow_mul_struveKI ν (Real.exp_pos u)).1
  have e (u : ℝ) : struveKr ν (Real.exp u) = C * ∫ s in Ioi (0 : ℝ), k u s := by
    rw [(struveK_ofReal ν (Real.exp_pos u)).2, ← (rpow_mul_struveKI ν (Real.exp_pos u)).2, Real.div_rpow (Real.exp_pos u).le two_pos.le]; ring
  refine ⟨convex_univ, fun u _ v _ huv p q hp hq hpq => ?_⟩
  simp only [e, smul_eq_mul]
  have h := setIntegral_lt_of_lt measurableSet_Ioi (volume_Ioi_pos 0) (hi (p * u + q * v)) (((hi u).const_mul p).add ((hi v).const_mul q)) fun s hs => by
    have h1 := (strictConvexOn_kernel ν (show 0 < ν - 1 / 2 by linarith) hs).2 (mem_univ u) (mem_univ v) huv hp hq hpq
    simp only [smul_eq_mul] at h1
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-s))
    simp only [Pi.add_apply, hk]; linarith
  have h2 : ∫ s in Ioi (0 : ℝ), ((fun s => p * k u s) + fun s => q * k v s) s = p * (∫ s in Ioi (0 : ℝ), k u s) + q * ∫ s in Ioi (0 : ℝ), k v s := by
    rw [← integral_const_mul, ← integral_const_mul]; exact integral_add ((hi u).const_mul p) ((hi v).const_mul q)
  rw [h2] at h
  have := mul_lt_mul_of_pos_left h hC0
  linarith

/-- **Figures 11.3.2, 11.3.6**: for `ν > 1`, `𝐊_ν(x)` has exactly one minimum on `(0, ∞)`: it decreases strictly before it and increases strictly after it. -/
theorem struveKr_unique_min {ν : ℝ} (hν : 1 < ν) : ∃ x₀ > 0, StrictAntiOn (struveKr ν) (Ioc 0 x₀) ∧ StrictMonoOn (struveKr ν) (Ici x₀) := by
  set h : ℝ → ℝ := fun u => struveKr ν (Real.exp u) with hh
  have hsc : StrictConvexOn ℝ univ h := struveKr_exp_strictConvexOn (by linarith)
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have htop : Tendsto h atTop atTop := ((tendsto_struveKr_atTop ν).1.2.2 hν).comp Real.tendsto_exp_atTop
  have hbot : Tendsto h atBot atTop := by
    have h1 := (tendsto_struveKr_zero (ν := ν) fun n hn => by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                                              linarith).comp Real.tendsto_exp_atBot_nhdsGT
    exact (tendsto_const_mul_atTop_of_pos hG).1 h1
  have hc : Continuous h := continuousOn_univ.1 (hsc.convexOn.continuousOn isOpen_univ)
  obtain ⟨m, hm⟩ := hc.exists_forall_le (by rw [cocompact_eq_atBot_atTop]; exact hbot.sup htop)
  -- strict monotonicity on both sides
  have hlt {u v : ℝ} (huv : u ≠ v) (hv : v ∈ segment ℝ u m) (hu : u ≠ m) : h v < h u := by
    have hmu : h m < h u := by
      refine lt_of_le_of_ne (hm u) fun he => ?_
      have := hsc.2 (mem_univ u) (mem_univ m) hu (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have h3 := hm ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • m)
      simp only [smul_eq_mul] at this h3; linarith
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hv
    have h1 := hsc.convexOn.2 (mem_univ u) (mem_univ m) hp hq hpq
    have hq0 : 0 < q := lt_of_le_of_ne hq fun h0 => huv (by rw [← h0] at hpq ⊢; simp [show p = 1 by linarith])
    simp only [smul_eq_mul] at h1 ⊢
    have h4 : p * h u + q * h u = h u := by rw [← add_mul, hpq, one_mul]
    have := mul_lt_mul_of_pos_left hmu hq0
    linarith
  have hlog {x : ℝ} (hx : 0 < x) : struveKr ν x = h (Real.log x) := by simp only [hh, Real.exp_log hx]
  refine ⟨Real.exp m, Real.exp_pos m, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · have hl := Real.log_lt_log hx.1 hxy
    have hym : Real.log y ≤ m := (Real.log_le_iff_le_exp hy.1).2 hy.2
    rw [hlog hx.1, hlog hy.1]
    exact hlt hl.ne (by rw [segment_eq_Icc (hl.le.trans hym)]; exact ⟨hl.le, hym⟩) (hl.trans_le hym).ne
  · have hx0 : 0 < x := (Real.exp_pos m).trans_le hx
    have hl := Real.log_lt_log hx0 hxy
    have hxm : m ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
    rw [hlog hx0, hlog (hx0.trans hxy)]
    exact hlt hl.ne' (by rw [segment_symm, segment_eq_Icc (hxm.trans hl.le)]; exact ⟨hxm, hl.le⟩) (hxm.trans_lt hl).ne'

/-! ### `𝐌_{−2}`, `𝐌_{−3}` -/

/-- 11.4.25 and 10.29.1: `𝐌_{ν−1}(x) = 𝐌_{ν+1}(x) + (2ν/x)𝐌_ν(x) + (½x)^ν/(√πΓ(ν + 3/2))`, real `ν`, `x > 0`. -/
theorem struveMr_rec (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    struveMr (ν - 1) x = struveMr (ν + 1) x + 2 * ν / x * struveMr ν x + (x / 2) ^ ν / (√π * Real.Gamma (ν + 3 / 2)) := by
  have h1 := dlmf_11_4_25 (ν : ℂ) (ofReal_mem_slitPlane hx)
  have h2 := besselI_rec (ν : ℂ) (ofReal_ne_zero.2 hx.ne')
  have hG : Gamma ((ν : ℂ) + 3 / 2) = ((Real.Gamma (ν + 3 / 2) : ℝ) : ℂ) := by rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  rw [struve_half_cpow ν hx, hG] at h1
  have h3 : struveM ((ν : ℂ) - 1) x = struveM ((ν : ℂ) + 1) x + ((2 * ν / x : ℝ) : ℂ) * struveM ν x + (((x / 2) ^ ν / (√π * Real.Gamma (ν + 3 / 2)) : ℝ) : ℂ) := by
    simp only [struveM]; push_cast at h1 h2 ⊢; linear_combination h1 - h2
  have h4 := congrArg re h3
  rw [add_re, add_re, re_ofReal_mul, ofReal_re] at h4
  simp only [struveMr]; push_cast; exact h4

/-- Integration by parts in the integrals of `𝐌_0` and `𝐌_1`. -/
theorem struveMI_parts (x : ℝ) :
    IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t))) volume 0 1 ∧
    x * struveMI (1 / 2) x = 1 - ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t)) ∧
    x * ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t)) = 2 * struveMI (1 / 2) x - struveMI (-(1 / 2)) x := by
  have i1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))) volume 0 1 :=
    (intervalIntegrable_one_sub_sq_rpow (by norm_num)).mul_continuousOn (by fun_prop)
  have i0 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t))) volume 0 1 :=
    (intervalIntegrable_one_sub_sq_rpow (by norm_num)).mul_continuousOn (by fun_prop)
  have iJ : IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t))) volume 0 1 :=
    (i0.continuousOn_mul (g := fun t => t) (by fun_prop)).congr fun t _ => by ring
  have iK : IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))) volume 0 1 :=
    (i1.continuousOn_mul (g := fun t => t) (by fun_prop)).congr fun t _ => by ring
  have eM (a : ℝ) : struveMI a x = ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ a * Real.exp (-(x * t)) := (intervalIntegral.integral_of_le zero_le_one).symm
  have hcont : Continuous fun t : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ) := Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)
  have hd {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ)) (-(t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ))) t := by
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1 := (((hasDerivAt_id t).pow 2).const_sub 1).rpow_const (p := (1 / 2 : ℝ)) (Or.inl h0.ne')
    refine h1.congr_deriv ?_
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]; simp only [id, Pi.pow_apply]; push_cast; ring
  have he (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(x * t))) (-(x * Real.exp (-(x * t)))) t := by
    refine (((hasDerivAt_id t).const_mul x).neg.exp).congr_deriv ?_
    simp only [id, mul_one, Pi.neg_apply]; ring
  have hpw {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (1 - t ^ 2) ^ (1 / 2 : ℝ) = (1 - t ^ 2) * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) := by
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    nth_rw 2 [← Real.rpow_one (1 - t ^ 2)]
    rw [← Real.rpow_add h0]; norm_num
  have ends : ((1 : ℝ) - 1 ^ 2) ^ (1 / 2 : ℝ) = 0 := by norm_num
  refine ⟨iJ, ?_, ?_⟩
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (f := fun t : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t)))
      (f' := fun t => -1 * (t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t))) - x * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))))
      (hcont.mul (by fun_prop)).continuousOn (fun t ht => ((hd ht).mul (he t)).congr_deriv (by ring)) ((iJ.const_mul (-1)).sub (i1.const_mul x))
    rw [intervalIntegral.integral_sub (iJ.const_mul (-1)) (i1.const_mul x), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← eM, ends] at h
    norm_num at h; linarith
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (f := fun t : ℝ => t * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))))
      (f' := fun t => 2 * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))) - (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t)) -
        x * (t * (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))))
      (continuous_id.mul (hcont.mul (by fun_prop))).continuousOn
      (fun t ht => ((hasDerivAt_id t).mul ((hd ht).mul (he t))).congr_deriv (by
        have := hpw ht
        simp only [id, Pi.mul_apply]
        linear_combination (-Real.exp (-(x * t))) * this)) (((i1.const_mul 2).sub i0).sub (iK.const_mul x))
    rw [intervalIntegral.integral_sub ((i1.const_mul 2).sub i0) (iK.const_mul x), intervalIntegral.integral_sub (i1.const_mul 2) i0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← eM, ← eM, ends] at h
    norm_num at h; linarith

/-- `𝐌_0`, `𝐌_1`, `𝐌_{−1}`, `𝐌_{−2}`, `𝐌_{−3}` by the integrals `A₀ = ∫₀¹(1 − t²)^{−½}e^{−xt}dt`, `A₁ = ∫₀¹(1 − t²)^{½}e^{−xt}dt`. -/
theorem struveMr_neg_int_eq {x : ℝ} (hx : 0 < x) :
    struveMr (-2) x = 2 / π * (2 * struveMI (1 / 2) x - struveMI (-(1 / 2)) x - 1 / x) ∧
    struveMr (-3) x = 2 / π * (1 - (x + 8 / x) * struveMI (1 / 2) x + 4 / x * struveMI (-(1 / 2)) x + 3 / x ^ 2) := by
  have hπ := Real.pi_pos
  have hs : √π * √π = π := Real.mul_self_sqrt hπ.le
  have hs0 : √π ≠ 0 := (Real.sqrt_pos.2 hπ).ne'
  have g1 : Real.Gamma (1 / 2) = √π := Real.Gamma_one_half_eq
  have g3 : Real.Gamma (3 / 2) = 1 / 2 * √π := by rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g1]
  have gm : Real.Gamma (-(1 / 2)) = -(2 * √π) := by
    have := Real.Gamma_add_one (show (-(1 / 2) : ℝ) ≠ 0 by norm_num)
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, g1] at this; linarith
  have m0 : struveMr 0 x = -(2 / π * struveMI (-(1 / 2)) x) := by
    have h := (struveM_ofReal (ν := 0) (by norm_num) hx).2
    rw [zero_add, zero_sub, g1, hs, Real.rpow_zero, one_mul] at h; exact h
  have m1 : struveMr 1 x = -(2 / π * x * struveMI (1 / 2) x) := by
    have h := (struveM_ofReal (ν := 1) (by norm_num) hx).2
    rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, g3, Real.rpow_one, show √π * (1 / 2 * √π) = 1 / 2 * (√π * √π) by ring, hs] at h
    rw [h]; field_simp
  have mm : struveMr (-1) x = 2 / π + struveMr 1 x := struveMr_neg_one.1 x hx
  have r2 := struveMr_rec (-1) hx
  rw [show (-1 - 1 : ℝ) = -2 by norm_num, show (-1 + 1 : ℝ) = 0 by norm_num, show (-1 + 3 / 2 : ℝ) = 1 / 2 by norm_num, g1, hs, Real.rpow_neg_one, mm, m0, m1] at r2
  have e2 : struveMr (-2) x = 2 / π * (2 * struveMI (1 / 2) x - struveMI (-(1 / 2)) x - 1 / x) := by rw [r2]; field_simp; ring
  refine ⟨e2, ?_⟩
  have r3 := struveMr_rec (-2) hx
  rw [show (-2 - 1 : ℝ) = -3 by norm_num, show (-2 + 1 : ℝ) = -1 by norm_num, show (-2 + 3 / 2 : ℝ) = -(1 / 2) by norm_num, gm,
    show √π * -(2 * √π) = -(2 * (√π * √π)) by ring, hs, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
    show -((2 : ℕ) : ℝ) = (-2 : ℝ) by norm_num, mm, m1, e2] at r3
  rw [r3]; field_simp; ring

theorem integral_exp_neg_mul_01 {x : ℝ} (hx : 0 < x) : ∫ t in (0 : ℝ)..1, Real.exp (-(x * t)) = (1 - Real.exp (-x)) / x ∧
    ∫ t in (0 : ℝ)..1, t * Real.exp (-(x * t)) = (1 - (1 + x) * Real.exp (-x)) / x ^ 2 := by
  have he (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(x * t))) (-(x * Real.exp (-(x * t)))) t := by
    refine (((hasDerivAt_id t).const_mul x).neg.exp).congr_deriv ?_
    simp only [id, mul_one, Pi.neg_apply]; ring
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(Real.exp (-(x * t)) / x)) (fun t _ => ((he t).div_const x).neg.congr_deriv (by field_simp))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]; ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -((1 + x * t) * Real.exp (-(x * t)) / x ^ 2))
      (fun t _ => ((((((hasDerivAt_id t).const_mul x).const_add 1).mul (he t)).div_const (x ^ 2)).neg).congr_deriv (by simp only [id]; field_simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]; ring

/-- **Figure 11.3.16**, `ν = −2`: `𝐌_{−2}(x) < 0`, `x > 0`. -/
theorem struveMr_neg_two {x : ℝ} (hx : 0 < x) : struveMr (-2) x < 0 := by
  rw [(struveMr_neg_int_eq hx).1]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have i1 := integrableOn_struveMI (a := 1 / 2) (by norm_num) x
  have i0 := integrableOn_struveMI (a := -(1 / 2)) (by norm_num) x
  have iE : IntegrableOn (fun t : ℝ => Real.exp (-(x * t))) (Ioc 0 1) := (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h : 2 * struveMI (1 / 2) x ≤ struveMI (-(1 / 2)) x + ∫ t in Ioc (0 : ℝ) 1, Real.exp (-(x * t)) := by
    rw [struveMI, struveMI, ← integral_const_mul, ← integral_add i0 iE]
    refine setIntegral_mono_on (i1.const_mul 2) (i0.add iE) measurableSet_Ioc fun t ht => ?_
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1 : (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0 (by nlinarith [ht.1]) (by norm_num)
    have h2 : 2 * (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ (1 - t ^ 2) ^ (-(1 / 2) : ℝ) + 1 := by
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
      · have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h3 (by nlinarith [ht.1]) (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
        linarith
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(x * t))).le
    linarith
  rw [← intervalIntegral.integral_of_le zero_le_one, (integral_exp_neg_mul_01 hx).1] at h
  have : (1 - Real.exp (-x)) / x < 1 / x := div_lt_div_of_pos_right (by linarith [Real.exp_pos (-x)]) hx
  linarith

/-- **Figure 11.3.16**, `ν = −3`: `𝐌_{−3}(x) > 0`, `x > 0`. -/
theorem struveMr_neg_three {x : ℝ} (hx : 0 < x) : 0 < struveMr (-3) x := by
  rw [(struveMr_neg_int_eq hx).2]
  refine mul_pos (by positivity) ?_
  obtain ⟨iJ, h1, h2⟩ := struveMI_parts x
  have iK : IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))) volume 0 1 :=
    Continuous.intervalIntegrable ((continuous_id.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num))).mul (by fun_prop)) _ _
  have iE : IntervalIntegrable (fun t : ℝ => t * Real.exp (-(x * t))) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hE := (integral_exp_neg_mul_01 hx).2
  set J := ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-(x * t))
  set K := ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (1 / 2 : ℝ) * Real.exp (-(x * t))
  set E := ∫ t in (0 : ℝ)..1, t * Real.exp (-(x * t))
  have h3 : 4 * K ≤ J + 3 * E := by
    simp only [K, J, E]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iJ (iE.const_mul 3)]
    refine intervalIntegral.integral_mono_on zero_le_one (iK.const_mul 4) (iJ.add (iE.const_mul 3)) fun t ht => ?_
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1 : (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0 (by nlinarith [ht.1]) (by norm_num)
    have h2 : 4 * (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ (1 - t ^ 2) ^ (-(1 / 2) : ℝ) + 3 := by
      rcases h0.eq_or_lt with h3 | h3
      · rw [← h3, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
      · have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h3 (by nlinarith [ht.1]) (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
        linarith
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg ht.1 (Real.exp_pos (-(x * t))).le)
    linarith
  have h4 : 3 * E < 3 / x ^ 2 := by
    rw [hE, mul_div_assoc']
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have : 0 < (1 + x) * Real.exp (-x) := by positivity
    linarith
  have e : 1 - (x + 8 / x) * struveMI (1 / 2) x + 4 / x * struveMI (-(1 / 2)) x + 3 / x ^ 2 = J - 4 * K + 3 / x ^ 2 := by
    have h5 : 8 / x * struveMI (1 / 2) x - 4 / x * struveMI (-(1 / 2)) x = 4 * K := by
      rw [show 8 / x * struveMI (1 / 2) x - 4 / x * struveMI (-(1 / 2)) x = 4 / x * (2 * struveMI (1 / 2) x - struveMI (-(1 / 2)) x) by ring, ← h2]; field_simp
    linear_combination -h1 - h5
  rw [e]; linarith

/-! ### Branch cuts -/

/-- `𝐇_ν` and `𝐋_ν` at the cut: from above (below) the limit at `−x` is `e^{±(ν+1)πi}` times the value at `x`. -/
theorem struveH_cut (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (Tendsto (struveH ν) (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (cexp ((ν + 1) * π * I) * struveH ν x)) ∧
      Tendsto (struveH ν) (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (cexp (-((ν + 1) * π * I)) * struveH ν x))) ∧
    (Tendsto (struveL ν) (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (cexp ((ν + 1) * π * I) * struveL ν x)) ∧
      Tendsto (struveL ν) (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (cexp (-((ν + 1) * π * I)) * struveL ν x))) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  obtain ⟨dH, dL, -⟩ := differentiable_struveL ν
  have hE (s : ℂ) (hs : s * s = 1) (w : ℂ) : cexp (w + s * π * I) ^ 2 = cexp w ^ 2 := by
    have : s = 1 ∨ s = -1 := mul_self_eq_one_iff.1 hs
    rcases this with rfl | rfl
    · rw [one_mul, Complex.exp_add_pi_mul_I, neg_sq]
    · rw [show w + -1 * π * I = w - π * I by ring, Complex.exp_sub_pi_mul_I, neg_sq]
  have eH (s : ℂ) (hs : s * s = 1) : struveHL ν (Real.log x + s * π * I) = cexp (s * ((ν + 1) * π * I)) * struveH ν x := by
    rw [← (struveL_log ν hx0).1, ← ofReal_log hx.le, struveHL, struveHL, hE s hs, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have eL (s : ℂ) (hs : s * s = 1) : struveLL ν (Real.log x + s * π * I) = cexp (s * ((ν + 1) * π * I)) * struveL ν x := by
    rw [← (struveL_log ν hx0).2.1, ← ofReal_log hx.le, struveLL, struveLL, hE s hs, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have h1 := tendsto_cut_of_log dH.continuous (f := struveH ν) (fun z hz => (struveL_log ν hz).1.symm) hx
  have h2 := tendsto_cut_of_log dL.continuous (f := struveL ν) (fun z hz => (struveL_log ν hz).2.1.symm) hx
  have p1 := eH 1 (by norm_num); have p2 := eH (-1) (by norm_num)
  have q1 := eL 1 (by norm_num); have q2 := eL (-1) (by norm_num)
  rw [one_mul, one_mul] at p1 q1
  rw [neg_one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] at p2 q2
  rw [p1, p2] at h1; rw [q1, q2] at h2
  exact ⟨h1, h2⟩

/-- Approach to `−x` from above. -/
theorem tendsto_above (x : ℝ) : Tendsto (fun t : ℝ => -(x : ℂ) + t * I) (𝓝[>] 0) (𝓝[slitPlane ∩ {z | 0 ≤ z.im}] (-(x : ℂ))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ => -(x : ℂ) + t * I).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  exact ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using ht0.ne')), by simpa using ht0.le⟩

theorem tendsto_below' (x : ℝ) : Tendsto (fun t : ℝ => -(x : ℂ) - t * I) (𝓝[>] 0) (𝓝[slitPlane ∩ {z | z.im < 0}] (-(x : ℂ))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ => -(x : ℂ) - t * I).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  exact ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using ht0.ne')), by simpa using ht0⟩

/-- `𝐇_ν`, `𝐋_ν`, `ν ∉ ℤ`, have no limit at `−x` in the cut plane, where `𝐇_ν(x) ≠ 0` (`𝐋_ν(x) ≠ 0`). -/
theorem struve_no_limit_at_cut {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {x : ℝ} (hx : 0 < x) :
    (struveH ν x ≠ 0 → ∀ c, ¬Tendsto (struveH ν) (𝓝[slitPlane] (-(x : ℂ))) (𝓝 c)) ∧
    (struveL ν x ≠ 0 → ∀ c, ¬Tendsto (struveL ν) (𝓝[slitPlane] (-(x : ℂ))) (𝓝 c)) := by
  have hne : cexp ((ν + 1) * π * I) ≠ cexp (-((ν + 1) * π * I)) := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h1 : (ν + 1 - n) * (2 * π * I) = 0 := by linear_combination hn
    have h2 := (mul_eq_zero.1 h1).resolve_right hπ
    exact hν (n - 1) (by push_cast; linear_combination h2)
  have key {f : ℂ → ℂ} {v : ℂ} (hv : v ≠ 0) (h1 : Tendsto f (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (cexp ((ν + 1) * π * I) * v)))
      (h2 : Tendsto f (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (cexp (-((ν + 1) * π * I)) * v))) (c : ℂ) : ¬Tendsto f (𝓝[slitPlane] (-(x : ℂ))) (𝓝 c) := by
    intro h
    have a1 := tendsto_nhds_unique ((h.mono_left (nhdsWithin_mono _ inter_subset_left)).comp (tendsto_above x))
      ((h1.mono_left (nhdsWithin_mono _ inter_subset_right)).comp (tendsto_above x))
    have a2 := tendsto_nhds_unique ((h.mono_left (nhdsWithin_mono _ inter_subset_left)).comp (tendsto_below' x))
      ((h2.mono_left (nhdsWithin_mono _ inter_subset_right)).comp (tendsto_below' x))
    exact hne (mul_right_cancel₀ hv (a1.symm.trans a2))
  obtain ⟨⟨a, b⟩, c, d⟩ := struveH_cut ν hx
  exact ⟨fun hv => key hv a b, fun hv => key hv c d⟩

/-- `𝐇_ν`, `𝐋_ν`, `ν ∉ ℤ`, are discontinuous at `−x`, where `𝐇_ν(x) ≠ 0` (`𝐋_ν(x) ≠ 0`). -/
theorem struve_not_continuousAt_cut {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {x : ℝ} (hx : 0 < x) :
    (struveH ν x ≠ 0 → ¬ContinuousAt (struveH ν) (-(x : ℂ))) ∧ (struveL ν x ≠ 0 → ¬ContinuousAt (struveL ν) (-(x : ℂ))) := by
  obtain ⟨h1, h2⟩ := struve_no_limit_at_cut hν hx
  exact ⟨fun hv hc => h1 hv _ (hc.tendsto.mono_left nhdsWithin_le_nhds), fun hv hc => h2 hv _ (hc.tendsto.mono_left nhdsWithin_le_nhds)⟩

theorem neg_half_not_int (n : ℤ) : (-1 / 2 : ℂ) ≠ n := fun h => by
  have h1 : ((-1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have := Int.cast_injective h1; omega

/-- `f(z) = (2/(πz))^{½}g(z)` with `g` continuous, `g(−x) ≠ 0`, is discontinuous at `−x`. -/
theorem half_odd_not_continuousAt {f g : ℂ → ℂ} (hg : Continuous g) (hf : ∀ z ∈ slitPlane, f z = (2 / (π * z)) ^ (1 / 2 : ℂ) * g z) {x : ℝ} (hx : 0 < x)
    (hgx : g (-(x : ℂ)) ≠ 0) : ¬ContinuousAt f (-(x : ℂ)) := by
  intro hc
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsh : Complex.sinh (x : ℂ) ≠ 0 := by rw [← ofReal_sinh]; exact ofReal_ne_zero.2 (Real.sinh_pos_iff.2 hx).ne'
  have hL : struveL (-1 / 2) x ≠ 0 := by
    rw [(dlmf_11_4_6 (ofReal_mem_slitPlane hx)).2]
    refine mul_ne_zero (fun h => ?_) hsh
    exact div_ne_zero two_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hx0) ((cpow_eq_zero_iff _ _).1 h).1
  have h1 : Tendsto (fun z => f z / g z * Complex.sinh z) (𝓝[slitPlane] (-(x : ℂ))) (𝓝 (f (-x) / g (-x) * Complex.sinh (-x))) :=
    ((hc.div hg.continuousAt hgx).mul Complex.continuous_sinh.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine (struve_no_limit_at_cut neg_half_not_int hx).2 hL _ (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hgx)] with z hz hgz
  rw [hf z hz, (dlmf_11_4_6 hz).2, mul_div_cancel_right₀ _ hgz]

/-- **Figures 11.3.9, 11.3.10, 11.3.19, 11.3.20**: on the whole negative real axis `𝐊_½`, `𝐋_½` and `𝐌_½` are discontinuous; so is `𝐇_½` where `cos x ≠ 1`. -/
theorem struve_half_not_continuousAt_cut {x : ℝ} (hx : 0 < x) : ¬ContinuousAt (struveK (1 / 2)) (-(x : ℂ)) ∧ ¬ContinuousAt (struveL (1 / 2)) (-(x : ℂ)) ∧
    ¬ContinuousAt (struveM (1 / 2)) (-(x : ℂ)) ∧ (Real.cos x ≠ 1 → ¬ContinuousAt (struveH (1 / 2)) (-(x : ℂ))) := by
  have hY {z : ℂ} (hz : z ∈ slitPlane) : besselY (1 / 2) z = -((2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.cos z) := by rw [← (dlmf_10_16_1 hz).2.2, neg_neg]
  have hI {z : ℂ} (hz : z ∈ slitPlane) : besselI (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * Complex.sinh z := by
    have h := (struve_neg_half_odd 0 (slitPlane_ne_zero hz)).2
    rw [Nat.cast_zero, neg_zero, zero_sub, zero_add, show (-(1 / 2) : ℂ) = -1 / 2 by ring, (dlmf_11_4_6 hz).2] at h
    exact h.symm
  have hch : Complex.cosh (-(x : ℂ)) - 1 ≠ 0 := by
    rw [Complex.cosh_neg, ← ofReal_cosh, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.2 (sub_pos.2 (Real.one_lt_cosh.2 hx.ne')).ne'
  have hM : Complex.exp (-(-(x : ℂ))) - 1 ≠ 0 := by
    rw [neg_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.2 (sub_pos.2 (Real.one_lt_exp_iff.2 hx)).ne'
  refine ⟨half_odd_not_continuousAt (g := fun _ => 1) continuous_const (fun z hz => ?_) hx one_ne_zero,
    half_odd_not_continuousAt (g := fun z => Complex.cosh z - 1) (by fun_prop) (fun z hz => (dlmf_11_4_5 hz).2) hx hch,
    half_odd_not_continuousAt (g := fun z => Complex.exp (-z) - 1) (by fun_prop) (fun z hz => ?_) hx hM,
    fun h => half_odd_not_continuousAt (g := fun z => 1 - Complex.cos z) (by fun_prop) (fun z hz => (dlmf_11_4_5 hz).1) hx ?_⟩
  · rw [struveK, (dlmf_11_4_5 hz).1, hY hz]; ring
  · rw [struveM, (dlmf_11_4_5 hz).2, hI hz, ← Complex.cosh_sub_sinh]; ring
  · rw [Complex.cos_neg, ← ofReal_cos, ← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)

end Azurite.DLMF
