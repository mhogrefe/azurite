/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section5

@[expose] public section

/-!
# DLMF §11.3 Graphics: `𝐊_ν(x)` and `𝐌_ν(x)` for `x > 0`

What Figures 11.3.2, 11.3.4, 11.3.6 (`𝐊_ν`) and 11.3.14, 11.3.18 (`𝐌_ν`) show, from 11.5.2 and 11.5.4. With `c_ν = 2/(√πΓ(ν + ½))`,
`𝐊_ν(x) = c_ν(½x)^ν∫₀^∞e^{−xt}(1 + t²)^{ν−½}dt` for all real `ν` (`struveK_ofReal`), so:

* `𝐊_ν(x)` has the sign of `Γ(ν + ½)` (`struveKr_sign`): positive for `ν > −½`, then alternating in the intervals between `−½, −3/2, …`, where
  `𝐊_ν ≡ 0`;
* `|𝐊_ν(x)|` is strictly decreasing for `ν ≤ 1` (`struveKr_strictAntiOn`), tends to `∞` as `x → 0+` (`tendsto_struveKr_zero`), and
  `𝐊_ν(x) ∼ (½x)^{ν−1}/(√πΓ(ν + ½))` as `x → ∞` (`tendsto_struveKr_atTop`): the limit is `0` for `ν < 1`, `2/π` for `ν = 1`, `∞` for `ν > 1`.
* For `ν > −½`: `𝐌_ν(x) < 0` (`struveMr_neg`), `𝐌_ν` is strictly increasing for `ν ≤ 0` and strictly decreasing for `ν ≥ 1`, and
  `𝐌_ν(x) ∼ −(½x)^{ν−1}/(√πΓ(ν + ½))` as `x → ∞`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `𝐊_ν(x)`, `x > 0`, `ν` real. -/
noncomputable def struveKr (ν x : ℝ) : ℝ := (struveK ν x).re
/-- `𝐌_ν(x)`, `x > 0`, `ν` real. -/
noncomputable def struveMr (ν x : ℝ) : ℝ := (struveM ν x).re

/-- `∫₀^∞e^{−xt}(1 + t²)^adt`. -/
noncomputable def struveKI (a x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), (1 + t ^ 2) ^ a * Real.exp (-(x * t))
/-- `∫₀¹e^{−xt}(1 − t²)^adt`. -/
noncomputable def struveMI (a x : ℝ) : ℝ := ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ 2) ^ a * Real.exp (-(x * t))

theorem struve_half_cpow (ν : ℝ) {x : ℝ} (hx : 0 < x) : (1 / 2 * (x : ℂ)) ^ (ν : ℂ) = (((x / 2) ^ ν : ℝ) : ℂ) := by
  rw [ofReal_cpow (by positivity)]; congr 1; push_cast; ring

theorem Gamma_half_ofReal (ν : ℝ) : Gamma ((ν : ℂ) + 1 / 2) = ((Real.Gamma (ν + 1 / 2) : ℝ) : ℂ) := by
  rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring

theorem struveK_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) : struveK ν x = ((struveKr ν x : ℝ) : ℂ) ∧
    struveKr ν x = 2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x) := by
  have h := dlmf_11_5_2 (ν : ℂ) (z := (x : ℂ)) (by simpa using hx)
  have e : ∫ t in Ioi (0 : ℝ), cexp (-((x : ℂ) * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) = ((struveKI (ν - 1 / 2) x : ℝ) : ℂ) := by
    rw [struveKI, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [ofReal_mul, ofReal_cpow (by positivity)]; push_cast; ring
  rw [e, struve_half_cpow ν hx, Gamma_half_ofReal] at h
  have h' : struveK ν x = ((2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x) : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  have h2 : struveKr ν x = 2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x) := by rw [struveKr, h', ofReal_re]
  exact ⟨by rw [h2]; exact h', h2⟩

theorem struveM_ofReal {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) : struveM ν x = ((struveMr ν x : ℝ) : ℂ) ∧
    struveMr ν x = -(2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveMI (ν - 1 / 2) x)) := by
  have h := dlmf_11_5_4 (ν := (ν : ℂ)) (by simpa using hν) (z := (x : ℂ)) (ofReal_ne_zero.2 hx.ne')
  have e : ∫ t in (0 : ℝ)..1, cexp (-((x : ℂ) * t)) * ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) = ((struveMI (ν - 1 / 2) x : ℝ) : ℂ) := by
    rw [struveMI, ← integral_complex_ofReal, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [ofReal_mul, ofReal_cpow (by nlinarith [ht.1, ht.2])]; push_cast; ring
  rw [e, struve_half_cpow ν hx, Gamma_half_ofReal] at h
  have h' : struveM ν x = ((-(2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveMI (ν - 1 / 2) x)) : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  have h2 : struveMr ν x = -(2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveMI (ν - 1 / 2) x)) := by rw [struveMr, h', ofReal_re]
  exact ⟨by rw [h2]; exact h', h2⟩

/-! ### Signs -/

/-- Strict comparison of integrals over an interval. -/
theorem setIntegral_lt_of_lt {s : Set ℝ} (hs : MeasurableSet s) (hv : 0 < volume s) {f g : ℝ → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (h : ∀ t ∈ s, f t < g t) : ∫ t in s, f t < ∫ t in s, g t := by
  have hi := hg.sub hf
  have h1 : 0 < ∫ t in s, (g t - f t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem hs).mono fun t ht => (sub_pos.2 (h t ht)).le) hi]
    have : s ⊆ Function.support fun t => g t - f t := fun t ht => (sub_pos.2 (h t ht)).ne'
    rwa [inter_eq_right.2 this]
  rw [integral_sub hg hf] at h1; linarith

theorem volume_Ioi_pos (a : ℝ) : 0 < volume (Ioi a) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
theorem volume_Ioo_pos {a b : ℝ} (h : a < b) : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith

theorem struveKI_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < struveKI a x := by
  have h := setIntegral_lt_of_lt measurableSet_Ioi (volume_Ioi_pos 0) (f := fun _ => 0) (integrable_zero ℝ ℝ _)
    (integrableOn_one_add_sq_rpow_mul_exp a hx) fun t _ => by positivity
  rwa [integral_zero] at h

theorem integrableOn_struveMI {a : ℝ} (ha : -1 < a) (x : ℝ) : IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ a * Real.exp (-(x * t))) (Ioc 0 1) := by
  have h := (intervalIntegrable_one_sub_sq_rpow ha).mul_continuousOn (g := fun t => Real.exp (-(x * t))) (by fun_prop)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h

theorem struveMI_eq_Ioo (a x : ℝ) : struveMI a x = ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ a * Real.exp (-(x * t)) := integral_Ioc_eq_integral_Ioo

theorem struveMI_pos {a : ℝ} (ha : -1 < a) (x : ℝ) : 0 < struveMI a x := by
  rw [struveMI_eq_Ioo]
  have h := setIntegral_lt_of_lt measurableSet_Ioo (volume_Ioo_pos one_pos) (f := fun _ => 0) (integrable_zero ℝ ℝ _)
    ((integrableOn_struveMI ha x).mono_set Ioo_subset_Ioc_self) fun t ht => by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  rwa [integral_zero] at h

/-- **Figures 11.3.2, 11.3.4, 11.3.6**: `𝐊_ν(x)` has the sign of `Γ(ν + ½)`, for every real `ν ≠ −½, −3/2, …`. -/
theorem struveKr_sign {ν : ℝ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {x : ℝ} (hx : 0 < x) : 0 < Real.Gamma (ν + 1 / 2) * struveKr ν x := by
  have hG := Real.Gamma_ne_zero hν
  have hI := struveKI_pos (ν - 1 / 2) hx
  have hπ := Real.pi_pos
  rw [(struveK_ofReal ν hx).2]
  have e : Real.Gamma (ν + 1 / 2) * (2 / (√π * Real.Gamma (ν + 1 / 2)) * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x)) =
      2 / √π * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x) := by
    generalize Real.Gamma (ν + 1 / 2) = G at hG ⊢; field_simp
  rw [e]; positivity

theorem struveKr_pos {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) : 0 < struveKr ν x := by
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have h := struveKr_sign (ν := ν) (fun n h => by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                                  linarith) hx
  exact pos_of_mul_pos_right h hG.le

/-- **Figures 11.3.14, 11.3.18**: `𝐌_ν(x) < 0`, `ν > −½`. -/
theorem struveMr_neg {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) : struveMr ν x < 0 := by
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have hI := struveMI_pos (a := ν - 1 / 2) (by linarith) x
  have hπ := Real.pi_pos
  rw [(struveM_ofReal hν hx).2, neg_lt_zero]; positivity

/-! ### Monotonicity -/

theorem struveKI_strictAnti (a : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : struveKI a y < struveKI a x :=
  setIntegral_lt_of_lt measurableSet_Ioi (volume_Ioi_pos 0) (integrableOn_one_add_sq_rpow_mul_exp a (hx.trans hxy))
    (integrableOn_one_add_sq_rpow_mul_exp a hx) fun t ht => by
      have ht0 : (0 : ℝ) < t := ht
      have h : 0 < (1 + t ^ 2) ^ a := by positivity
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) h

/-- `∫₀^∞e^{−xt}(1 + t²)^adt = x^{−1}∫₀^∞e^{−s}(1 + s²/x²)^ads`. -/
theorem struveKI_scale (a : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => (1 + (s / x) ^ 2) ^ a * Real.exp (-s)) (Ioi 0) ∧
    x * struveKI a x = ∫ s in Ioi (0 : ℝ), (1 + (s / x) ^ 2) ^ a * Real.exp (-s) := by
  have hsub := integral_comp_mul_left_Ioi (fun s : ℝ => (1 + (s / x) ^ 2) ^ a * Real.exp (-s)) 0 hx
  have hint := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => (1 + (s / x) ^ 2) ^ a * Real.exp (-s)) 0 hx).1
  simp only [mul_div_cancel_left₀ _ hx.ne', mul_zero] at hsub hint
  refine ⟨hint (integrableOn_one_add_sq_rpow_mul_exp a hx), ?_⟩
  rw [struveKI, hsub, smul_eq_mul, mul_inv_cancel_left₀ hx.ne']

/-- **Figures 11.3.2, 11.3.4**: `|𝐊_ν(x)|` is strictly decreasing on `(0, ∞)` for `ν ≤ 1`, `ν ≠ −½, −3/2, …`; the sign is that of `Γ(ν + ½)`. -/
theorem struveKr_strictAntiOn {ν : ℝ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) (hν1 : ν ≤ 1) :
    StrictAntiOn (fun x => Real.Gamma (ν + 1 / 2) * struveKr ν x) (Ioi 0) := by
  have hG := Real.Gamma_ne_zero hν
  have hπ := Real.pi_pos
  -- `x^ν∫…` decreases
  have key : ∀ x y : ℝ, 0 < x → x < y → (y / 2) ^ ν * struveKI (ν - 1 / 2) y < (x / 2) ^ ν * struveKI (ν - 1 / 2) x := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans hxy
    have hIx := struveKI_pos (ν - 1 / 2) hx
    have hIy := struveKI_pos (ν - 1 / 2) hy
    have hdiv (x : ℝ) : (x / 2) ^ ν = x ^ ν / 2 ^ ν ∨ x < 0 := by
      rcases le_or_gt 0 x with h | h
      · exact Or.inl (Real.div_rpow h two_pos.le ν)
      · exact Or.inr h
    rcases le_or_gt ν 0 with h0 | h0
    · calc _ < (y / 2) ^ ν * struveKI (ν - 1 / 2) x := mul_lt_mul_of_pos_left (struveKI_strictAnti _ hx hxy) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h0) hIx.le
    · obtain ⟨ix, ex⟩ := struveKI_scale (ν - 1 / 2) hx
      obtain ⟨iy, ey⟩ := struveKI_scale (ν - 1 / 2) hy
      rw [(hdiv x).resolve_right (by linarith), (hdiv y).resolve_right (by linarith), div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      rcases le_or_gt (1 / 2) ν with h1 | h1
      · -- `x^{ν−1}·∫e^{−s}(1 + s²/x²)^{ν−½}ds`
        have e (x : ℝ) (hx : 0 < x) : x ^ ν * struveKI (ν - 1 / 2) x = x ^ (ν - 1) * (x * struveKI (ν - 1 / 2) x) := by
          rw [Real.rpow_sub_one hx.ne']; field_simp
        rw [e x hx, e y hy, ex, ey]
        have hle (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : (1 + (s / y) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) ≤ (1 + (s / x) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
          have hs0 : (0 : ℝ) < s := hs
          gcongr
        have hJ : ∫ s in Ioi (0 : ℝ), (1 + (s / y) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) ≤ ∫ s in Ioi (0 : ℝ), (1 + (s / x) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) :=
          setIntegral_mono_on iy ix measurableSet_Ioi hle
        have hJy : 0 < ∫ s in Ioi (0 : ℝ), (1 + (s / y) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by rw [← ey]; positivity
        rcases hν1.lt_or_eq with h2 | h2
        · calc _ < x ^ (ν - 1) * _ := mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) hJy
            _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)
        · rw [h2] at iy ix ⊢
          rw [sub_self, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
          refine setIntegral_lt_of_lt measurableSet_Ioi (volume_Ioi_pos 0) iy ix fun s hs => ?_
          have hs0 : (0 : ℝ) < s := hs
          refine mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)) (Real.exp_pos _)
          have : s / y < s / x := div_lt_div_of_pos_left hs0 hx hxy
          gcongr
      · -- `x^{−ν}·∫e^{−s}(x² + s²)^{ν−½}ds`
        have e (x : ℝ) (hx : 0 < x) : x ^ ν * struveKI (ν - 1 / 2) x = x ^ (-ν) * ∫ s in Ioi (0 : ℝ), (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
          have h2 : ∫ s in Ioi (0 : ℝ), (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) = x ^ (2 * ν - 1) * (x * struveKI (ν - 1 / 2) x) := by
            rw [(struveKI_scale _ hx).2, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
            have e1 : x ^ 2 + s ^ 2 = x ^ 2 * (1 + (s / x) ^ 2) := by field_simp
            rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
              show ((2 : ℕ) : ℝ) * (ν - 1 / 2) = 2 * ν - 1 by push_cast; ring, mul_assoc]
          have e2 : x ^ (-ν) * x ^ (2 * ν - 1) * x = x ^ ν := by
            rw [← Real.rpow_add hx, ← Real.rpow_add_one hx.ne']; congr 1; ring
          rw [h2, ← e2]; ring
        have hint (x : ℝ) (hx : 0 < x) : IntegrableOn (fun s : ℝ => (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s)) (Ioi 0) := by
          refine ((struveKI_scale (ν - 1 / 2) hx).1.const_mul ((x ^ 2) ^ (ν - 1 / 2))).congr (Eventually.of_forall fun s => ?_)
          simp only
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]; congr 2; field_simp
        rw [e x hx, e y hy]
        have hJ : ∫ s in Ioi (0 : ℝ), (y ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) ≤ ∫ s in Ioi (0 : ℝ), (x ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
          refine setIntegral_mono_on (hint y hy) (hint x hx) measurableSet_Ioi fun s hs => ?_
          have hs0 : (0 : ℝ) < s := hs
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)) (Real.exp_pos _).le
        have hJy : 0 < ∫ s in Ioi (0 : ℝ), (y ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
          have := e y hy
          have h3 : 0 < y ^ (-ν) * ∫ s in Ioi (0 : ℝ), (y ^ 2 + s ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by rw [← this]; positivity
          exact pos_of_mul_pos_right h3 (by positivity)
        calc _ < x ^ (-ν) * _ := mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) hJy
          _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)
  intro x hx y hy hxy
  have e (x : ℝ) (hx : 0 < x) : Real.Gamma (ν + 1 / 2) * struveKr ν x = 2 / √π * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x) := by
    rw [(struveK_ofReal ν hx).2]; generalize Real.Gamma (ν + 1 / 2) = G at hG ⊢; field_simp
  simp only [e x hx, e y hy]
  exact mul_lt_mul_of_pos_left (key x y hx hxy) (by positivity)

/-- **Figure 11.3.14**: `𝐌_ν` is strictly increasing on `(0, ∞)` for `−½ < ν ≤ 0` and strictly decreasing for `ν ≥ 1`. -/
theorem struveMr_mono {ν : ℝ} (hν : -1 / 2 < ν) : (ν ≤ 0 → StrictMonoOn (struveMr ν) (Ioi 0)) ∧ (1 ≤ ν → StrictAntiOn (struveMr ν) (Ioi 0)) := by
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have hπ := Real.pi_pos
  have hc : 0 < 2 / (√π * Real.Gamma (ν + 1 / 2)) := by positivity
  have ha : -1 < ν - 1 / 2 := by linarith
  constructor
  · intro h0 x hx y hy hxy
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    rw [(struveM_ofReal hν hx0).2, (struveM_ofReal hν hy0).2, neg_lt_neg_iff]
    refine mul_lt_mul_of_pos_left ?_ hc
    have h1 : struveMI (ν - 1 / 2) y < struveMI (ν - 1 / 2) x := by
      rw [struveMI_eq_Ioo, struveMI_eq_Ioo]
      refine setIntegral_lt_of_lt measurableSet_Ioo (volume_Ioo_pos one_pos) ((integrableOn_struveMI ha y).mono_set Ioo_subset_Ioc_self)
        ((integrableOn_struveMI ha x).mono_set Ioo_subset_Ioc_self) fun t ht => ?_
      have h2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith [ht.1])) (by positivity)
    calc _ < (y / 2) ^ ν * struveMI (ν - 1 / 2) x := mul_lt_mul_of_pos_left h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h0) (struveMI_pos ha x).le
  · intro h1 x hx y hy hxy
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    rw [(struveM_ofReal hν hx0).2, (struveM_ofReal hν hy0).2, neg_lt_neg_iff]
    refine mul_lt_mul_of_pos_left ?_ hc
    -- `x∫₀¹e^{−xt}(1 − t²)^adt = ∫₀ˣe^{−s}(1 − s²/x²)^ads`
    have hsc (x : ℝ) (hx : 0 < x) : x * struveMI (ν - 1 / 2) x = ∫ s in Ioc 0 x, (1 - (s / x) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
      have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun s : ℝ => (1 - (s / x) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s)) hx.ne'
      simp only [mul_div_cancel_left₀ _ hx.ne', mul_zero, mul_one] at h
      rw [struveMI, ← intervalIntegral.integral_of_le zero_le_one, h, smul_eq_mul, mul_inv_cancel_left₀ hx.ne', intervalIntegral.integral_of_le hx.le]
    have hcont (x : ℝ) : Continuous fun s : ℝ => (1 - (s / x) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) :=
      (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)).mul (by fun_prop)
    have h2 : x * struveMI (ν - 1 / 2) x < y * struveMI (ν - 1 / 2) y := by
      rw [hsc x hx0, hsc y hy0]
      have i1 := ((hcont x).integrableOn_Icc (μ := volume) (a := 0) (b := x)).mono_set Ioc_subset_Icc_self
      have i2 := ((hcont y).integrableOn_Icc (μ := volume) (a := 0) (b := y)).mono_set Ioc_subset_Icc_self
      have hsubs : Ioc 0 x ⊆ Ioc 0 y := Ioc_subset_Ioc_right hxy.le
      calc _ < ∫ s in Ioc 0 x, (1 - (s / y) ^ 2) ^ (ν - 1 / 2) * Real.exp (-s) := by
            refine setIntegral_lt_of_lt measurableSet_Ioc (by rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith) i1 (i2.mono_set hsubs) fun s hs => ?_
            have hs1 : s / x ≤ 1 := (div_le_one hx0).2 hs.2
            have hs2 : s / y < s / x := div_lt_div_of_pos_left hs.1 hx0 hxy
            have hs3 : 0 < s / y := div_pos hs.1 hy0
            exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (by nlinarith) (by nlinarith) (by linarith)) (Real.exp_pos _)
        _ ≤ _ := setIntegral_mono_set i2 ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
            have hs1 : s / y ≤ 1 := (div_le_one hy0).2 hs.2
            have hs3 : 0 < s / y := div_pos hs.1 hy0
            have : 0 ≤ 1 - (s / y) ^ 2 := by nlinarith
            simp only [Pi.zero_apply]; positivity) (Eventually.of_forall fun t h => hsubs h)
    have e (x : ℝ) (hx : 0 < x) : (x / 2) ^ ν * struveMI (ν - 1 / 2) x = (x / 2) ^ (ν - 1) / 2 * (x * struveMI (ν - 1 / 2) x) := by
      rw [Real.rpow_sub_one (by positivity : x / 2 ≠ 0)]; field_simp
    rw [e x hx0, e y hy0]
    have hMy := struveMI_pos ha y
    calc _ < (x / 2) ^ (ν - 1) / 2 * (y * struveMI (ν - 1 / 2) y) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ ≤ _ := by
        have : (x / 2) ^ (ν - 1) ≤ (y / 2) ^ (ν - 1) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        gcongr

/-! ### Limits -/

/-- `x∫₀^∞e^{−xt}(1 + t²)^adt → 1` as `x → ∞`. -/
theorem tendsto_mul_struveKI (a : ℝ) : Tendsto (fun x => x * struveKI a x) atTop (𝓝 1) := by
  have hone : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by simpa using integral_exp_neg_Ioi_zero
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ))) (l := atTop)
    (F := fun x s => (1 + (s / x) ^ 2) ^ a * Real.exp (-s)) (f := fun s => Real.exp (-s)) (fun s => (1 + s ^ 2) ^ |a| * Real.exp (-(1 * s)))
    (Eventually.of_forall fun x => Continuous.aestronglyMeasurable
      ((Continuous.rpow_const (by fun_prop) fun s => Or.inl (show (1 + (s / x) ^ 2 : ℝ) ≠ 0 by positivity)).mul (by fun_prop)))
    (by
      filter_upwards [eventually_ge_atTop 1] with x hx
      refine Eventually.of_forall fun s => ?_
      have h1 : (1 : ℝ) ≤ 1 + (s / x) ^ 2 := by nlinarith [sq_nonneg (s / x)]
      have h2 : (s / x) ^ 2 ≤ s ^ 2 := by rw [div_pow]; exact div_le_self (sq_nonneg s) (one_le_pow₀ hx)
      rw [Real.norm_of_nonneg (by positivity), one_mul]
      gcongr
      calc (1 + (s / x) ^ 2) ^ a ≤ (1 + (s / x) ^ 2) ^ |a| := Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self a)
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg a))
    (integrableOn_one_add_sq_rpow_mul_exp |a| one_pos)
    (Eventually.of_forall fun s => by
      have h1 : Tendsto (fun x : ℝ => 1 + (s / x) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) := ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).const_add 1
      have h2 := (h1.rpow_const (p := a) (Or.inl (by norm_num))).mul_const (Real.exp (-s))
      simpa using h2)
  rw [hone] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using (struveKI_scale a hx).2.symm

/-- `x∫₀¹e^{−xt}(1 − t²)^adt → 1` as `x → ∞`, `a > −1`. -/
theorem tendsto_mul_struveMI {a : ℝ} (ha : -1 < a) : Tendsto (fun x => x * struveMI a x) atTop (𝓝 1) := by
  have hone : ∫ s in Ioi (0 : ℝ), Real.exp (-s) = 1 := by simpa using integral_exp_neg_Ioi_zero
  have hexp1 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) := by simpa using integrableOn_exp_neg_Ioi 0
  -- `t ≤ ½`
  set F : ℝ → ℝ → ℝ := fun x s => (Ioc 0 (x / 2)).indicator (fun s => (1 - (s / x) ^ 2) ^ a * Real.exp (-s)) s
  set K := max 1 ((3 / 4 : ℝ) ^ a)
  have hK : 0 < K := lt_max_of_lt_left one_pos
  have hF : Tendsto (fun x => ∫ s in Ioi (0 : ℝ), F x s) atTop (𝓝 1) := by
    rw [← hone]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => K * Real.exp (-s)) (Eventually.of_forall fun x => ?_) ?_ (hexp1.const_mul K) ?_
    · exact (Measurable.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc
    · filter_upwards [eventually_gt_atTop 0] with x hx
      refine Eventually.of_forall fun s => ?_
      simp only [F]
      by_cases hs : s ∈ Ioc 0 (x / 2)
      · rw [indicator_of_mem hs]
        have h1 : 0 < s / x := div_pos hs.1 hx
        have h2 : s / x ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith [hs.2]
        have h3 : (3 / 4 : ℝ) ≤ 1 - (s / x) ^ 2 := by nlinarith
        have h4 : 1 - (s / x) ^ 2 ≤ 1 := by nlinarith
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        rcases le_total 0 a with h | h
        · exact (Real.rpow_le_one (by linarith) h4 h).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h3 h).trans (le_max_right _ _)
      · rw [indicator_of_notMem hs, norm_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : (0 : ℝ) < s := hs
      have h1 : Tendsto (fun x : ℝ => 1 - (s / x) ^ 2) atTop (𝓝 (1 - 0 ^ 2)) := ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).const_sub 1
      have h2 := (h1.rpow_const (p := a) (Or.inl (by norm_num))).mul_const (Real.exp (-s))
      have h3 : Tendsto (fun x : ℝ => (1 - (s / x) ^ 2) ^ a * Real.exp (-s)) atTop (𝓝 (Real.exp (-s))) := by simpa using h2
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * s)] with x hx
      simp only [F]
      rw [indicator_of_mem (show s ∈ Ioc 0 (x / 2) from ⟨hs0, by linarith⟩)]
  -- `t ≥ ½`
  set M := ∫ t in Ioc (0 : ℝ) 1, (1 - t ^ 2) ^ a * Real.exp (-(0 * t))
  have hG : Tendsto (fun x : ℝ => ∫ t in Ioc (1 / 2 : ℝ) 1, x * ((1 - t ^ 2) ^ a * Real.exp (-(x * t)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x * Real.exp (-(x / 2)) * M) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))
      have h2 := (h1.const_mul 2).mul_const M
      rw [mul_zero, zero_mul] at h2
      refine h2.congr fun x => ?_
      simp only [Function.comp_apply, id, pow_one]; ring
    have hpos (t : ℝ) (ht : t ∈ Ioc (1 / 2 : ℝ) 1) : 0 ≤ (1 - t ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) a
    have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (by norm_num)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg hx (mul_nonneg (hpos t ht) (Real.exp_pos _).le)
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have i0 := integrableOn_struveMI ha 0
      calc _ ≤ ∫ t in Ioc (1 / 2 : ℝ) 1, x * Real.exp (-(x / 2)) * ((1 - t ^ 2) ^ a * Real.exp (-(0 * t))) := by
            refine setIntegral_mono_on (((integrableOn_struveMI ha x).mono_set hsub).const_mul x) ((i0.mono_set hsub).const_mul _) measurableSet_Ioc
              fun t ht => ?_
            have h1 : Real.exp (-(x * t)) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by nlinarith [ht.1])
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx (hpos t ht))
            rw [zero_mul, neg_zero, Real.exp_zero, mul_one]; linarith
        _ = x * Real.exp (-(x / 2)) * ∫ t in Ioc (1 / 2 : ℝ) 1, (1 - t ^ 2) ^ a * Real.exp (-(0 * t)) := integral_const_mul _ _
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hx (Real.exp_pos _).le)
            exact setIntegral_mono_set i0 ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
              mul_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) a) (Real.exp_pos _).le) (Eventually.of_forall fun t h => hsub h)
  have h := hF.add hG
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hi := integrableOn_struveMI ha x
  have e1 : ∫ s in Ioi (0 : ℝ), F x s = ∫ t in Ioc (0 : ℝ) (1 / 2), x * ((1 - t ^ 2) ^ a * Real.exp (-(x * t))) := by
    simp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, integral_const_mul]
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2) (fun s : ℝ => (1 - (s / x) ^ 2) ^ a * Real.exp (-s)) hx.ne'
    simp only [mul_div_cancel_left₀ _ hx.ne', mul_zero] at h
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), h, smul_eq_mul, mul_inv_cancel_left₀ hx.ne', show x * (1 / 2) = x / 2 by ring,
      intervalIntegral.integral_of_le (by positivity)]
  rw [e1, ← setIntegral_union (by rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]) measurableSet_Ioc
    ((hi.mono_set (Ioc_subset_Ioc_right (by norm_num))).const_mul x) ((hi.mono_set (Ioc_subset_Ioc_left (by norm_num))).const_mul x),
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num), integral_const_mul]
  rfl

/-- `𝐊_ν(x) = (½x)^{ν−1}/(√πΓ(ν + ½))·(1 + o(1))`, `𝐌_ν(x) = −(½x)^{ν−1}/(√πΓ(ν + ½))·(1 + o(1))`. -/
theorem tendsto_struve_scaled (ν : ℝ) :
    Tendsto (fun x => struveKr ν x / (x / 2) ^ (ν - 1)) atTop (𝓝 (1 / (√π * Real.Gamma (ν + 1 / 2)))) ∧
    (-1 / 2 < ν → Tendsto (fun x => struveMr ν x / (x / 2) ^ (ν - 1)) atTop (𝓝 (-(1 / (√π * Real.Gamma (ν + 1 / 2)))))) := by
  have e (c I x : ℝ) (hx : 0 < x) : c * ((x / 2) ^ ν * I) / (x / 2) ^ (ν - 1) = c / 2 * (x * I) := by
    have hx2 : 0 < x / 2 := by positivity
    have h1 : (x / 2) ^ ν = (x / 2) ^ (ν - 1) * (x / 2) := by rw [Real.rpow_sub_one hx2.ne']; field_simp
    have h2 : (x / 2) ^ (ν - 1) ≠ 0 := (by positivity : 0 < (x / 2) ^ (ν - 1)).ne'
    rw [h1]; field_simp
  have e2 : 2 / (√π * Real.Gamma (ν + 1 / 2)) / 2 * 1 = 1 / (√π * Real.Gamma (ν + 1 / 2)) := by ring
  constructor
  · have h := (tendsto_mul_struveKI (ν - 1 / 2)).const_mul (2 / (√π * Real.Gamma (ν + 1 / 2)) / 2)
    rw [e2] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [(struveK_ofReal ν hx).2, e _ _ x hx]
  · intro hν
    have h := ((tendsto_mul_struveMI (a := ν - 1 / 2) (by linarith)).const_mul (2 / (√π * Real.Gamma (ν + 1 / 2)) / 2)).neg
    rw [e2] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [(struveM_ofReal hν hx).2, neg_div, e _ _ x hx]

/-- **Figures 11.3.2, 11.3.4, 11.3.14** as `x → ∞`: `𝐊_ν(x) → 0` for `ν < 1`, `𝐊_1(x) → 2/π`, `𝐊_ν(x) → ∞` for `ν > 1`; `𝐌_ν(x) → 0` for
`−½ < ν < 1`, `𝐌_1(x) → −2/π`, `𝐌_ν(x) → −∞` for `ν > 1`. -/
theorem tendsto_struveKr_atTop (ν : ℝ) :
    ((ν < 1 → Tendsto (struveKr ν) atTop (𝓝 0)) ∧ Tendsto (struveKr 1) atTop (𝓝 (2 / π)) ∧ (1 < ν → Tendsto (struveKr ν) atTop atTop)) ∧
    ((-1 / 2 < ν → ν < 1 → Tendsto (struveMr ν) atTop (𝓝 0)) ∧ Tendsto (struveMr 1) atTop (𝓝 (-(2 / π))) ∧
      (1 < ν → Tendsto (struveMr ν) atTop atBot)) := by
  have hπ := Real.pi_pos
  have hback (f : ℝ → ℝ) (μ : ℝ) : ∀ᶠ x : ℝ in atTop, f x / (x / 2) ^ (μ - 1) * (x / 2) ^ (μ - 1) = f x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_mul_cancel₀ _ (by positivity : 0 < (x / 2) ^ (μ - 1)).ne'
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hzero (h : ν < 1) : Tendsto (fun x : ℝ => (x / 2) ^ (ν - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < 1 - ν by linarith)).comp hhalf
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, neg_sub]
  have htop (h : 1 < ν) : Tendsto (fun x : ℝ => (x / 2) ^ (ν - 1)) atTop atTop := (tendsto_rpow_atTop (by linarith)).comp hhalf
  have hG1 : 1 / (√π * Real.Gamma (1 + 1 / 2)) = 2 / π := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have := Real.mul_self_sqrt hπ.le
    rw [show √π * (1 / 2 * √π) = π / 2 by linarith]; field_simp
  have hone (f : ℝ → ℝ) (c : ℝ) (h : Tendsto (fun x => f x / (x / 2) ^ ((1 : ℝ) - 1)) atTop (𝓝 c)) : Tendsto f atTop (𝓝 c) := by simpa using h
  refine ⟨⟨fun h => ?_, ?_, fun h => ?_⟩, fun h0 h => ?_, ?_, fun h => ?_⟩
  · have := (tendsto_struve_scaled ν).1.mul (hzero h)
    rw [mul_zero] at this; exact this.congr' (hback _ ν)
  · rw [← hG1]; exact hone _ _ (tendsto_struve_scaled 1).1
  · have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
    exact ((tendsto_struve_scaled ν).1.pos_mul_atTop (by positivity) (htop h)).congr' (hback _ ν)
  · have := ((tendsto_struve_scaled ν).2 h0).mul (hzero h)
    rw [mul_zero] at this; exact this.congr' (hback _ ν)
  · rw [← hG1]; exact hone _ _ ((tendsto_struve_scaled 1).2 (by norm_num))
  · have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
    exact (((tendsto_struve_scaled ν).2 (by linarith)).neg_mul_atTop (neg_lt_zero.2 (by positivity)) (htop h)).congr' (hback _ ν)

/-- **Figures 11.3.2, 11.3.4** as `x → 0+`: `|𝐊_ν(x)| → ∞`, with the sign of `Γ(ν + ½)`, `ν ≠ −½, −3/2, …`. -/
theorem tendsto_struveKr_zero {ν : ℝ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) :
    Tendsto (fun x => Real.Gamma (ν + 1 / 2) * struveKr ν x) (𝓝[>] 0) atTop := by
  have hG := Real.Gamma_ne_zero hν
  have hπ := Real.pi_pos
  set a := ν - 1 / 2
  have hx1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hpt (t : ℝ) : 0 < (1 + t ^ 2) ^ a := by positivity
  -- lower bound of the integral by an integral over a subset
  have hlow {x : ℝ} (hx : 0 < x) {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Ioi 0) :
      ∫ t in s, (1 + t ^ 2) ^ a * Real.exp (-(x * t)) ≤ struveKI a x :=
    setIntegral_mono_set (integrableOn_one_add_sq_rpow_mul_exp a hx) (Eventually.of_forall fun t => (mul_pos (hpt t) (Real.exp_pos _)).le)
      (Eventually.of_forall fun t h => hs0 h)
  have key : Tendsto (fun x => (x / 2) ^ ν * struveKI a x) (𝓝[>] 0) atTop := by
    have hrp {μ : ℝ} (hμ : μ < 0) : Tendsto (fun x : ℝ => x ^ μ) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero hμ
    rcases lt_trichotomy ν 0 with h | h | h
    · -- `∫ ≥ ∫₀¹ ≥ c`
      set c := min 1 ((2 : ℝ) ^ a) * Real.exp (-1)
      have hc : 0 < c := mul_pos (lt_min one_pos (by positivity)) (Real.exp_pos _)
      have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with x hx; exact half_pos hx⟩
        have : Tendsto (fun x : ℝ => x / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
        rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_atTop_mono' _ ?_ (((hrp h).comp hhalf).atTop_mul_const hc)
      filter_upwards [hx1] with x hx
      have hx0 : 0 < x := hx.1
      refine mul_le_mul_of_nonneg_left ?_ (by simp only [Function.comp_apply]; positivity)
      refine le_trans ?_ (hlow hx0 (s := Ioc 0 1) measurableSet_Ioc Ioc_subset_Ioi_self)
      have hi := (integrableOn_one_add_sq_rpow_mul_exp a hx0).mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
      calc c = ∫ t in Ioc (0 : ℝ) 1, c := by simp
        _ ≤ _ := by
          refine setIntegral_mono_on (by simp) hi measurableSet_Ioc fun t ht => ?_
          have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
          have h2 : 1 + t ^ 2 ≤ 2 := by nlinarith [ht.1, ht.2]
          refine mul_le_mul ?_ (Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2, hx.2])) (Real.exp_pos _).le (hpt t).le
          rcases le_total 0 a with h3 | h3
          · exact (min_le_left _ _).trans (Real.one_le_rpow h1 h3)
          · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) h2 h3)
    · -- `ν = 0`: `∫ ≥ ∫₁^{1/x}e^{−1}/(√2t)dt`
      have ha : a = -(1 / 2) := by simp only [a, h]; norm_num
      set c := Real.exp (-1) * (2 : ℝ) ^ (-(1 / 2) : ℝ)
      have hc : 0 < c := by positivity
      have hlog : Tendsto (fun x : ℝ => -Real.log x * c) (𝓝[>] 0) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const hc
      refine tendsto_atTop_mono' _ ?_ hlog
      filter_upwards [hx1] with x hx
      have hx0 : 0 < x := hx.1
      have hx1' : 1 ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith [hx.2]
      rw [h, Real.rpow_zero, one_mul]
      have hsub : Ioc 1 (1 / x) ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans one_pos ht.1
      refine le_trans ?_ (hlow hx0 (s := Ioc 1 (1 / x)) measurableSet_Ioc hsub)
      have hinv : IntegrableOn (fun t : ℝ => c * t⁻¹) (Ioc 1 (1 / x)) := by
        have : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 (1 / x) := intervalIntegral.intervalIntegrable_inv (fun t ht => by
          rw [uIcc_of_le hx1'] at ht; linarith [ht.1]) continuousOn_id
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx1').1 this).const_mul c
      have hval : ∫ t in Ioc 1 (1 / x), c * t⁻¹ = -Real.log x * c := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hx1', integral_inv_of_pos one_pos (by positivity), div_one, Real.log_div one_ne_zero hx0.ne',
          Real.log_one]; ring
      rw [← hval]
      refine setIntegral_mono_on hinv ((integrableOn_one_add_sq_rpow_mul_exp a hx0).mono_set hsub) measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := lt_trans one_pos ht.1
      have h1 : (2 : ℝ) ^ (-(1 / 2) : ℝ) * t⁻¹ ≤ (1 + t ^ 2) ^ a := by
        have h2 : (2 * t ^ 2) ^ (-(1 / 2) : ℝ) = (2 : ℝ) ^ (-(1 / 2) : ℝ) * t⁻¹ := by
          rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; norm_num [Real.rpow_neg_one]
        rw [← h2, ha]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [ht.1]) (by norm_num)
      have h3 : Real.exp (-1) ≤ Real.exp (-(x * t)) := Real.exp_le_exp.2 (by
        have := (le_div_iff₀ hx0).1 ht.2; linarith)
      calc c * t⁻¹ = (2 : ℝ) ^ (-(1 / 2) : ℝ) * t⁻¹ * Real.exp (-1) := by simp only [c]; ring
        _ ≤ _ := by gcongr
    · -- `ν > 0`: `∫ ≥ ∫_{1/x}^{2/x} ≥ cx^{−2ν}`
      set c := (1 / 2 : ℝ) ^ ν * (Real.exp (-2) * min 1 ((5 : ℝ) ^ a))
      have hc : 0 < c := by positivity
      refine tendsto_atTop_mono' _ ?_ ((hrp (show -ν < 0 by linarith)).atTop_mul_const hc)
      filter_upwards [hx1] with x hx
      have hx0 : 0 < x := hx.1
      have hsub : Ioc (1 / x) (2 / x) ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans (by positivity) ht.1
      have hle : 1 / x ≤ 2 / x := by gcongr; norm_num
      have hI : Real.exp (-2) * min 1 ((5 : ℝ) ^ a) * x ^ (-(2 * a)) * x⁻¹ ≤ struveKI a x := by
        refine le_trans ?_ (hlow hx0 (s := Ioc (1 / x) (2 / x)) measurableSet_Ioc hsub)
        have hcst : ∫ t in Ioc (1 / x) (2 / x), Real.exp (-2) * min 1 ((5 : ℝ) ^ a) * x ^ (-(2 * a)) = Real.exp (-2) * min 1 ((5 : ℝ) ^ a) * x ^ (-(2 * a)) * x⁻¹ := by
          rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hcst]
        refine setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ((integrableOn_one_add_sq_rpow_mul_exp a hx0).mono_set hsub) measurableSet_Ioc fun t ht => ?_
        have ht0 : 0 < t := hsub ht
        have h1 : 1 / x ^ 2 ≤ 1 + t ^ 2 := by
          have : (1 / x) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1.le 2
          rw [one_div_pow] at this; linarith
        have h2 : 1 + t ^ 2 ≤ 5 * (1 / x ^ 2) := by
          have h3 : t ^ 2 ≤ (2 / x) ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
          have h4 : 1 ≤ 1 / x ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [hx.2]
          rw [div_pow] at h3
          have : (2 : ℝ) ^ 2 / x ^ 2 = 4 * (1 / x ^ 2) := by ring
          linarith
        have hxa : (1 / x ^ 2) ^ a = x ^ (-(2 * a)) := by
          rw [one_div, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
        have h5 : min 1 ((5 : ℝ) ^ a) * x ^ (-(2 * a)) ≤ (1 + t ^ 2) ^ a := by
          rw [← hxa]
          rcases le_total 0 a with h3 | h3
          · calc _ ≤ 1 * (1 / x ^ 2) ^ a := by gcongr; exact min_le_left _ _
              _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow (by positivity) h1 h3
          · calc _ ≤ (5 : ℝ) ^ a * (1 / x ^ 2) ^ a := by gcongr; exact min_le_right _ _
              _ = (5 * (1 / x ^ 2)) ^ a := (Real.mul_rpow (by norm_num) (by positivity)).symm
              _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) h2 h3
        have h6 : Real.exp (-2) ≤ Real.exp (-(x * t)) := Real.exp_le_exp.2 (by have := (le_div_iff₀ hx0).1 ht.2; linarith)
        calc _ = min 1 ((5 : ℝ) ^ a) * x ^ (-(2 * a)) * Real.exp (-2) := by ring
          _ ≤ _ := by gcongr
      have e : x ^ (-ν) * c = (x / 2) ^ ν * (Real.exp (-2) * min 1 ((5 : ℝ) ^ a) * x ^ (-(2 * a)) * x⁻¹) := by
        have h1 : x ^ ν * (x ^ (-(2 * a)) * x⁻¹) = x ^ (-ν) := by
          rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; simp only [a]; ring
        rw [div_eq_mul_one_div x 2, Real.mul_rpow hx0.le (by norm_num), ← h1]; simp only [c]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hI (by positivity)
  refine (key.const_mul_atTop (show 0 < 2 / √π by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(struveK_ofReal ν hx).2]
  change 2 / √π * ((x / 2) ^ ν * struveKI (ν - 1 / 2) x) = _
  generalize struveKI (ν - 1 / 2) x = T
  generalize Real.Gamma (ν + 1 / 2) = G at hG ⊢; field_simp

end Azurite.DLMF
