/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Olver

@[expose] public section

/-!
# DLMF 10.17.15: the variations `𝒱_{z,i∞}(t^{−ℓ})`

Explicit paths in the logarithmic variable (`z = eʷ`, `ph z = ℑw`):
* `0 ≤ ph z ≤ π`: the ray `t = z eˢ` (`γ(s) = w + s`), `𝒱(t^{−m}) = |z|^{−m}`;
* `−½π ≤ ph z ≤ 0`, `π ≤ ph z ≤ 3π/2`: the half-line `t = z(1 ± is)` perpendicular to `z`,
  `𝒱(t^{−m}) = χ(m)|z|^{−m}` (Olver's integral `∫₀^∞(1+σ²)^{−(m+1)/2} = χ(m)/m`);
* `−π < ph z ≤ −½π`, `3π/2 ≤ ph z < 2π`: the horizontal half-line `t = z ± s`,
  `𝒱(t^{−m}) ≤ 2χ(m)|ℑz|^{−m}`.
All are `γ(s) = w + log(1 + sc)`, `c = ±i` or `c = ±z^{−1}` (`linPath`), apart from the ray.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### The ray -/

/-- The ray `γ(s) = w + s` (`t = z eˢ`) for `0 ≤ ph z ≤ π`. -/
noncomputable def hankRayPath {w : ℂ} (h0 : 0 ≤ w.im) (hπ : w.im ≤ π) : HankelPath w where
  γ := fun s => w + s
  γ' := fun _ => 1
  start := by simp
  hasDerivAt := fun s => ((hasDerivAt_id s).ofReal_comp.const_add w).congr_deriv (by simp)
  continuous_deriv := continuous_const
  im_mono := fun a ha b hb hab => by
    show (cexp (w + a)).im ≤ (cexp (w + b)).im
    have hs : 0 ≤ Real.sin w.im := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
    simp only [Complex.exp_im, add_re, ofReal_re, add_im, ofReal_im, add_zero]
    gcongr
  re_tendsto := by
    simpa using tendsto_atTop_add_const_left atTop w.re tendsto_id
  sector := ⟨π / 2, by positivity, le_rfl, Eventually.of_forall fun s => by
    simp only [add_im, ofReal_im, add_zero]; constructor <;> linarith [Real.pi_pos]⟩
  var_int := by
    have := (integrableOn_exp_neg_Ioi 0).const_mul (Real.exp (-w.re))
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    show Real.exp (-w.re) * Real.exp (-s) = Real.exp (-(w + (s : ℂ)).re) * ‖(1 : ℂ)‖
    simp only [add_re, ofReal_re, norm_one, mul_one, neg_add, Real.exp_add]

theorem olverVar_hankRayPath {w : ℂ} (h0 : 0 ≤ w.im) (hπ : w.im ≤ π) {m : ℕ} (hm : 1 ≤ m) :
    olverVar (hankRayPath h0 hπ).γ m = Real.exp (-(m * w.re)) := by
  rw [olverVar_eq (hankRayPath h0 hπ).hasDerivAt]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hm'
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  have : ∫ s in Ioi (0 : ℝ), (m : ℝ) * Real.exp (-(m * ((hankRayPath h0 hπ).γ s).re)) *
      ‖(hankRayPath h0 hπ).γ' s‖ = ∫ s in Ioi (0 : ℝ), (m * Real.exp (-(m * w.re))) * Real.exp (-(m * s)) := by
    congr 1; ext s
    show (m : ℝ) * Real.exp (-(m * (w + (s : ℂ)).re)) * ‖(1 : ℂ)‖ = _
    simp only [add_re, ofReal_re, norm_one, mul_one, mul_add, neg_add, Real.exp_add]; ring
  rw [this, integral_const_mul, h]
  field_simp


/-! ### Paths `γ(s) = w + log(1 + sc)` (`t = z(1 + sc)`) -/

theorem hasDerivAt_linPath (w c : ℂ) (hc : ∀ s : ℝ, 1 + s * c ∈ slitPlane) (s : ℝ) :
    HasDerivAt (fun s : ℝ => w + log (1 + s * c)) (c / (1 + s * c)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) + s * c) c s :=
    (((hasDerivAt_id s).ofReal_comp.mul_const c).const_add 1).congr_deriv (by simp)
  exact (h1.clog_real (hc s)).const_add w

theorem continuous_linPath_deriv (c : ℂ) (hc : ∀ s : ℝ, 1 + s * c ∈ slitPlane) :
    Continuous fun s : ℝ => c / (1 + s * c) :=
  continuous_const.div (by fun_prop) fun s => slitPlane_ne_zero (hc s)

theorem cexp_linPath (w c : ℂ) (hc : ∀ s : ℝ, 1 + s * c ∈ slitPlane) (s : ℝ) :
    cexp (w + log (1 + s * c)) = cexp w * (1 + s * c) := by
  rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hc s))]

theorem re_linPath (w c : ℂ) (s : ℝ) :
    (w + log (1 + s * c)).re = w.re + Real.log ‖1 + s * c‖ := by
  rw [add_re, log_re]

theorem im_linPath (w c : ℂ) (s : ℝ) : (w + log (1 + s * c)).im = w.im + arg (1 + s * c) := by
  rw [add_im, log_im]

theorem tendsto_re_linPath (w c : ℂ) (hc0 : c ≠ 0) :
    Tendsto (fun s : ℝ => (w + log (1 + s * c)).re) atTop atTop := by
  simp only [re_linPath]
  refine tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp ?_)
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  refine tendsto_atTop_mono (f := fun s : ℝ => s * ‖c‖ - 1) (fun s => ?_) ?_
  · have : ‖(s : ℂ) * c‖ ≤ ‖1 + s * c‖ + ‖(1 : ℂ)‖ := by
      have := norm_sub_le (1 + (s : ℂ) * c) 1; simpa using this
    rw [norm_mul, norm_one, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self s, mul_le_mul_of_nonneg_right (le_abs_self s) hcn.le]
  · exact tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hcn)

/-- `m e^{−mℜγ}|γ′| = m e^{−mℜw}|c| / |1 + sc|^{m+1}`. -/
theorem olverVar_integrand_linPath (w c : ℂ) (hc : ∀ s : ℝ, 1 + s * c ∈ slitPlane) (m : ℕ) (s : ℝ) :
    (m : ℝ) * Real.exp (-(m * (w + log (1 + s * c)).re)) * ‖c / (1 + s * c)‖ =
      m * Real.exp (-(m * w.re)) * ‖c‖ / ‖1 + s * c‖ ^ (m + 1) := by
  have hn : 0 < ‖1 + (s : ℂ) * c‖ := norm_pos_iff.2 (slitPlane_ne_zero (hc s))
  rw [re_linPath, mul_add, neg_add, Real.exp_add, Real.exp_neg (m * Real.log _), Real.exp_natCast_mul,
    Real.exp_log hn, norm_div, pow_succ]
  field_simp

/-- The path `γ(s) = w + log(1 + sc)` as a `HankelPath`, given monotonicity, sector, integrability. -/
noncomputable def linPath (w c : ℂ) (hc : ∀ s : ℝ, 1 + s * c ∈ slitPlane) (hc0 : c ≠ 0)
    (hmono : 0 ≤ (cexp w * c).im)
    (hsec : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * c) ∧ w.im + arg (1 + s * c) ≤ 2 * π - δ)
    (hvar : IntegrableOn (fun s : ℝ => Real.exp (-w.re) * ‖c‖ / ‖1 + s * c‖ ^ 2) (Ioi 0)) :
    HankelPath w where
  γ := fun s => w + log (1 + s * c)
  γ' := fun s => c / (1 + s * c)
  start := by simp
  hasDerivAt := hasDerivAt_linPath w c hc
  continuous_deriv := continuous_linPath_deriv c hc
  im_mono := fun a _ b _ hab => by
    show (cexp (w + log (1 + a * c))).im ≤ (cexp (w + log (1 + b * c))).im
    rw [cexp_linPath w c hc, cexp_linPath w c hc, mul_add, mul_add, mul_one, add_im, add_im,
      show cexp w * (a * c) = a * (cexp w * c) by ring, show cexp w * (b * c) = b * (cexp w * c) by ring,
      im_ofReal_mul, im_ofReal_mul]
    gcongr
  re_tendsto := tendsto_re_linPath w c hc0
  sector := by
    obtain ⟨δ, hδ, hδ', hev⟩ := hsec
    exact ⟨δ, hδ, hδ', hev.mono fun s hs => by rw [im_linPath]; exact hs⟩
  var_int := by
    refine IntegrableOn.congr_fun hvar (fun s _ => ?_) measurableSet_Ioi
    have h := olverVar_integrand_linPath w c hc 1 s
    simp only [Nat.cast_one, one_mul] at h
    show _ = Real.exp (-(w + log (1 + s * c)).re) * ‖c / (1 + s * c)‖
    rw [h]


/-! ### The perpendicular half-lines `t = z(1 ± is)` -/

theorem norm_one_add_mul_perp {c : ℂ} (hre : c.re = 0) (hn : ‖c‖ = 1) (s : ℝ) :
    ‖1 + s * c‖ = √(1 + s ^ 2) := by
  have hc2 : c.im ^ 2 = 1 := by
    have := Complex.sq_norm c; rw [hn, Complex.normSq_apply, hre] at this; nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp only [add_re, one_re, re_ofReal_mul, hre, mul_zero, add_zero, add_im, one_im, im_ofReal_mul,
    zero_add]
  rw [mul_pow, hc2]; ring

theorem perp_mem_slitPlane {c : ℂ} (hre : c.re = 0) (s : ℝ) : 1 + s * c ∈ slitPlane :=
  mem_slitPlane_of_hank_re (by simp [hre])

/-- The half-line `t = z(1 + sc)`, `c = ±i`. -/
noncomputable def perpPath (w c : ℂ) (hre : c.re = 0) (hn : ‖c‖ = 1) (hmono : 0 ≤ (cexp w * c).im)
    (hsec : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * c) ∧ w.im + arg (1 + s * c) ≤ 2 * π - δ) : HankelPath w :=
  linPath w c (perp_mem_slitPlane hre) (fun h => by simp [h] at hn) hmono hsec (by
    have := (integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))).const_mul (Real.exp (-w.re))
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    rw [norm_one_add_mul_perp hre hn, Real.sq_sqrt (by positivity), hn]; ring)

theorem olverVar_perpPath (w c : ℂ) (hre : c.re = 0) (hn : ‖c‖ = 1) (hmono : 0 ≤ (cexp w * c).im)
    (hsec : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * c) ∧ w.im + arg (1 + s * c) ≤ 2 * π - δ) {m : ℕ} (hm : 1 ≤ m) :
    olverVar (perpPath w c hre hn hmono hsec).γ m = olverChi m * Real.exp (-(m * w.re)) := by
  rw [olverVar_eq (perpPath w c hre hn hmono hsec).hasDerivAt]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := integral_one_add_sq_rpow_eq_olverChi hm'
  have : ∫ s in Ioi (0 : ℝ), (m : ℝ) * Real.exp (-(m * ((perpPath w c hre hn hmono hsec).γ s).re)) *
      ‖(perpPath w c hre hn hmono hsec).γ' s‖ =
      ∫ s in Ioi (0 : ℝ), (m * Real.exp (-(m * w.re))) * (1 + s ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
    congr 1; ext s
    show (m : ℝ) * Real.exp (-(m * (w + log (1 + s * c)).re)) * ‖c / (1 + s * c)‖ = _
    rw [olverVar_integrand_linPath w c (perp_mem_slitPlane hre) m s, norm_one_add_mul_perp hre hn,
      hn, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      neg_div, Real.rpow_neg (by positivity)]
    push_cast
    rw [show 1 / 2 * ((m : ℝ) + 1) = ((m : ℝ) + 1) / 2 by ring]
    field_simp
  rw [this, integral_const_mul, h]
  field_simp

/-- Row 2 of 10.17.15, `−½π ≤ ph z ≤ 0`: `t = z(1 + is)`. -/
noncomputable def perpPathA {w : ℂ} (h1 : -(π / 2) ≤ w.im) (h2 : w.im ≤ 0) : HankelPath w :=
  perpPath w I (by simp) (by simp) (by
    rw [mul_I_im, Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨h1, by linarith [Real.pi_pos]⟩))
    ⟨π / 2, by positivity, le_rfl, (eventually_ge_atTop 0).mono fun s hs => by
      have ha := Complex.arg_nonneg_iff.2 (show 0 ≤ (1 + (s : ℂ) * I).im by simp [hs])
      have hb := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
        (show 0 ≤ (1 + (s : ℂ) * I).re by simp))).2
      constructor <;> linarith [Real.pi_pos]⟩

theorem arg_nonpos_of_im_nonpos {z : ℂ} (h : z.im ≤ 0) (hre : 0 ≤ z.re ∨ z.im ≠ 0) : arg z ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (arg_neg_iff.2 h).le
  · rcases hre with hre | hre
    · have : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
      rw [this, arg_ofReal_of_nonneg hre]
    · exact absurd h hre

/-- Row 2 of 10.17.15, `π ≤ ph z ≤ 3π/2`: `t = z(1 − is)`. -/
noncomputable def perpPathB {w : ℂ} (h1 : π ≤ w.im) (h2 : w.im ≤ 3 * π / 2) : HankelPath w :=
  perpPath w (-I) (by simp) (by simp) (by
    rw [mul_neg, neg_im, mul_I_im, Complex.exp_re, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)))
    ⟨π / 2, by positivity, le_rfl, (eventually_ge_atTop 0).mono fun s hs => by
      have ha := arg_nonpos_of_im_nonpos (show (1 + (s : ℂ) * -I).im ≤ 0 by simp [hs])
        (Or.inl (by simp))
      have hb := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
        (show 0 ≤ (1 + (s : ℂ) * -I).re by simp))).1
      constructor <;> linarith [Real.pi_pos]⟩


/-! ### The horizontal half-lines `t = z ± s` -/

/-- `∫_ℝ (1 + u²)^{−(m+1)/2} du = 2χ(m)/m`. -/
theorem integral_one_add_sq_rpow_real {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-((m : ℝ) + 1) / 2)) ∧
      ∫ u : ℝ, (1 + u ^ 2) ^ (-((m : ℝ) + 1) / 2) = 2 * (olverChi m / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hG := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (m : ℝ) + 1)
    (by simp; linarith)
  simp only [Real.norm_eq_abs, sq_abs] at hG
  refine ⟨hG, ?_⟩
  have := integral_comp_abs (f := fun u : ℝ => (1 + u ^ 2) ^ (-((m : ℝ) + 1) / 2))
  simp only [sq_abs] at this
  rw [this, integral_one_add_sq_rpow_eq_olverChi hm']

theorem setIntegral_Ioi_comp_add_real (f : ℝ → ℝ) (α c : ℝ) :
    ∫ t in Ioi c, f (t + α) = ∫ s in Ioi (c + α), f s := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun s => (Ioi (c + α)).indicator f s) α]
  congr 1; funext t
  simp only [indicator_apply, mem_Ioi, add_lt_add_iff_right]

/-- `∫₀^∞ m((s + a)² + y²)^{−(m+1)/2} ds ≤ 2χ(m)|y|^{−m}` (`y ≠ 0`). -/
theorem line_integral_le {y : ℝ} (hy : y ≠ 0) (a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun s : ℝ => ((s + a) ^ 2 + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (m : ℝ) * ((s + a) ^ 2 + y ^ 2) ^ (-((m : ℝ) + 1) / 2) ≤
        2 * olverChi m * |y| ^ (-(m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hya : 0 < |y| := abs_pos.2 hy
  obtain ⟨hG, hGi⟩ := integral_one_add_sq_rpow_real hm
  set p : ℝ := -((m : ℝ) + 1) / 2
  set F : ℝ → ℝ := fun t => (t ^ 2 + y ^ 2) ^ p
  have hFeq : ∀ t, F t = |y| ^ (2 * p) * (1 + (t / |y|) ^ 2) ^ p := fun t => by
    simp only [F]
    rw [Real.rpow_mul hya.le, Real.rpow_two, sq_abs, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [div_pow, sq_abs]; field_simp; ring
  have hF : Integrable F := by
    have := (hG.comp_div hya.ne').const_mul (|y| ^ (2 * p))
    exact this.congr (Eventually.of_forall fun t => (hFeq t).symm)
  have hFint : ∫ t, F t = |y| ^ (2 * p) * (|y| * (2 * (olverChi m / m))) := by
    simp_rw [hFeq]
    rw [integral_const_mul, Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2) ^ p) |y|, hGi, abs_abs,
      smul_eq_mul]
  have hF0 : ∀ t, 0 ≤ F t := fun t => Real.rpow_nonneg (by positivity) _
  have hint : IntegrableOn (fun s : ℝ => F (s + a)) (Ioi 0) := (hF.comp_add_right a).integrableOn
  refine ⟨hint, ?_⟩
  rw [integral_const_mul]
  have h1 : ∫ s in Ioi (0 : ℝ), F (s + a) ≤ ∫ t, F t := by
    rw [setIntegral_Ioi_comp_add_real F a 0]
    exact setIntegral_le_integral hF (Eventually.of_forall hF0)
  calc (m : ℝ) * ∫ s in Ioi (0 : ℝ), ((s + a) ^ 2 + y ^ 2) ^ p ≤ m * ∫ t, F t :=
        mul_le_mul_of_nonneg_left h1 hm'.le
    _ = 2 * olverChi m * (|y| ^ (2 * p) * |y|) := by rw [hFint]; field_simp
    _ = 2 * olverChi m * |y| ^ (-(m : ℝ)) := by
        congr 1
        rw [← Real.rpow_add_one hya.ne']
        congr 1; simp only [p]; ring


theorem im_horiz (w : ℂ) (σ s : ℝ) :
    (1 + s * ((σ : ℂ) * cexp (-w))).im = -(s * σ * Real.exp (-w.re) * Real.sin w.im) := by
  simp [Complex.exp_im, Real.sin_neg]; ring

theorem horiz_mem_slitPlane {w : ℂ} (hs : Real.sin w.im ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    1 + s * ((σ : ℂ) * cexp (-w)) ∈ slitPlane := by
  rcases eq_or_ne s 0 with h | h
  · subst h; simp
  · refine mem_slitPlane_iff.2 (Or.inr ?_)
    rw [im_horiz]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero h hσ) (Real.exp_pos _).ne') hs)

/-- `|1 + sσz^{−1}| = |z|^{−1}|z + σs|`. -/
theorem norm_horiz (w : ℂ) (σ s : ℝ) :
    ‖1 + s * ((σ : ℂ) * cexp (-w))‖ = Real.exp (-w.re) * ‖cexp w + σ * s‖ := by
  have : 1 + s * ((σ : ℂ) * cexp (-w)) = cexp (-w) * (cexp w + σ * s) := by
    rw [mul_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; ring
  rw [this, norm_mul, Complex.norm_exp, neg_re]

theorem norm_sq_horiz (w : ℂ) {σ : ℝ} (hσ : σ ^ 2 = 1) (s : ℝ) :
    ‖cexp w + σ * s‖ ^ 2 = (s + σ * (cexp w).re) ^ 2 + (cexp w).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, mul_zero, add_zero]
  linear_combination (-(cexp w).re ^ 2 + s ^ 2) * hσ

/-- The horizontal half-line `t = z + σs`, `σ = ±1`. -/
noncomputable def horizPath (w : ℂ) (hs : Real.sin w.im ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsec : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * ((σ : ℂ) * cexp (-w))) ∧
        w.im + arg (1 + s * ((σ : ℂ) * cexp (-w))) ≤ 2 * π - δ) : HankelPath w :=
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hy : (cexp w).im ≠ 0 := by
    rw [Complex.exp_im]; exact mul_ne_zero (Real.exp_pos _).ne' hs
  linPath w ((σ : ℂ) * cexp (-w)) (horiz_mem_slitPlane hs hσ0)
    (mul_ne_zero (ofReal_ne_zero.2 hσ0) (Complex.exp_ne_zero _))
    (by rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; simp)
    hsec (by
      have h := (line_integral_le hy (σ * (cexp w).re) le_rfl).1
      refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
      have hσa : |σ| = 1 := by
        have := congrArg Real.sqrt hσ; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
      have hn : 0 < ‖cexp w + σ * s‖ ^ 2 := by
        rw [norm_sq_horiz w hσ s]
        have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this
        nlinarith [sq_nonneg (s + σ * (cexp w).re)]
      show ((s + σ * (cexp w).re) ^ 2 + (cexp w).im ^ 2) ^ (-(((1 : ℕ) : ℝ) + 1) / 2) = _
      rw [show -(((1 : ℕ) : ℝ) + 1) / 2 = -1 by norm_num, Real.rpow_neg_one, ← norm_sq_horiz w hσ s,
        norm_horiz, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσa, Complex.norm_exp, neg_re,
        mul_pow]
      have he := Real.exp_pos (-w.re)
      field_simp)


theorem olverVar_horizPath_le (w : ℂ) (hs : Real.sin w.im ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsec : ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * ((σ : ℂ) * cexp (-w))) ∧
        w.im + arg (1 + s * ((σ : ℂ) * cexp (-w))) ≤ 2 * π - δ) {m : ℕ} (hm : 1 ≤ m) :
    olverVar (horizPath w hs hσ hsec).γ m ≤ 2 * olverChi m * |(cexp w).im| ^ (-(m : ℝ)) := by
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hy : (cexp w).im ≠ 0 := by
    rw [Complex.exp_im]; exact mul_ne_zero (Real.exp_pos _).ne' hs
  have hσa : |σ| = 1 := by
    have := congrArg Real.sqrt hσ; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  rw [olverVar_eq (horizPath w hs hσ hsec).hasDerivAt]
  refine le_of_eq_of_le ?_ (line_integral_le hy (σ * (cexp w).re) hm).2
  congr 1; ext s
  show (m : ℝ) * Real.exp (-(m * (w + log (1 + s * ((σ : ℂ) * cexp (-w)))).re)) *
    ‖(σ : ℂ) * cexp (-w) / (1 + s * ((σ : ℂ) * cexp (-w)))‖ = _
  have hn : 0 < ‖cexp w + σ * s‖ := by
    have h2 : 0 < ‖cexp w + σ * s‖ ^ 2 := by
      rw [norm_sq_horiz w hσ s]
      have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this
      nlinarith [sq_nonneg (s + σ * (cexp w).re)]
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at h2; simp at h2)
  rw [olverVar_integrand_linPath w _ (horiz_mem_slitPlane hs hσ0) m s, norm_horiz, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, hσa, Complex.norm_exp, neg_re, ← norm_sq_horiz w hσ s,
    show ‖cexp w + σ * s‖ ^ 2 = ‖cexp w + σ * s‖ ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
    ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (-((m : ℝ) + 1) / 2) = -(((m + 1 : ℕ)) : ℝ) by push_cast; ring,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, mul_pow]
  have hE : Real.exp (-w.re) ^ (m + 1) = Real.exp (-(m * w.re)) * Real.exp (-w.re) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hE]
  have he := Real.exp_pos (-w.re)
  have he2 := Real.exp_pos (-(m * w.re))
  field_simp


theorem sin_neg_rowA {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ -(π / 2)) : Real.sin w.im < 0 :=
  Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) h1

theorem sin_neg_rowB {w : ℂ} (h1 : 3 * π / 2 ≤ w.im) (h2 : w.im < 2 * π) : Real.sin w.im < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])

theorem horizSecA {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ -(π / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * (((1 : ℝ) : ℂ) * cexp (-w))) ∧
        w.im + arg (1 + s * (((1 : ℝ) : ℂ) * cexp (-w))) ≤ 2 * π - δ := by
  have hsin := sin_neg_rowA h1 h2
  refine ⟨min (π / 2) (w.im + π), lt_min (by positivity) (by linarith), min_le_left _ _,
    (eventually_ge_atTop 0).mono fun s hs => ?_⟩
  have ha : 0 ≤ arg (1 + s * (((1 : ℝ) : ℂ) * cexp (-w))) := by
    rw [Complex.arg_nonneg_iff, im_horiz]
    have := mul_nonneg (mul_nonneg hs zero_le_one) (Real.exp_pos (-w.re)).le
    nlinarith
  have hb := Complex.arg_le_pi (1 + s * (((1 : ℝ) : ℂ) * cexp (-w)))
  have hm1 := min_le_left (π / 2) (w.im + π)
  have hm2 := min_le_right (π / 2) (w.im + π)
  constructor <;> linarith

theorem horizSecB {w : ℂ} (h1 : 3 * π / 2 ≤ w.im) (h2 : w.im < 2 * π) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ π / 2 ∧ ∀ᶠ s : ℝ in atTop,
      -π + δ ≤ w.im + arg (1 + s * (((-1 : ℝ) : ℂ) * cexp (-w))) ∧
        w.im + arg (1 + s * (((-1 : ℝ) : ℂ) * cexp (-w))) ≤ 2 * π - δ := by
  have hsin := sin_neg_rowB h1 h2
  refine ⟨min (π / 2) (2 * π - w.im), lt_min (by positivity) (by linarith), min_le_left _ _,
    (eventually_ge_atTop 0).mono fun s hs => ?_⟩
  have him : (1 + s * (((-1 : ℝ) : ℂ) * cexp (-w))).im = s * Real.exp (-w.re) * Real.sin w.im := by
    rw [im_horiz]; ring
  have ha : arg (1 + s * (((-1 : ℝ) : ℂ) * cexp (-w))) ≤ 0 := by
    refine arg_nonpos_of_im_nonpos ?_ ?_
    · rw [him]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin.le
    · rcases hs.lt_or_eq with hs | hs
      · right; rw [him]; exact (mul_neg_of_pos_of_neg (by positivity) hsin).ne
      · left; rw [← hs]; simp
  have hb := Complex.neg_pi_lt_arg (1 + s * (((-1 : ℝ) : ℂ) * cexp (-w)))
  have hm1 := min_le_left (π / 2) (2 * π - w.im)
  have hm2 := min_le_right (π / 2) (2 * π - w.im)
  constructor <;> linarith [Real.pi_pos]

/-- `e^{−mℜw} = |z|^{−m}`. -/
theorem exp_neg_mul_re_eq (w : ℂ) (m : ℕ) : Real.exp (-(m * w.re)) = ‖cexp w‖ ^ (-(m : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf

/-- **DLMF 10.17.15**, first case: for `0 ≤ ph z ≤ π`, `𝒱_{z,i∞}(t^{−m}) ≤ |z|^{−m}` (with equality)
along one path for all `m ≥ 1`. -/
theorem dlmf_10_17_15_row1 {w : ℂ} (h1 : 0 ≤ w.im) (h2 : w.im ≤ π) :
    ∃ P : HankelPath w, ∀ m : ℕ, 1 ≤ m → olverVar P.γ m ≤ ‖cexp w‖ ^ (-(m : ℝ)) :=
  ⟨hankRayPath h1 h2, fun m hm => by rw [olverVar_hankRayPath h1 h2 hm, exp_neg_mul_re_eq]⟩

/-- **DLMF 10.17.15**, second case: for `−½π ≤ ph z ≤ 0` or `π ≤ ph z ≤ 3π/2`,
`𝒱_{z,i∞}(t^{−m}) ≤ χ(m)|z|^{−m}`. -/
theorem dlmf_10_17_15_row2 {w : ℂ}
    (h : (-(π / 2) ≤ w.im ∧ w.im ≤ 0) ∨ (π ≤ w.im ∧ w.im ≤ 3 * π / 2)) :
    ∃ P : HankelPath w, ∀ m : ℕ, 1 ≤ m → olverVar P.γ m ≤ olverChi m * ‖cexp w‖ ^ (-(m : ℝ)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨perpPathA h1 h2, fun m hm => by
      rw [perpPathA, olverVar_perpPath _ _ _ _ _ _ hm, exp_neg_mul_re_eq]⟩
  · exact ⟨perpPathB h1 h2, fun m hm => by
      rw [perpPathB, olverVar_perpPath _ _ _ _ _ _ hm, exp_neg_mul_re_eq]⟩

/-- **DLMF 10.17.15**, third case: for `−π < ph z ≤ −½π` or `3π/2 ≤ ph z < 2π`,
`𝒱_{z,i∞}(t^{−m}) ≤ 2χ(m)|ℑz|^{−m}`. -/
theorem dlmf_10_17_15_row3 {w : ℂ}
    (h : (-π < w.im ∧ w.im ≤ -(π / 2)) ∨ (3 * π / 2 ≤ w.im ∧ w.im < 2 * π)) :
    ∃ P : HankelPath w, ∀ m : ℕ, 1 ≤ m →
      olverVar P.γ m ≤ 2 * olverChi m * |(cexp w).im| ^ (-(m : ℝ)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨horizPath w (sin_neg_rowA h1 h2).ne (σ := 1) (by norm_num) (horizSecA h1 h2),
      fun m hm => olverVar_horizPath_le _ _ _ _ hm⟩
  · exact ⟨horizPath w (sin_neg_rowB h1 h2).ne (σ := -1) (by norm_num) (horizSecB h1 h2),
      fun m hm => olverVar_horizPath_le _ _ _ _ hm⟩


/-! ### 10.17.14 with 10.17.15 -/

theorem olverVar_nonneg (γ : ℝ → ℂ) (m : ℕ) : 0 ≤ olverVar γ m :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _

theorem hankRem1_le_of_var (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (P : HankelPath w) {B1 Bℓ : ℝ}
    (h1 : olverVar P.γ 1 ≤ B1) (hb : olverVar P.γ ℓ ≤ Bℓ) :
    ‖hankRem1 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * Bℓ * Real.exp (‖ν ^ 2 - 1 / 4‖ * B1) := by
  refine (dlmf_10_17_14 ν hℓ P).trans ?_
  have := olverVar_nonneg P.γ ℓ
  have : 0 ≤ Bℓ := this.trans hb
  gcongr

/-- 10.17.14 with 10.17.15, `0 ≤ ph z ≤ π`:
`|R⁺_ℓ(ν, z)| ≤ 2|a_ℓ(ν)||z|^{−ℓ} exp(|ν² − ¼||z|^{−1})`. -/
theorem hankRem1_bound_row1 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (h1 : 0 ≤ w.im) (h2 : w.im ≤ π) :
    ‖hankRem1 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * ‖cexp w‖ ^ (-(ℓ : ℝ)) *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * ‖cexp w‖ ^ (-(1 : ℝ))) := by
  obtain ⟨P, hP⟩ := dlmf_10_17_15_row1 h1 h2
  have := hP 1 le_rfl; rw [Nat.cast_one] at this
  exact hankRem1_le_of_var ν hℓ P this (hP ℓ hℓ)

/-- 10.17.14 with 10.17.15, `−½π ≤ ph z ≤ 0` or `π ≤ ph z ≤ 3π/2`. -/
theorem hankRem1_bound_row2 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ}
    (h : (-(π / 2) ≤ w.im ∧ w.im ≤ 0) ∨ (π ≤ w.im ∧ w.im ≤ 3 * π / 2)) :
    ‖hankRem1 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * (olverChi ℓ * ‖cexp w‖ ^ (-(ℓ : ℝ))) *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * (olverChi 1 * ‖cexp w‖ ^ (-(1 : ℝ)))) := by
  obtain ⟨P, hP⟩ := dlmf_10_17_15_row2 h
  have := hP 1 le_rfl; rw [Nat.cast_one] at this
  exact hankRem1_le_of_var ν hℓ P this (hP ℓ hℓ)

/-- 10.17.14 with 10.17.15, `−π < ph z ≤ −½π` or `3π/2 ≤ ph z < 2π`. -/
theorem hankRem1_bound_row3 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ}
    (h : (-π < w.im ∧ w.im ≤ -(π / 2)) ∨ (3 * π / 2 ≤ w.im ∧ w.im < 2 * π)) :
    ‖hankRem1 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * (2 * olverChi ℓ * |(cexp w).im| ^ (-(ℓ : ℝ))) *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * (2 * olverChi 1 * |(cexp w).im| ^ (-(1 : ℝ)))) := by
  obtain ⟨P, hP⟩ := dlmf_10_17_15_row3 h
  have := hP 1 le_rfl; rw [Nat.cast_one] at this
  exact hankRem1_le_of_var ν hℓ P this (hP ℓ hℓ)

/-! ### The lower sign: conjugate sectors -/

open ComplexConjugate in
/-- The conjugate of an upper path from `z̄` is a lower path from `z`. -/
noncomputable def HankelPath.toLower {w : ℂ} (P : HankelPath (conj w)) : HankelPath2 w where
  γ := fun s => conj (P.γ s)
  γ' := fun s => conj (P.γ' s)
  start := by rw [P.start, conj_conj]
  hasDerivAt := fun s => hasDerivAt_conj_comp (P.hasDerivAt s)
  continuous_deriv := continuous_conj.comp P.continuous_deriv
  im_anti := fun a ha b hb hab => by
    show (cexp (conj (P.γ b))).im ≤ (cexp (conj (P.γ a))).im
    rw [Complex.exp_conj, Complex.exp_conj, conj_im, conj_im]
    exact neg_le_neg (P.im_mono ha hb hab)
  re_tendsto := by
    refine P.re_tendsto.congr fun s => ?_
    show (P.γ s).re = (conj (P.γ s)).re
    rw [conj_re]
  sector := by
    obtain ⟨δ, hδ, hδ', hev⟩ := P.sector
    refine ⟨δ, hδ, hδ', hev.mono fun s hs => ?_⟩
    show -2 * π + δ ≤ (conj (P.γ s)).im ∧ (conj (P.γ s)).im ≤ π - δ
    rw [conj_im]; constructor <;> linarith [hs.1, hs.2]
  var_int := by
    refine P.var_int.congr_fun (fun s _ => ?_) measurableSet_Ioi
    show Real.exp (-(P.γ s).re) * ‖P.γ' s‖ = Real.exp (-(conj (P.γ s)).re) * ‖conj (P.γ' s)‖
    rw [conj_re, norm_conj]

theorem hankRem2_le_of_var (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ}
    (P : HankelPath ((starRingEnd ℂ) w)) {B1 Bℓ : ℝ}
    (h1 : olverVar P.γ 1 ≤ B1) (hb : olverVar P.γ ℓ ≤ Bℓ) :
    ‖hankRem2 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * Bℓ * Real.exp (‖ν ^ 2 - 1 / 4‖ * B1) := by
  refine (dlmf_10_17_14_lower ν hℓ P.toLower).trans ?_
  have e := olverVar_conj P.hasDerivAt
  simp only [HankelPath.toLower, e]
  have := olverVar_nonneg P.γ ℓ
  have : 0 ≤ Bℓ := this.trans hb
  gcongr

theorem norm_cexp_conj (w : ℂ) : ‖cexp ((starRingEnd ℂ) w)‖ = ‖cexp w‖ := by
  rw [Complex.exp_conj, norm_conj]

theorem abs_im_cexp_conj (w : ℂ) : |(cexp ((starRingEnd ℂ) w)).im| = |(cexp w).im| := by
  rw [Complex.exp_conj, conj_im, abs_neg]

/-- 10.17.14 with 10.17.15 for `R⁻_ℓ`, `−π ≤ ph z ≤ 0`. -/
theorem hankRem2_bound_row1 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ} (h1 : -π ≤ w.im) (h2 : w.im ≤ 0) :
    ‖hankRem2 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * ‖cexp w‖ ^ (-(ℓ : ℝ)) *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * ‖cexp w‖ ^ (-(1 : ℝ))) := by
  obtain ⟨P, hP⟩ := dlmf_10_17_15_row1 (w := (starRingEnd ℂ) w) (by simp; linarith)
    (by simp; linarith)
  have := hP 1 le_rfl; rw [Nat.cast_one] at this
  have h := hankRem2_le_of_var ν hℓ P this (hP ℓ hℓ)
  rwa [norm_cexp_conj] at h

/-- 10.17.14 with 10.17.15 for `R⁻_ℓ`, `0 ≤ ph z ≤ ½π` or `−3π/2 ≤ ph z ≤ −π`. -/
theorem hankRem2_bound_row2 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ}
    (h : (0 ≤ w.im ∧ w.im ≤ π / 2) ∨ (-(3 * π / 2) ≤ w.im ∧ w.im ≤ -π)) :
    ‖hankRem2 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * (olverChi ℓ * ‖cexp w‖ ^ (-(ℓ : ℝ))) *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * (olverChi 1 * ‖cexp w‖ ^ (-(1 : ℝ)))) := by
  obtain ⟨P, hP⟩ := dlmf_10_17_15_row2 (w := (starRingEnd ℂ) w) (by
    simp only [conj_im]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith)
  have := hP 1 le_rfl; rw [Nat.cast_one] at this
  have h := hankRem2_le_of_var ν hℓ P this (hP ℓ hℓ)
  rwa [norm_cexp_conj] at h

/-- 10.17.14 with 10.17.15 for `R⁻_ℓ`, `½π ≤ ph z < π` or `−2π < ph z ≤ −3π/2`. -/
theorem hankRem2_bound_row3 (ν : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {w : ℂ}
    (h : (π / 2 ≤ w.im ∧ w.im < π) ∨ (-(2 * π) < w.im ∧ w.im ≤ -(3 * π / 2))) :
    ‖hankRem2 ν ℓ w‖ ≤ 2 * ‖hankelA ν ℓ‖ * (2 * olverChi ℓ * |(cexp w).im| ^ (-(ℓ : ℝ))) *
      Real.exp (‖ν ^ 2 - 1 / 4‖ * (2 * olverChi 1 * |(cexp w).im| ^ (-(1 : ℝ)))) := by
  obtain ⟨P, hP⟩ := dlmf_10_17_15_row3 (w := (starRingEnd ℂ) w) (by
    simp only [conj_im]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith)
  have := hP 1 le_rfl; rw [Nat.cast_one] at this
  have h := hankRem2_le_of_var ν hℓ P this (hP ℓ hℓ)
  rwa [abs_im_cexp_conj] at h

end Azurite.DLMF
