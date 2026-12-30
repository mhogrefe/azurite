/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxGeom
public import Azurite.Texts.DLMF.Chapter10.Section14

@[expose] public section

/-!
# The Kapteyn modulus `F(z) = |z e^w/(1 + w)|`, `w = (1 − z²)^{1/2}`

`F = e^{−ℜφ}` off `0`, and along every ray from the origin `r ∂_r log F = ℜw ≥ 0`, strictly off
the real rays `|x| ≥ 1` (`kapF_ray_strictMono`). `F ≥ 1` on the unit circle (`(ℜw)² ≥ |w|²/2` there),
`F = 1` on the real rays `|x| ≥ 1`, `F < 1` on `(−1, 1)`.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- The Kapteyn modulus `|z e^w/(1 + w)|` (`kapteynRegion = {F ≤ 1}`). -/
noncomputable def kapF (z : ℂ) : ℝ := ‖z * cexp (cw z) / (1 + cw z)‖

theorem kapteynRegion_eq : kapteynRegion = {z | kapF z ≤ 1} := rfl

theorem one_add_cw_ne_zero (z : ℂ) : 1 + cw z ≠ 0 := one_add_cpow_half_ne_zero _

/-- For any square root `w` of `v`: `2(ℜw)² = |v| + ℜv`. -/
theorem two_re_sq_of_sq_eq {w v : ℂ} (h : w ^ 2 = v) : 2 * w.re ^ 2 = ‖v‖ + v.re := by
  have hn : ‖v‖ = w.re ^ 2 + w.im ^ 2 := by
    rw [← h, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hr : v.re = w.re ^ 2 - w.im ^ 2 := by rw [← h]; simp [sq]
  rw [hn, hr]; ring

/-- For any square root `w` of `v`: `|1 + w|² = 1 + 2ℜw + |v|`. -/
theorem norm_one_add_sq_of_sq_eq {w v : ℂ} (h : w ^ 2 = v) :
    ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖v‖ := by
  have hn : ‖v‖ = w.re ^ 2 + w.im ^ 2 := by
    rw [← h, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hn]; simp; ring

theorem kapF_eq (z : ℂ) : kapF z = ‖z‖ * Real.exp (cw z).re / ‖1 + cw z‖ := by
  rw [kapF, norm_div, norm_mul, Complex.norm_exp]

theorem kapF_nonneg (z : ℂ) : 0 ≤ kapF z := norm_nonneg _

theorem kapF_zero : kapF 0 = 0 := by simp [kapF]

theorem kapF_pos {z : ℂ} (hz : z ≠ 0) : 0 < kapF z := by
  rw [kapF_eq]
  have := one_add_cw_ne_zero z
  positivity

theorem cw_neg (z : ℂ) : cw (-z) = cw z := by simp [cw]

theorem kapF_neg (z : ℂ) : kapF (-z) = kapF z := by simp [kapF, cw_neg]

/-- `F = e^{−ℜφ}` off the origin. -/
theorem kapF_eq_exp {z : ℂ} (hz : z ≠ 0) : kapF z = Real.exp (-(phiC z).re) := by
  have h1 := one_add_cw_ne_zero z
  rw [phiC, sub_re, sub_re, log_re, log_re, kapF_eq,
    show -(Real.log ‖1 + cw z‖ - Real.log ‖z‖ - (cw z).re) =
      (cw z).re + Real.log ‖z‖ - Real.log ‖1 + cw z‖ by ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (norm_pos_iff.2 hz), Real.exp_log (norm_pos_iff.2 h1)]
  ring

theorem cw_sq' (z : ℂ) : cw z ^ 2 = 1 - z ^ 2 := cw_sq z

/-- Non-real points lie in `om0`. -/
theorem mem_om0_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ om0 := by
  refine ⟨Or.inr hz, ?_⟩
  rcases eq_or_ne z.re 0 with hr | hr
  · left
    have : (1 - z ^ 2).re = 1 + z.im ^ 2 := by simp [sq, hr]
    rw [this]; positivity
  · right
    have : (1 - z ^ 2).im = -(2 * z.re * z.im) := by simp [sq]; ring
    rw [this]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hr) hz)

/-- Radial derivative: `∂_r(−ℜφ(ru)) = ℜw(ru)/r`. -/
theorem hasDerivAt_negRePhi_ray {u : ℂ} {r : ℝ} (hr : 0 < r) (hm : (r : ℂ) * u ∈ om0) :
    HasDerivAt (fun s : ℝ => -(phiC (s * u)).re) ((cw (r * u)).re / r) r := by
  have hu : u ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero hm.1)
  have h1 := ((hasDerivAt_phiC hm).comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const u)).neg
  convert h1.real_of_complex using 1
  · funext s; simp [Function.comp_def]
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [show -(-cw (r * u) / ((r : ℂ) * u) * (1 * u)) = cw (r * u) / r by field_simp,
    div_ofReal_re]

/-- On the real interval `(0, 1)`, and on every non-real ray, `F(ru)` is strictly increasing. -/
theorem kapF_ray_strictMonoOn {u : ℂ} {D : Set ℝ} (hD : Convex ℝ D) (hD0 : D ⊆ Ioi 0)
    (hm : ∀ r ∈ D, (r : ℂ) * u ∈ om0) : StrictMonoOn (fun r : ℝ => kapF (r * u)) D := by
  have hg : StrictMonoOn (fun s : ℝ => -(phiC (s * u)).re) D := by
    have hd : ∀ r ∈ D, HasDerivAt (fun s : ℝ => -(phiC (s * u)).re) ((cw (r * u)).re / r) r :=
      fun r hr => hasDerivAt_negRePhi_ray (hD0 hr) (hm r hr)
    refine strictMonoOn_of_deriv_pos hD (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      fun r hr => ?_
    have hr := interior_subset hr
    rw [(hd r hr).deriv]
    exact div_pos (cw_re_pos (hm r hr).2) (hD0 hr)
  intro a ha b hb hab
  have hna : (a : ℂ) * u ≠ 0 := slitPlane_ne_zero (hm a ha).1
  have hnb : (b : ℂ) * u ≠ 0 := slitPlane_ne_zero (hm b hb).1
  simp only [kapF_eq_exp hna, kapF_eq_exp hnb]
  exact Real.exp_lt_exp.2 (hg ha hb hab)

/-- Along a non-real ray `F(ru)` is strictly increasing on `[0, ∞)`. -/
theorem kapF_ray_strictMono {u : ℂ} (hu : u.im ≠ 0) :
    StrictMonoOn (fun r : ℝ => kapF (r * u)) (Ici 0) := by
  have hpos := kapF_ray_strictMonoOn (u := u) (convex_Ioi 0) subset_rfl fun r hr =>
    mem_om0_of_im_ne_zero (by simp [hu, (show (0 : ℝ) < r from hr).ne'])
  intro a ha b hb hab
  rcases (mem_Ici.1 ha).eq_or_lt with h | h
  · subst h
    simp only [ofReal_zero, zero_mul, kapF_zero]
    have hb0 : 0 < b := hab
    exact kapF_pos (mul_ne_zero (ofReal_ne_zero.2 hb0.ne') (by rintro rfl; simp at hu))
  · exact hpos h (h.trans hab) hab

/-- On the unit circle, `F ≥ 1`. -/
theorem one_le_kapF_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : 1 ≤ kapF u := by
  have hs := cw_sq u
  have h2 := two_re_sq_of_sq_eq hs
  have hn := norm_one_add_sq_of_sq_eq hs
  set a := (cw u).re
  have ha : 0 ≤ a := zero_le_re_cpow_half _
  -- `1 − ℜ(u²) ≥ 0`
  have hre : (u ^ 2).re ≤ 1 := by
    have := Complex.re_le_norm (u ^ 2); rwa [norm_pow, hu, one_pow] at this
  have hv : ‖1 - u ^ 2‖ ≤ 2 * a ^ 2 := by
    rw [h2]; simp only [sub_re, one_re]; linarith
  have he := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * a)
  have h1 : ‖1 + cw u‖ ^ 2 ≤ Real.exp a ^ 2 := by
    rw [hn, ← Real.exp_natCast_mul]; push_cast; nlinarith
  have hp : 0 < ‖1 + cw u‖ := norm_pos_iff.2 (one_add_cw_ne_zero u)
  rw [kapF_eq, hu, one_mul, le_div_iff₀ hp, one_mul]
  exact (pow_le_pow_iff_left₀ hp.le (Real.exp_pos a).le two_ne_zero).1 h1

/-- On the unit circle off `±1`, `F > 1`. -/
theorem one_lt_kapF_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (him : u.im ≠ 0) : 1 < kapF u := by
  have hs := cw_sq u
  have h2 := two_re_sq_of_sq_eq hs
  have hn := norm_one_add_sq_of_sq_eq hs
  set a := (cw u).re
  have ha : 0 ≤ a := zero_le_re_cpow_half _
  -- `ℜ(u²) < 1` since `u² ≠ 1`
  have hre : (u ^ 2).re < 1 := by
    have hle := Complex.re_le_norm (u ^ 2)
    rw [norm_pow, hu, one_pow] at hle
    refine lt_of_le_of_ne hle fun h => ?_
    have hn2 : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
    have him2 : (u ^ 2).im = 0 := by
      have := Complex.sq_norm (u ^ 2)
      rw [hn2, Complex.normSq_apply, h] at this
      nlinarith [sq_nonneg (u ^ 2).im]
    have hre2 : u.re ^ 2 - u.im ^ 2 = 1 := by rw [← h]; simp [sq]
    have hnu : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
    have : u.im ^ 2 = 0 := by linarith
    exact him (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hv : ‖1 - u ^ 2‖ < 2 * a ^ 2 := by
    rw [h2]; simp only [sub_re, one_re]; linarith
  have he := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * a)
  have h1 : ‖1 + cw u‖ ^ 2 < Real.exp a ^ 2 := by
    rw [hn, ← Real.exp_natCast_mul]; push_cast; nlinarith
  have hp : 0 < ‖1 + cw u‖ := norm_pos_iff.2 (one_add_cw_ne_zero u)
  rw [kapF_eq, hu, one_mul, lt_div_iff₀ hp, one_mul]
  exact (pow_lt_pow_iff_left₀ hp.le (Real.exp_pos a).le two_ne_zero).1 h1

/-- On the real rays `|x| ≥ 1`, `F = 1`. -/
theorem kapF_real_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : kapF x = 1 := by
  have hs := cw_sq (x : ℂ)
  have h2 := two_re_sq_of_sq_eq hs
  have hn := norm_one_add_sq_of_sq_eq hs
  have hv : (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
  have hnv : ‖1 - (x : ℂ) ^ 2‖ = x ^ 2 - 1 := by
    rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have hrv : (1 - (x : ℂ) ^ 2).re = 1 - x ^ 2 := by rw [hv, ofReal_re]
  rw [hnv, hrv] at h2
  have ha : (cw x).re = 0 := by nlinarith [sq_nonneg (cw x).re]
  rw [ha, hnv] at hn
  have h1 : ‖1 + cw x‖ = |x| := by
    have : ‖1 + cw x‖ ^ 2 = |x| ^ 2 := by rw [hn, sq_abs]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 this
  rw [kapF_eq, ha, Real.exp_zero, mul_one, h1, Complex.norm_real, Real.norm_eq_abs,
    div_self (by positivity)]

theorem kapF_one : kapF 1 = 1 := by simpa using kapF_real_of_one_le (x := 1) (by simp)

/-- `F` is strictly increasing on `(0, 1)`. -/
theorem kapF_real_strictMonoOn : StrictMonoOn (fun r : ℝ => kapF r) (Ioo 0 1) := by
  have h := kapF_ray_strictMonoOn (u := 1) (convex_Ioo (0 : ℝ) 1) Ioo_subset_Ioi_self
    fun r hr => by
      have hr0 : (0 : ℝ) < r := hr.1
      have hr1 : r < 1 := hr.2
      refine ⟨Or.inl (by simpa using hr0), Or.inl ?_⟩
      have : (1 - ((r : ℂ) * 1) ^ 2).re = 1 - r ^ 2 := by simp [sq]
      rw [this]; nlinarith
  simpa using h

theorem continuousAt_kapF_one : ContinuousAt kapF 1 := by
  have hc : ContinuousAt cw 1 :=
    (continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)).comp
      (by fun_prop : Continuous fun z : ℂ => 1 - z ^ 2).continuousAt
  exact ((continuousAt_id.mul (Complex.continuous_exp.continuousAt.comp hc)).div
    (continuousAt_const.add hc) (one_add_cw_ne_zero 1)).norm

/-- On `(−1, 1)`, `F < 1`. -/
theorem kapF_real_lt_one {x : ℝ} (hx : |x| < 1) : kapF x < 1 := by
  wlog h0 : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rwa [ofReal_neg, kapF_neg] at this
  rcases h0.eq_or_lt with h | h
  · subst h; simp [kapF_zero]
  have hx1 : x < 1 := by rwa [abs_of_nonneg h0] at hx
  have hcont : ContinuousAt (fun r : ℝ => kapF r) 1 :=
    continuousAt_kapF_one.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  set m := (x + 1) / 2
  have hm : m ∈ Ioo x 1 := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hle : kapF m ≤ 1 := by
    have hl : Tendsto (fun r : ℝ => kapF r) (𝓝[Ioo m 1] 1) (𝓝 1) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo m 1))
      simpa [kapF_one] using this
    have : (𝓝[Ioo m 1] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hm.2.ne]; exact ⟨hm.2.le, le_rfl⟩)
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (kapF_real_strictMonoOn ⟨h.trans hm.1, hm.2⟩ ⟨(h.trans hm.1).trans hy.1, hy.2⟩ hy.1).le
  exact (kapF_real_strictMonoOn ⟨h, hx1⟩ ⟨h.trans hm.1, hm.2⟩ hm.1).trans_le hle

theorem kapF_real_le_smul (x : ℝ) {t : ℝ} (ht : 1 ≤ t) : kapF x ≤ kapF (t * x : ℝ) := by
  rcases le_or_gt 1 |t * x| with htx | htx
  · rw [kapF_real_of_one_le htx]
    rcases lt_or_ge |x| 1 with hx | hx
    · exact (kapF_real_lt_one hx).le
    · rw [kapF_real_of_one_le hx]
  wlog h0 : 0 ≤ x generalizing x
  · have := this (-x) (by rwa [mul_neg, abs_neg]) (by linarith)
    simpa [kapF_neg] using this
  rcases h0.eq_or_lt with h | h
  · subst h; simp [kapF_zero]
  have htx1 : t * x < 1 := by rwa [abs_of_nonneg (by positivity)] at htx
  rcases ht.eq_or_lt with h1 | h1
  · rw [← h1, one_mul]
  exact (kapF_real_strictMonoOn ⟨h, by nlinarith⟩ ⟨by positivity, htx1⟩ (by nlinarith)).le

/-- Monotonicity along any ray: `F(z) ≤ F(tz)`, `t ≥ 1`. -/
theorem kapF_le_smul {z : ℂ} {t : ℝ} (ht : 1 ≤ t) : kapF z ≤ kapF (t * z) := by
  rcases ne_or_eq z.im 0 with him | him
  · have := (kapF_ray_strictMono him).monotoneOn (mem_Ici.2 zero_le_one)
      (mem_Ici.2 (zero_le_one.trans ht)) ht
    simpa using this
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
    have := kapF_real_le_smul x ht
    simpa using this

/-- Outside the open unit disk, `F ≥ 1`. -/
theorem one_le_kapF_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) : 1 ≤ kapF z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  set u := z / ‖z‖
  have hu : ‖u‖ = 1 := by simp [u, hz0]
  have hzu : z = (‖z‖ : ℂ) * u := by
    simp only [u]; field_simp [ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)]
  rw [hzu]
  exact (one_le_kapF_of_norm_eq_one hu).trans (kapF_le_smul hz)

/-- Outside the closed unit disk, off the real axis, `F > 1`. -/
theorem one_lt_kapF {z : ℂ} (hz : 1 < ‖z‖) (him : z.im ≠ 0) : 1 < kapF z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  set u := z / ‖z‖
  have hu : ‖u‖ = 1 := by simp [u, hz0]
  have hzu : z = (‖z‖ : ℂ) * u := by simp only [u]; field_simp
  have huim : u.im ≠ 0 := by
    simp only [u, div_ofReal_im]; exact div_ne_zero him (norm_ne_zero_iff.2 hz0)
  rw [hzu]
  have := kapF_ray_strictMono huim (mem_Ici.2 zero_le_one) (mem_Ici.2 (norm_nonneg z)) hz
  simp only [ofReal_one, one_mul] at this
  exact (one_le_kapF_of_norm_eq_one hu).trans_lt this

/-! ### `τ₀ = coth τ₀` and the curves 10.20.17 -/

/-- `τ sinh τ − cosh τ` (zero exactly at `τ₀`, `τ₀ = coth τ₀`). -/
noncomputable def kapH (τ : ℝ) : ℝ := τ * Real.sinh τ - Real.cosh τ

theorem continuous_kapH : Continuous kapH := by unfold kapH; fun_prop

theorem kapH_strictMonoOn : StrictMonoOn kapH (Ici 0) := by
  have hd : ∀ τ, HasDerivAt kapH (τ * Real.cosh τ) τ := fun τ => by
    have := (((hasDerivAt_id' τ).mul (Real.hasDerivAt_sinh τ)).sub (Real.hasDerivAt_cosh τ))
    convert this using 1
    · funext x; simp [kapH]
    · ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_kapH.continuousOn fun τ hτ => ?_
  rw [interior_Ici] at hτ
  rw [(hd τ).deriv]; exact mul_pos hτ (Real.cosh_pos τ)

theorem kapH_eq_exp (τ : ℝ) :
    kapH τ = ((τ - 1) * Real.exp (2 * τ) - (τ + 1)) / (2 * Real.exp τ) := by
  have he := Real.exp_pos τ
  rw [kapH, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, show 2 * τ = τ + τ by ring, Real.exp_add]
  field_simp
  ring

theorem kapH_lo : kapH 1.199678 < 0 := by
  rw [kapH_eq_exp]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h := Real.exp_bound (x := 0.399356) (by norm_num [abs_of_pos]) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  have h2 : Real.exp (2 * 1.199678) = Real.exp 1 ^ 2 * Real.exp 0.399356 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hE := (abs_le.1 h).2
  rw [h2]
  have : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
  nlinarith [Real.exp_pos 0.399356]

theorem kapH_hi : 0 < kapH 1.199679 := by
  rw [kapH_eq_exp]
  refine div_pos ?_ (by positivity)
  have h := Real.exp_bound (x := 0.399358) (by norm_num [abs_of_pos]) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  have h2 : Real.exp (2 * 1.199679) = Real.exp 1 ^ 2 * Real.exp 0.399358 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have he1 := Real.exp_one_gt_d9
  have hE := (abs_le.1 h).1
  rw [h2]
  have : 2.7182818283 ^ 2 < Real.exp 1 ^ 2 := by gcongr
  nlinarith [Real.exp_pos 0.399358]

theorem exists_tau0 : ∃ τ : ℝ, 1.199678 < τ ∧ τ < 1.199679 ∧ kapH τ = 0 := by
  obtain ⟨τ, hτ, h0⟩ := intermediate_value_Ioo (by norm_num : (1.199678 : ℝ) ≤ 1.199679)
    continuous_kapH.continuousOn ⟨kapH_lo, kapH_hi⟩
  exact ⟨τ, hτ.1, hτ.2, h0⟩

/-- **`τ₀ = 1.19968…`**, the positive root of `τ = coth τ`. -/
noncomputable def tau0 : ℝ := Classical.choose exists_tau0

theorem tau0_gt : 1.199678 < tau0 := (Classical.choose_spec exists_tau0).1
theorem tau0_lt : tau0 < 1.199679 := (Classical.choose_spec exists_tau0).2.1
theorem kapH_tau0 : kapH tau0 = 0 := (Classical.choose_spec exists_tau0).2.2
theorem tau0_pos : 0 < tau0 := by linarith [tau0_gt]

theorem kapH_neg_iff {τ : ℝ} (hτ : 0 ≤ τ) : kapH τ ≤ 0 ↔ τ ≤ tau0 := by
  rw [← kapH_tau0]
  exact kapH_strictMonoOn.le_iff_le (mem_Ici.2 hτ) (mem_Ici.2 tau0_pos.le)

/-- `τ₀` is a root of `τ = coth τ`. -/
theorem tau0_eq_coth : tau0 = Real.cosh tau0 / Real.sinh tau0 := by
  have hs := Real.sinh_pos_iff.2 tau0_pos
  have := kapH_tau0
  rw [kapH] at this
  field_simp; linarith

/-- … and the only positive one. -/
theorem eq_tau0_of_eq_coth {τ : ℝ} (hτ : 0 < τ) (h : τ = Real.cosh τ / Real.sinh τ) : τ = tau0 := by
  have hs := Real.sinh_pos_iff.2 hτ
  have h0 : kapH τ = 0 := by
    rw [kapH]; rw [eq_div_iff hs.ne'] at h; linarith
  exact kapH_strictMonoOn.injOn (mem_Ici.2 hτ.le) (mem_Ici.2 tau0_pos.le) (h0.trans kapH_tau0.symm)

/-- `x(τ) = (τ coth τ − τ²)^{1/2}` (10.20.17). -/
noncomputable def kapX (τ : ℝ) : ℝ := Real.sqrt (τ * (Real.cosh τ / Real.sinh τ) - τ ^ 2)

/-- `y(τ) = (τ² − τ tanh τ)^{1/2}` (10.20.17). -/
noncomputable def kapY (τ : ℝ) : ℝ := Real.sqrt (τ ^ 2 - τ * Real.tanh τ)

/-- The point `±x(τ) ± iy(τ)` of 10.20.17 (signs `s₁, s₂ = ±1`). -/
noncomputable def kapPt (s₁ s₂ τ : ℝ) : ℂ := s₁ * kapX τ + s₂ * kapY τ * I

theorem kapX_sq {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ tau0) :
    kapX τ ^ 2 = τ * (Real.cosh τ / Real.sinh τ) - τ ^ 2 := by
  have hs := Real.sinh_pos_iff.2 h0
  have hk := (kapH_neg_iff h0.le).2 h1
  rw [kapX, Real.sq_sqrt]
  rw [kapH] at hk
  rw [show τ * (Real.cosh τ / Real.sinh τ) - τ ^ 2 = τ * (Real.cosh τ - τ * Real.sinh τ) / Real.sinh τ
    by field_simp]
  exact div_nonneg (mul_nonneg h0.le (by linarith)) hs.le

theorem kapY_sq_pos {τ : ℝ} (h0 : 0 < τ) : 0 < τ ^ 2 - τ * Real.tanh τ := by
  have := tanh_lt_self h0; nlinarith

theorem kapY_sq {τ : ℝ} (h0 : 0 < τ) : kapY τ ^ 2 = τ ^ 2 - τ * Real.tanh τ := by
  rw [kapY, Real.sq_sqrt (kapY_sq_pos h0).le]

theorem kapY_pos {τ : ℝ} (h0 : 0 < τ) : 0 < kapY τ := Real.sqrt_pos.2 (kapY_sq_pos h0)

theorem kapPt_eq (s₁ s₂ τ : ℝ) : kapPt s₁ s₂ τ = ⟨s₁ * kapX τ, s₂ * kapY τ⟩ := by
  apply Complex.ext <;> simp [kapPt]

theorem cosh_div_sinh_mul_tanh {τ : ℝ} (h0 : 0 < τ) :
    Real.cosh τ / Real.sinh τ * Real.tanh τ = 1 := by
  have hs := Real.sinh_pos_iff.2 h0
  have hc := Real.cosh_pos τ
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

/-- `τ⁴ − x²y² = τ²(1 − x² + y²)` on the curves. -/
theorem kap_key {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ tau0) :
    τ ^ 2 * τ ^ 2 - kapX τ ^ 2 * kapY τ ^ 2 = τ ^ 2 * (1 - kapX τ ^ 2 + kapY τ ^ 2) := by
  rw [kapX_sq h0 h1, kapY_sq h0]
  linear_combination τ ^ 2 * cosh_div_sinh_mul_tanh h0

/-- On the curves 10.20.17, `w = (1 − z²)^{1/2} = τ − i s₁s₂ x(τ)y(τ)/τ`. -/
theorem cw_kapPt {s₁ s₂ τ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (h0 : 0 < τ)
    (h1 : τ ≤ tau0) :
    cw (kapPt s₁ s₂ τ) = ⟨τ, -(s₁ * s₂ * (kapX τ * kapY τ / τ))⟩ := by
  refine cpow_half_eq_of_sq ?_ (by simpa using h0)
  have key := kap_key h0 h1
  rw [kapPt_eq]
  apply Complex.ext
  · simp only [sq, mul_re, sub_re, one_re]
    field_simp
    linear_combination key + (kapX τ ^ 2 * kapY τ ^ 2) * (s₁ ^ 2 * hs₂ + hs₁) * (-1) +
      τ ^ 2 * kapX τ ^ 2 * hs₁ - τ ^ 2 * kapY τ ^ 2 * hs₂
  · simp only [sq, sub_im, one_im, mul_im]
    field_simp
    ring

theorem two_add_coth_add_tanh {τ : ℝ} (h0 : 0 < τ) :
    2 + Real.cosh τ / Real.sinh τ + Real.tanh τ =
      Real.exp τ ^ 2 * (Real.cosh τ / Real.sinh τ - Real.tanh τ) := by
  have hs := Real.sinh_pos_iff.2 h0
  have hc := Real.cosh_pos τ
  rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
  field_simp
  linear_combination (-(Real.cosh τ + Real.sinh τ) ^ 2) * Real.cosh_sq τ

/-- **The curves 10.20.17 lie on `|z e^w/(1 + w)| = 1`.** -/
theorem kapF_kapPt {s₁ s₂ τ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (h0 : 0 < τ)
    (h1 : τ ≤ tau0) : kapF (kapPt s₁ s₂ τ) = 1 := by
  have hX := kapX_sq h0 h1
  have hY := kapY_sq h0
  have hct := cosh_div_sinh_mul_tanh h0
  have hid := two_add_coth_add_tanh h0
  have hYp := kapY_pos h0
  rw [kapF_eq, cw_kapPt hs₁ hs₂ h0 h1]
  set σ := s₁ * s₂ * (kapX τ * kapY τ / τ)
  have hn1 : ‖(1 : ℂ) + ⟨τ, -σ⟩‖ ^ 2 = (1 + τ) ^ 2 + σ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hnz : ‖kapPt s₁ s₂ τ‖ ^ 2 = kapX τ ^ 2 + kapY τ ^ 2 := by
    rw [kapPt_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination kapX τ ^ 2 * hs₁ + kapY τ ^ 2 * hs₂
  have e : (s₁ * s₂) ^ 2 = 1 := by rw [mul_pow, hs₁, hs₂, one_mul]
  have hσ : σ ^ 2 * τ ^ 2 = kapX τ ^ 2 * kapY τ ^ 2 := by
    calc σ ^ 2 * τ ^ 2 = (s₁ * s₂) ^ 2 * (kapX τ * kapY τ) ^ 2 := by
          simp only [σ]; field_simp
      _ = kapX τ ^ 2 * kapY τ ^ 2 := by rw [e]; ring
  have hsq : ‖(1 : ℂ) + ⟨τ, -σ⟩‖ ^ 2 = (Real.exp τ * ‖kapPt s₁ s₂ τ‖) ^ 2 := by
    rw [hn1, mul_pow (Real.exp τ), hnz]
    have h2 : σ ^ 2 = (Real.cosh τ / Real.sinh τ - τ) * (τ - Real.tanh τ) := by
      have hτ2 : τ ^ 2 ≠ 0 := by positivity
      apply mul_right_cancel₀ hτ2
      rw [hσ, hX, hY]; ring
    rw [h2, hX, hY]
    linear_combination τ * hid - hct
  have hp : 0 < ‖(1 : ℂ) + ⟨τ, -σ⟩‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrArg re h; simp at this; linarith
  have heq : ‖(1 : ℂ) + ⟨τ, -σ⟩‖ = Real.exp τ * ‖kapPt s₁ s₂ τ‖ :=
    (pow_left_inj₀ hp.le (by positivity) two_ne_zero).1 hsq
  have hz : 0 < ‖kapPt s₁ s₂ τ‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrArg im h; rw [kapPt_eq] at this; simp at this
    rcases this with h | h
    · rw [h] at hs₂; norm_num at hs₂
    · linarith
  simp only []
  rw [heq]; field_simp

theorem kapPt_conj (s₁ s₂ τ : ℝ) : conj (kapPt s₁ s₂ τ) = kapPt s₁ (-s₂) τ := by
  rw [kapPt_eq, kapPt_eq]; apply Complex.ext <;> simp

theorem kapPt_neg (s₁ s₂ τ : ℝ) : -kapPt s₁ s₂ τ = kapPt (-s₁) (-s₂) τ := by
  rw [kapPt_eq, kapPt_eq]; apply Complex.ext <;> simp

theorem kapX_tau0 : kapX tau0 = 0 := by
  have := kapX_sq tau0_pos le_rfl
  rw [← tau0_eq_coth] at this
  have h2 : kapX tau0 ^ 2 = 0 := by rw [this]; ring
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

/-- The constant `c = (τ₀² − 1)^{1/2}` of 10.20.18. -/
noncomputable def kapC : ℝ := Real.sqrt (tau0 ^ 2 - 1)

theorem tau0_mul_tanh : tau0 * Real.tanh tau0 = 1 := by
  have hs := Real.sinh_pos_iff.2 tau0_pos
  have hc := Real.cosh_pos tau0
  have h := tau0_eq_coth
  rw [Real.tanh_eq_sinh_div_cosh]
  calc tau0 * (Real.sinh tau0 / Real.cosh tau0) =
      Real.cosh tau0 / Real.sinh tau0 * (Real.sinh tau0 / Real.cosh tau0) := by rw [← h]
    _ = 1 := by field_simp

theorem kapY_tau0 : kapY tau0 = kapC := by rw [kapY, kapC, tau0_mul_tanh]

theorem kapPt_tau0 (s₁ s₂ : ℝ) : kapPt s₁ s₂ tau0 = s₂ * kapC * I := by
  rw [kapPt, kapX_tau0, kapY_tau0]; simp

/-- **DLMF 10.20.18**: `c = (τ₀² − 1)^{1/2} = 0.66274…`. -/
theorem dlmf_10_20_18 : 0.66274 < kapC ∧ kapC < 0.66275 := by
  have h1 := tau0_gt
  have h2 := tau0_lt
  constructor
  · rw [kapC, Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [kapC, Real.sqrt_lt' (by norm_num)]; nlinarith

/-! ### Every point of the Kapteyn curve lies on 10.20.17 -/

theorem kapY_le {τ : ℝ} (h0 : 0 < τ) : kapY τ ≤ τ := by
  rw [kapY]
  refine Real.sqrt_le_iff.2 ⟨h0.le, ?_⟩
  have : 0 ≤ Real.tanh τ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_pos_iff.2 h0).le (Real.cosh_pos τ).le
  nlinarith

theorem half_le_kapX {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) : 1 / 2 ≤ kapX τ := by
  have hτ0 : τ ≤ tau0 := by linarith [tau0_gt]
  rw [kapX, Real.le_sqrt' (by norm_num)]
  have hs := Real.sinh_pos_iff.2 h0
  have ht := tanh_lt_self h0
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos τ)] at ht
  have : 1 ≤ τ * (Real.cosh τ / Real.sinh τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hs]; linarith
  nlinarith

theorem continuousOn_kapX : ContinuousOn kapX (Ioi 0) := by
  refine Real.continuous_sqrt.comp_continuousOn ?_
  refine ((continuousOn_id.mul (Real.continuous_cosh.continuousOn.div
    Real.continuous_sinh.continuousOn fun x hx => (Real.sinh_pos_iff.2 hx).ne')).sub
    (continuousOn_id.pow 2))

theorem continuous_kapY : Continuous kapY := by
  have ht : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  unfold kapY
  rw [ht]
  exact Real.continuous_sqrt.comp ((continuous_id.pow 2).sub (continuous_id.mul
    (Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne')))

theorem kapPt_one_one (τ : ℝ) : kapPt 1 1 τ = ⟨kapX τ, kapY τ⟩ := by simp [kapPt_eq]

/-- A point of the first quadrant with `F = 1` is `x(τ) + iy(τ)`, `0 < τ ≤ τ₀`. -/
theorem exists_kapPt_of_quadrant {z : ℂ} (hF : kapF z = 1) (hre : 0 ≤ z.re) (him : 0 < z.im) :
    ∃ τ ∈ Ioc 0 tau0, z = kapPt 1 1 τ := by
  set d : ℝ → ℝ := fun τ => kapY τ * z.re - kapX τ * z.im
  set τ₁ := min (1 / 2) (z.im / (4 * (z.re + 1)))
  have hτ₁ : 0 < τ₁ := lt_min (by norm_num) (by positivity)
  have hτ₁h : τ₁ ≤ 1 / 2 := min_le_left _ _
  have hτ₁0 : τ₁ ≤ tau0 := by linarith [tau0_gt]
  have hd₁ : d τ₁ ≤ 0 := by
    have hY := kapY_le hτ₁
    have hX := half_le_kapX hτ₁ hτ₁h
    have hm : τ₁ * (4 * (z.re + 1)) ≤ z.im := by
      have := min_le_right (1 / 2 : ℝ) (z.im / (4 * (z.re + 1)))
      rwa [le_div_iff₀ (by positivity)] at this
    simp only [d]
    nlinarith [mul_le_mul_of_nonneg_right hY hre]
  have hd₀ : 0 ≤ d tau0 := by
    simp only [d, kapX_tau0, zero_mul, sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hre
  have hcont : ContinuousOn d (Icc τ₁ tau0) := by
    refine (continuous_kapY.continuousOn.mul continuousOn_const).sub
      ((continuousOn_kapX.mono fun x (hx : x ∈ Icc τ₁ tau0) =>
        (show (0 : ℝ) < x from lt_of_lt_of_le hτ₁ hx.1)).mul continuousOn_const)
  obtain ⟨τ, hτ, hdτ⟩ := intermediate_value_Icc hτ₁0 hcont ⟨hd₁, hd₀⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le hτ₁ hτ.1
  refine ⟨τ, ⟨hτ0, hτ.2⟩, ?_⟩
  -- `x(τ) + iy(τ) = λz` with `λ = y(τ)/ℑz`, and `F` is injective along the ray
  set l := kapY τ / z.im
  have hl : 0 < l := div_pos (kapY_pos hτ0) him
  have hpz : kapPt 1 1 τ = (l : ℂ) * z := by
    rw [kapPt_one_one]
    apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, l]
      simp only [d] at hdτ
      field_simp; linarith
    · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, l]
      field_simp
  have hF' : kapF ((l : ℂ) * z) = kapF ((1 : ℝ) * z) := by
    rw [← hpz, kapF_kapPt (by norm_num) (by norm_num) hτ0 hτ.2, ofReal_one, one_mul, hF]
  have := (kapF_ray_strictMono him.ne').injOn (mem_Ici.2 hl.le) (mem_Ici.2 zero_le_one) hF'
  rw [hpz, this, ofReal_one, one_mul]

/-- `F(z̄) = F(z)`. -/
theorem kapF_conj (z : ℂ) : kapF (conj z) = kapF z := by
  have key : ∀ v : ℂ, kapF v = ‖v‖ * Real.exp (Real.sqrt ((‖1 - v ^ 2‖ + (1 - v ^ 2).re) / 2)) /
      Real.sqrt (1 + 2 * Real.sqrt ((‖1 - v ^ 2‖ + (1 - v ^ 2).re) / 2) + ‖1 - v ^ 2‖) := by
    intro v
    have hs := cw_sq v
    have h2 := two_re_sq_of_sq_eq hs
    have hn := norm_one_add_sq_of_sq_eq hs
    have ha : (cw v).re = Real.sqrt ((‖1 - v ^ 2‖ + (1 - v ^ 2).re) / 2) := by
      rw [← h2, show 2 * (cw v).re ^ 2 / 2 = (cw v).re ^ 2 by ring]
      exact (Real.sqrt_sq (zero_le_re_cpow_half _)).symm
    rw [kapF_eq, ← ha, ← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [key, key]
  have h1 : 1 - conj z ^ 2 = conj (1 - z ^ 2) := by simp
  rw [h1, Complex.norm_conj, Complex.conj_re, Complex.norm_conj]

/-! ### The curves `BP₁E₁`, `BP₂E₂` and the domain `𝐊` -/

/-- The curve `BP₁E₁` (upper half-plane; 10.20.17 with the upper `±i` sign; `B = 1`, `E₁ = −1`,
the end points being the limits `τ → 0`). -/
def kapCurveU : Set ℂ := {1, -1} ∪ {z | ∃ τ ∈ Ioc 0 tau0, ∃ s : ℝ, s ^ 2 = 1 ∧ z = kapPt s 1 τ}

/-- The curve `BP₂E₂` (lower half-plane). -/
def kapCurveL : Set ℂ := {1, -1} ∪ {z | ∃ τ ∈ Ioc 0 tau0, ∃ s : ℝ, s ^ 2 = 1 ∧ z = kapPt s (-1) τ}

/-- The closed curve `BP₁E₁ ∪ BP₂E₂` bounding `𝐊`. -/
def kapGamma : Set ℂ := kapCurveU ∪ kapCurveL

theorem kapF_neg_one : kapF (-1) = 1 := by rw [kapF_neg, kapF_one]

/-- **DLMF 10.20.17**: the curves `BP₁E₁`, `BP₂E₂` given parametrically by
`z = ±(τ coth τ − τ²)^{1/2} ± i(τ² − τ tanh τ)^{1/2}`, `0 ≤ τ ≤ τ₀`, are exactly the Kapteyn curve
`|z e^{(1 − z²)^{1/2}}/(1 + (1 − z²)^{1/2})| = 1`, `|z| ≤ 1`. -/
theorem dlmf_10_20_17 : kapGamma = {z | kapF z = 1 ∧ ‖z‖ ≤ 1} := by
  ext z
  constructor
  · have hpt : ∀ τ ∈ Ioc 0 tau0, ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
        kapF (kapPt s₁ s₂ τ) = 1 ∧ ‖kapPt s₁ s₂ τ‖ ≤ 1 := by
      intro τ hτ s₁ s₂ h1 h2
      have hF := kapF_kapPt h1 h2 hτ.1 hτ.2
      refine ⟨hF, not_lt.1 fun hlt => ?_⟩
      have him : (kapPt s₁ s₂ τ).im ≠ 0 := by
        rw [kapPt_eq]; simp only
        refine mul_ne_zero (fun h => by rw [h] at h2; norm_num at h2) (kapY_pos hτ.1).ne'
      exact (one_lt_kapF hlt him).ne' hF
    rintro (((h | h) | ⟨τ, hτ, s, hs, rfl⟩) | ((h | h) | ⟨τ, hτ, s, hs, rfl⟩))
    all_goals first
      | (rw [h]; simp [kapF_one, kapF_neg_one])
      | exact hpt τ hτ _ _ hs (by norm_num)
  · rintro ⟨hF, hn⟩
    rcases eq_or_ne z.im 0 with him | him
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
      rw [Complex.norm_real, Real.norm_eq_abs] at hn
      rcases hn.lt_or_eq with hlt | heq
      · exact absurd hF (kapF_real_lt_one hlt).ne
      · left; left
        rcases abs_eq (zero_le_one) |>.1 heq with h | h
        · simp [h]
        · simp [h]
    · have up : ∀ v : ℂ, kapF v = 1 → 0 ≤ v.re → 0 < v.im → ∃ τ ∈ Ioc 0 tau0, v = kapPt 1 1 τ :=
        fun v h1 h2 h3 => exists_kapPt_of_quadrant h1 h2 h3
      rcases lt_or_gt_of_ne him with hi | hi
      · rcases le_or_gt 0 z.re with hr | hr
        · obtain ⟨τ, hτ, hz⟩ := up (conj z) (by rw [kapF_conj, hF]) (by simpa) (by simpa)
          right; right
          refine ⟨τ, hτ, 1, by norm_num, ?_⟩
          rw [← kapPt_conj, ← hz, conj_conj]
        · obtain ⟨τ, hτ, hz⟩ := up (-z) (by rw [kapF_neg, hF]) (by simp; linarith) (by simpa)
          right; right
          refine ⟨τ, hτ, -1, by norm_num, ?_⟩
          rw [← neg_neg z, hz, kapPt_neg]
      · rcases le_or_gt 0 z.re with hr | hr
        · obtain ⟨τ, hτ, hz⟩ := up z hF hr hi
          left; right; exact ⟨τ, hτ, 1, by norm_num, hz⟩
        · obtain ⟨τ, hτ, hz⟩ := up (-conj z) (by rw [kapF_neg, kapF_conj, hF])
            (by simp; linarith) (by simpa)
          left; right
          refine ⟨τ, hτ, -1, by norm_num, ?_⟩
          rw [← neg_neg z, ← conj_conj z, ← map_neg, hz, kapPt_conj, kapPt_neg]; norm_num

/-- **`P₁, P₂ = ±ic`**: the curves meet the imaginary axis exactly at `±ic` (10.20.18). -/
theorem kapGamma_inter_imag : kapGamma ∩ {z | z.re = 0} = {(kapC : ℂ) * I, -((kapC : ℂ) * I)} := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hz, hre⟩
    have key : ∀ τ ∈ Ioc 0 tau0, ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → (kapPt s₁ s₂ τ).re = 0 →
        kapPt s₁ s₂ τ = s₂ * kapC * I := by
      intro τ hτ s₁ s₂ hs h
      rw [kapPt_eq] at h; simp only at h
      have hX : kapX τ = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · rw [h] at hs; norm_num at hs
        · exact h
      have hX2 := kapX_sq hτ.1 hτ.2
      rw [hX] at hX2
      have hs' := Real.sinh_pos_iff.2 hτ.1
      have hc : τ = Real.cosh τ / Real.sinh τ := by
        have : τ * (Real.cosh τ / Real.sinh τ - τ) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hτ.1.ne'
        · linarith
      rw [eq_tau0_of_eq_coth hτ.1 hc, kapPt_tau0]
    rcases hz with ((h | h) | ⟨τ, hτ, s, hs, rfl⟩) | ((h | h) | ⟨τ, hτ, s, hs, rfl⟩)
    · subst h; simp at hre
    · subst h; simp at hre
    · left; simpa using key τ hτ s 1 hs hre
    · subst h; simp at hre
    · subst h; simp at hre
    · right; have := key τ hτ s (-1) hs hre; rw [this]; push_cast; ring
  · rintro (rfl | rfl)
    · refine ⟨Or.inl (Or.inr ⟨tau0, ⟨tau0_pos, le_rfl⟩, 1, by norm_num, ?_⟩), by simp⟩
      rw [kapPt_tau0]; simp
    · refine ⟨Or.inr (Or.inr ⟨tau0, ⟨tau0_pos, le_rfl⟩, 1, by norm_num, ?_⟩), by simp⟩
      rw [kapPt_tau0]; push_cast; ring

/-- **The domain `𝐊`**: the closed domain bounded by `BP₁E₁ ∪ BP₂E₂` — the curve together with
the bounded components of its complement. -/
def domK : Set ℂ :=
  kapGamma ∪ {z | z ∉ kapGamma ∧ Bornology.IsBounded (connectedComponentIn kapGammaᶜ z)}

theorem one_sub_sq_mem_slit_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    1 - z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  obtain ⟨hre, him⟩ := h
  have hn : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hle := Complex.re_le_norm (z ^ 2)
  have hre' : (z ^ 2).re = 1 := by simp only [sub_re, one_re] at hre; linarith
  have him' : (z ^ 2).im = 0 := by simpa using him
  have hz2 : z ^ 2 = 1 := Complex.ext (by simpa using hre') (by simpa using him')
  have : (z - 1) * (z + 1) = 0 := by linear_combination hz2
  rcases mul_eq_zero.1 this with h | h
  · exact h1 (sub_eq_zero.1 h)
  · exact h2 (eq_neg_of_add_eq_zero_left h)

theorem continuousAt_kapF {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) : ContinuousAt kapF z := by
  have hc : ContinuousAt cw z :=
    (continuousAt_cpow_const_of_re_pos (by
      rw [mem_slitPlane_iff] at hz; rcases hz with h | h; exact Or.inl h.le; exact Or.inr h)
      (by norm_num)).comp (by fun_prop : Continuous fun z : ℂ => 1 - z ^ 2).continuousAt
  exact ((continuousAt_id.mul (Complex.continuous_exp.continuousAt.comp hc)).div
    (continuousAt_const.add hc) (one_add_cw_ne_zero z)).norm

theorem norm_lt_one_of_kapF_lt {z : ℂ} (h : kapF z < 1) : ‖z‖ < 1 :=
  not_le.1 fun h' => (one_le_kapF_of_one_le_norm h').not_gt h

/-- **`𝐊 = {|z e^w/(1 + w)| ≤ 1, |z| ≤ 1}`.** -/
theorem domK_eq : domK = {z | kapF z ≤ 1 ∧ ‖z‖ ≤ 1} := by
  set Γ := kapGamma
  set U := {z : ℂ | kapF z < 1}
  set W := {z : ℂ | 1 < ‖z‖} ∪ {z | 1 < kapF z}
  have hΓ : Γ = {z | kapF z = 1 ∧ ‖z‖ ≤ 1} := dlmf_10_20_17
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hn := norm_lt_one_of_kapF_lt hz
    have hc := continuousAt_kapF (one_sub_sq_mem_slit_of_norm_le hn.le
      (by rintro rfl; simp [U, kapF_one] at hz) (by rintro rfl; simp [U, kapF_neg_one] at hz))
    exact hc.preimage_mem_nhds (Iio_mem_nhds hz)
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    rcases hz with hz | hz
    · exact mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        (subset_union_left)
    · rcases lt_or_ge 1 ‖z‖ with hn | hn
      · exact mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hn)
          (subset_union_left)
      · have hc := continuousAt_kapF (one_sub_sq_mem_slit_of_norm_le hn
          (by rintro rfl; simp [kapF_one] at hz) (by rintro rfl; simp [kapF_neg_one] at hz))
        exact mem_of_superset (hc.preimage_mem_nhds (Ioi_mem_nhds hz)) subset_union_right
  have hUW : Disjoint U W := by
    rw [Set.disjoint_left]
    rintro z hzU (hz | hz)
    · exact (one_le_kapF_of_one_le_norm hz.le).not_gt hzU
    · exact lt_asymm (show kapF z < 1 from hzU) (show 1 < kapF z from hz)
  have hcov : Γᶜ ⊆ U ∪ W := by
    intro z hz
    rw [hΓ] at hz
    rcases lt_or_ge 1 ‖z‖ with hn | hn
    · exact Or.inr (Or.inl hn)
    · rcases lt_trichotomy (kapF z) 1 with h | h | h
      · exact Or.inl h
      · exact absurd ⟨h, hn⟩ hz
      · exact Or.inr (Or.inr h)
  have hUΓ : U ⊆ Γᶜ := fun z hz hzΓ => by
    rw [hΓ] at hzΓ; exact (ne_of_lt hz) hzΓ.1
  have hWΓ : W ⊆ Γᶜ := fun z hz hzΓ => by
    rw [hΓ] at hzΓ
    rcases hz with hz | hz
    · exact not_lt.2 hzΓ.2 hz
    · exact (ne_of_gt hz) hzΓ.1
  -- `U` is star-shaped about `0`
  have hUpre : IsPreconnected U := by
    have hstar : StarConvex ℝ 0 U := by
      intro z hz a b ha hb hab
      simp only [smul_zero, zero_add, U, mem_ofPred_eq]
      rcases hb.eq_or_lt with h | h
      · rw [← h]; simp [kapF_zero]
      · have := kapF_le_smul (z := b • z) (t := 1 / b) (by rw [le_div_iff₀ h]; linarith)
        rw [Complex.real_smul, ← mul_assoc, ← ofReal_mul, one_div, inv_mul_cancel₀ h.ne',
          ofReal_one, one_mul] at this
        exact this.trans_lt hz
    have h0 : (0 : ℂ) ∈ U := by simp [U, kapF_zero]
    exact (hstar.isPathConnected h0).isConnected.isPreconnected
  have hUb : Bornology.IsBounded U :=
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
      simpa using norm_lt_one_of_kapF_lt hz
  -- components
  have hcompU : ∀ z ∈ U, Bornology.IsBounded (connectedComponentIn Γᶜ z) := by
    intro z hz
    refine hUb.subset ?_
    exact (isPreconnected_connectedComponentIn).subset_left_of_subset_union hU hW hUW
      ((connectedComponentIn_subset _ _).trans hcov)
      ⟨z, mem_connectedComponentIn (hUΓ hz), hz⟩
  have hcompW : ∀ z ∈ W, ¬ Bornology.IsBounded (connectedComponentIn Γᶜ z) := by
    intro z hz hb
    have hz0 : z ≠ 0 := by
      rintro rfl
      rcases hz with hz | hz
      · change (1 : ℝ) < ‖(0 : ℂ)‖ at hz; rw [norm_zero] at hz; linarith
      · change (1 : ℝ) < kapF 0 at hz; rw [kapF_zero] at hz; linarith
    set R := (fun t : ℝ => (t : ℂ) * z) '' Ici 1
    have hRW : R ⊆ W := by
      rintro _ ⟨t, ht, rfl⟩
      rcases hz with hz | hz
      · have hz' : 1 < ‖z‖ := hz
        have ht' : 1 ≤ t := ht
        left; show 1 < ‖(t : ℂ) * z‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ t by linarith)]
        nlinarith
      · right; exact hz.trans_le (kapF_le_smul ht)
    have hRc : IsPreconnected R :=
      (isPreconnected_Ici).image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * z).continuousOn
    have hzR : z ∈ R := ⟨1, mem_Ici.2 le_rfl, by simp⟩
    have hsub := hRc.subset_connectedComponentIn hzR (hRW.trans hWΓ)
    obtain ⟨C, hC⟩ := (hb.subset hsub).exists_norm_le
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have := hC (((C + 1) / ‖z‖ + 1 : ℝ) * z) ⟨(C + 1) / ‖z‖ + 1, by
      rw [mem_Ici]
      have : 0 ≤ C := (norm_nonneg z).trans (hC z hzR)
      have : 0 ≤ (C + 1) / ‖z‖ := by positivity
      linarith, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
      have : 0 ≤ C := (norm_nonneg z).trans (hC z hzR); positivity)] at this
    rw [add_mul, div_mul_cancel₀ _ hn.ne'] at this
    linarith
  ext z
  simp only [domK, mem_union, mem_ofPred_eq]
  constructor
  · rintro (hz | ⟨hz, hb⟩)
    · rw [dlmf_10_20_17] at hz; exact ⟨hz.1.le, hz.2⟩
    · rcases hcov hz with h | h
      · exact ⟨h.le, (norm_lt_one_of_kapF_lt h).le⟩
      · exact absurd hb (hcompW z h)
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · right; exact ⟨hUΓ h, hcompU z h⟩
    · left; rw [dlmf_10_20_17]; exact ⟨h, h2⟩

/-- **`kapteynRegion = 𝐊 ∪ {x ∈ ℝ : |x| ≥ 1}`** (`|z e^w/(1 + w)| = 1` on the real rays). -/
theorem kapteynRegion_eq_domK : kapteynRegion = domK ∪ {z | z.im = 0 ∧ 1 ≤ ‖z‖} := by
  rw [kapteynRegion_eq, domK_eq]
  ext z
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · intro h
    rcases le_or_gt ‖z‖ 1 with hn | hn
    · exact Or.inl ⟨h, hn⟩
    · right
      refine ⟨not_not.1 fun him => ?_, hn.le⟩
      exact (one_lt_kapF hn him).not_ge h
  · rintro (h | ⟨him, hn⟩)
    · exact h.1
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
      rw [Complex.norm_real, Real.norm_eq_abs] at hn
      exact (kapF_real_of_one_le hn).le

/-- **DLMF 10.14.9** on `𝐊`: `|J_n(nz)| ≤ 1`, `z ∈ 𝐊`. -/
theorem dlmf_10_14_9_domK (n : ℕ) {z : ℂ} (hz : z ∈ domK) : ‖besselJ n (n * z)‖ ≤ 1 :=
  dlmf_10_14_9 n (by rw [kapteynRegion_eq_domK]; exact Or.inl hz)

end Azurite.DLMF
