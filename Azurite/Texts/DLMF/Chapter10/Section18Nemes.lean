/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8NemesBound
public import Azurite.Texts.DLMF.Chapter10.Section18Joint
public import Azurite.Texts.DLMF.Chapter10.Section18NemesK

@[expose] public section

/-!
# The phase `θ_ν` as an integral over the imaginary axis (after Nemes 2021)

With `F(z) = (2z/π)^{½}e^zK_ν(z)` (`besselKN`, zero-free with principal logarithm in `|ph z| ≤ π` for `0 < ν < 3/2`, `ν ≠ ½, 1`) put

  `φ(z) = (ln F(−iz) − ln F(iz))/(2i)`,  `ℜz ≥ 0`   (`bnPhi`).

`φ` is continuous on `ℜz ≥ 0` (also at `0`), holomorphic inside, `O(1/z)`, and `φ(z̄) = conj φ(z)`. On the positive axis
`φ(x) = θ_ν(x) − x + (½ν + ¼)π` (`bnPhi_ofReal`); on the imaginary axis `ℜφ(is) = −½α(s)`, `α(s) = ph(πI_ν(s) + sin(νπ)K_ν(s) + i cos(νπ)K_ν(s))`
(`re_bnPhi_mul_I`). So (`bnTheta_repr`)

  `θ_ν(x) = x − (½ν + ¼)π − (x/π)∫₀^∞ α(s)/(x² + s²)ds`,

and `α` has the constant sign of `cos νπ` and decays like `e^{−2s}`.
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-! ### `φ` -/

/-- `φ(z) = (ln F(−iz) − ln F(iz))/(2i)`, `φ(0) = ½π(ν − ½)`. -/
noncomputable def bnPhi (ν : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then ((π / 2 * (ν - 1 / 2) : ℝ) : ℂ) else
    (log (besselKN ν (log z - π / 2 * I)) - log (besselKN ν (log z + π / 2 * I))) / (2 * I)

theorem bnPhi_of_ne (ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    bnPhi ν z = (log (besselKN ν (log z - π / 2 * I)) - log (besselKN ν (log z + π / 2 * I))) / (2 * I) := by
  simp only [bnPhi, hz, ↓reduceIte]

/-- For `ℜz ≥ 0`, `ln z ∓ ½πi` is in the strip `|ℑv| ≤ π`. -/
theorem abs_im_log_shift {z : ℂ} (hz : 0 ≤ z.re) : |(log z - π / 2 * I).im| ≤ π ∧ |(log z + π / 2 * I).im| ≤ π := by
  have h := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hz)
  have := Real.pi_pos
  constructor <;> rw [abs_le] <;> constructor <;> simp [log_im] <;> linarith

section

variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 3 / 2) (hint : ν ≠ 1) (hhalf : ν ≠ 1 / 2)
include h0 h1 hint

theorem bn_not_int (n : ℤ) : ν ≠ n := fun h => by
  rw [h] at h0 h1 hint
  have a : (0 : ℤ) < n := by exact_mod_cast h0
  have b : n < 2 := by
    have : (n : ℝ) < 2 := by linarith
    exact_mod_cast this
  exact hint (by rw [show n = 1 by omega]; norm_num)

include hhalf

/-- `ln F(v) − (½ − ν)v` has a limit as `ℜv → −∞` in the strip. -/
theorem tendsto_log_besselKN_zero : ∃ ℓ : ℂ,
    Tendsto (fun v : ℂ => log (besselKN ν v) - (1 / 2 - ν) * v) (comap re atBot ⊓ 𝓟 {v | |v.im| ≤ π}) (𝓝 ℓ) := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc, ht⟩ := tendsto_besselKN_zero h0 (bn_not_int h0 h1 hint)
  have hcs : (c : ℂ) ∈ slitPlane := ofReal_mem_slitPlane hc
  have hl := (continuousAt_clog hcs).tendsto.comp ht
  refine ⟨log c, (hl.mono_left inf_le_left).congr' ?_⟩
  -- the argument of `u = Fz^{ν−½}` is small
  set δ := π - |1 / 2 - ν| * π
  have hδ : 0 < δ := by
    have : |1 / 2 - ν| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    simp only [δ]; nlinarith
  have harg : ∀ᶠ v in comap re atBot, |(log (besselKN ν v * cexp ((ν - 1 / 2) * v))).im| < δ := by
    have h2 := (continuous_im.tendsto _).comp hl
    have h3 : (log (c : ℂ)).im = 0 := by rw [log_im, arg_ofReal_of_nonneg hc.le]
    rw [h3] at h2
    have := h2.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const hδ
  have hstrip : ∀ᶠ v : ℂ in comap re atBot ⊓ 𝓟 {v | |v.im| ≤ π}, |v.im| ≤ π := mem_inf_of_right (mem_principal_self _)
  filter_upwards [harg.filter_mono inf_le_left, hstrip] with v hv hs
  simp only [Function.comp_apply]
  have hF := slitPlane_ne_zero (besselKN_mem_slitPlane h0 h1 hint hhalf hs)
  set u := besselKN ν v * cexp ((ν - 1 / 2) * v) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hF (Complex.exp_ne_zero _)
  have e : besselKN ν v = cexp (log u + (1 / 2 - ν) * v) := by
    rw [Complex.exp_add, Complex.exp_log hu0, hu, mul_assoc, ← Complex.exp_add, show (ν - 1 / 2 : ℂ) * v + (1 / 2 - ν) * v = 0 by ring,
      Complex.exp_zero, mul_one]
  have him : ((1 / 2 - ν : ℂ) * v).im = (1 / 2 - ν) * v.im := by
    rw [show (1 / 2 - ν : ℂ) = ((1 / 2 - ν : ℝ) : ℂ) by push_cast; ring, im_ofReal_mul]
  have hb : |(1 / 2 - ν) * v.im| ≤ |1 / 2 - ν| * π := by rw [abs_mul]; gcongr
  have hsum : |(log u + (1 / 2 - ν) * v).im| < π := by
    rw [add_im, him]
    calc _ ≤ |(log u).im| + |(1 / 2 - ν) * v.im| := abs_add_le _ _
      _ < δ + |1 / 2 - ν| * π := by linarith
      _ = π := by simp only [δ]; ring
  rw [e, log_exp (abs_lt.1 hsum).1 (abs_lt.1 hsum).2.le]; ring

theorem continuousOn_bnPhi : ContinuousOn (bnPhi ν) closedRHP := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨ℓ, hℓ⟩ := tendsto_log_besselKN_zero h0 h1 hint hhalf
    rw [← continuousWithinAt_sdiff_self]
    have hre : Tendsto (fun z : ℂ => (log z).re) (𝓝[closedRHP \ {0}] 0) atBot := by
      have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[closedRHP \ {0}] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_norm (E := ℂ)).tendsto 0
          rw [norm_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.2 hz.2
      exact (Real.tendsto_log_nhdsGT_zero.comp hn).congr fun z => (log_re z).symm
    have hmem : ∀ᶠ z : ℂ in 𝓝[closedRHP \ {0}] 0, z ∈ closedRHP \ {0} := self_mem_nhdsWithin
    have t1 : Tendsto (fun z : ℂ => log z - π / 2 * I) (𝓝[closedRHP \ {0}] 0) (comap re atBot ⊓ 𝓟 {v | |v.im| ≤ π}) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (hre.congr fun z => by simp), tendsto_principal.2 ?_⟩
      filter_upwards [hmem] with z hz using (abs_im_log_shift hz.1).1
    have t2 : Tendsto (fun z : ℂ => log z + π / 2 * I) (𝓝[closedRHP \ {0}] 0) (comap re atBot ⊓ 𝓟 {v | |v.im| ≤ π}) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (hre.congr fun z => by simp), tendsto_principal.2 ?_⟩
      filter_upwards [hmem] with z hz using (abs_im_log_shift hz.1).2
    have h := (((hℓ.comp t1).sub (hℓ.comp t2)).sub_const ((1 / 2 - ν) * (π * I))).div_const (2 * I)
    have hv : (ℓ - ℓ - (1 / 2 - ν) * (π * I)) / (2 * I) = bnPhi ν 0 := by
      simp only [bnPhi, ↓reduceIte]; push_cast; field_simp; ring
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [hmem] with z hz
    rw [bnPhi_of_ne ν hz.2]
    simp only [Function.comp_apply]
    ring
  · have hs : z ∈ slitPlane := by
      rcases (show (0 : ℝ) ≤ z.re from hz).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun hi => hz0 (Complex.ext h.symm hi)
    have hF (s : ℂ) (hs' : |(log z + s).im| ≤ π) : ContinuousAt (fun z => log (besselKN ν (log z + s))) z :=
      ContinuousAt.clog ((continuous_besselKN ν).continuousAt.comp ((continuousAt_clog hs).add continuousAt_const))
        (besselKN_mem_slitPlane h0 h1 hint hhalf hs')
    obtain ⟨a, b⟩ := abs_im_log_shift hz
    have h := ((hF (-(π / 2 * I)) (by rwa [← sub_eq_add_neg])).sub (hF (π / 2 * I) b)).div_const (2 * I)
    refine (h.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    rw [bnPhi_of_ne ν hw, sub_eq_add_neg (log w)]; rfl

theorem differentiableOn_bnPhi : DifferentiableOn ℂ (bnPhi ν) openRHP := fun z hz => by
  have hz' : (0 : ℝ) < z.re := hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
  have hs : z ∈ slitPlane := Or.inl hz'
  have hF (s : ℂ) (hs' : |(log z + s).im| ≤ π) : DifferentiableAt ℂ (fun z => log (besselKN ν (log z + s))) z :=
    DifferentiableAt.clog (((differentiable_besselKN ν) _).comp z ((differentiableAt_log hs).add_const s))
      (besselKN_mem_slitPlane h0 h1 hint hhalf hs')
  obtain ⟨a, b⟩ := abs_im_log_shift hz'.le
  have h := ((hF (-(π / 2 * I)) (by rwa [← sub_eq_add_neg])).sub (hF (π / 2 * I) b)).div_const (2 * I)
  refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
  rw [bnPhi_of_ne ν hw, sub_eq_add_neg (log w)]; rfl

omit h0 h1 hint hhalf in
/-- `|ln F(v)| ≤ 2C/|z|` far out. -/
theorem exists_log_besselKN_bound (ν : ℝ) : ∃ C R : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ v : ℂ, R ≤ Real.exp v.re → |v.im| ≤ π →
    ‖log (besselKN ν v)‖ ≤ C / Real.exp v.re := by
  obtain ⟨C, hC, h⟩ := norm_besselKN_sub_one_le (ν : ℂ)
  refine ⟨3 / 2 * C, max 1 (2 * C), le_max_left _ _, by positivity, fun v hv hi => ?_⟩
  have he := Real.exp_pos v.re
  have h1 : 0 ≤ v.re := Real.one_le_exp_iff.1 ((le_max_left _ _).trans hv)
  have h2 := h v h1 hi
  have h3 : C * Real.exp (-v.re) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he]
    have := (le_max_right 1 (2 * C)).trans hv; linarith
  have h4 := norm_log_one_add_half_le_self (z := besselKN ν v - 1) (h2.trans h3)
  rw [add_sub_cancel] at h4
  refine h4.trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv] at h2
  rw [mul_div_assoc]; gcongr

theorem bnPhi_bound : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖bnPhi ν z‖ ≤ C / ‖z‖ := by
  obtain ⟨C, R, hR, hC, h⟩ := exists_log_besselKN_bound ν
  refine rhp_bound_of_far (continuousOn_bnPhi h0 h1 hint hhalf) (C := C) (R := R) fun z hz hzR => ?_
  have hn : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hn
  obtain ⟨a, b⟩ := abs_im_log_shift hz
  have e : Real.exp (log z).re = ‖z‖ := by rw [log_re, Real.exp_log hn]
  have e1 : (log z - π / 2 * I).re = (log z).re := by simp
  have e2 : (log z + π / 2 * I).re = (log z).re := by simp
  have k1 := h _ (by rw [e1, e]; exact hzR) a
  have k2 := h _ (by rw [e2, e]; exact hzR) b
  rw [e1, e] at k1
  rw [e2, e] at k2
  rw [bnPhi_of_ne ν hz0, norm_div, norm_mul, Complex.norm_two, norm_I, mul_one, div_le_iff₀ two_pos]
  exact (norm_sub_le _ _).trans (by linarith)

theorem bnPhi_conj {z : ℂ} (hz : 0 ≤ z.re) : bnPhi ν (conj z) = conj (bnPhi ν z) := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero]; simp only [bnPhi, ↓reduceIte, conj_ofReal]
  have harg : arg z ≠ π := fun h => by
    have := abs_arg_le_pi_div_two_iff.2 hz
    rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  obtain ⟨a, b⟩ := abs_im_log_shift hz
  have hc (v : ℂ) (hv : |v.im| ≤ π) : log (besselKN ν (conj v)) = conj (log (besselKN ν v)) := by
    rw [besselKN_conj, log_conj _ (slitPlane_arg_ne_pi (besselKN_mem_slitPlane h0 h1 hint hhalf hv))]
  have e1 : log (conj z) - π / 2 * I = conj (log z + π / 2 * I) := by
    rw [log_conj _ harg]; simp only [map_add, map_mul, conj_I, map_div₀, conj_ofReal, map_ofNat]; ring
  have e2 : log (conj z) + π / 2 * I = conj (log z - π / 2 * I) := by
    rw [log_conj _ harg]; simp only [map_sub, map_mul, conj_I, map_div₀, conj_ofReal, map_ofNat]; ring
  rw [bnPhi_of_ne ν hz0, bnPhi_of_ne ν ((map_ne_zero _).2 hz0), e1, e2, hc _ a, hc _ b]
  simp only [map_div₀, map_sub, map_mul, conj_I, map_ofNat]
  field_simp; ring

/-! ### The positive axis -/

/-- `φ(x) = θ_ν(x) − x + (½ν + ¼)π`, `x > 0`. -/
theorem bnPhi_ofReal {x : ℝ} (hx : 0 < x) : bnPhi ν x = ((besselTheta ν x - x + (ν / 2 + 1 / 4) * π : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  -- the principal argument of `F(−ix)`
  set A : ℝ → ℝ := fun x => arg (besselKN ν (Real.log x - π / 2 * I)) with hA
  have hstrip (x : ℝ) : |(((Real.log x : ℝ) : ℂ) - π / 2 * I).im| ≤ π := by
    simp only [sub_im, ofReal_im, mul_im, I_im, I_re, mul_one, mul_zero, add_zero, zero_sub]
    rw [show ((π : ℂ) / 2).re = π / 2 by simp, abs_neg, abs_of_pos (by positivity)]; linarith
  have hsl (x : ℝ) := besselKN_mem_slitPlane h0 h1 hint hhalf (hstrip x)
  have hφ : ∀ x : ℝ, 0 < x → bnPhi ν x = (A x : ℂ) := fun x hx => by
    rw [bnPhi_of_ne ν (ofReal_ne_zero.2 hx.ne'), ← ofReal_log hx.le,
      show ((Real.log x : ℝ) : ℂ) + π / 2 * I = conj (((Real.log x : ℝ) : ℂ) - π / 2 * I) by
        simp only [map_sub, map_mul, conj_I, map_div₀, conj_ofReal, map_ofNat]; ring,
      besselKN_conj, log_conj _ (slitPlane_arg_ne_pi (hsl x)), sub_conj, log_im]
    rw [div_eq_iff two_I_ne_zero]; push_cast; ring
  -- `F(−ix) = |F|e^{i(θ − ω)}`
  have hpol : ∀ x : ℝ, 0 < x → besselKN ν (Real.log x - π / 2 * I) =
      ((√(π / 2) * √x * besselM ν x : ℝ) : ℂ) * cexp (((besselTheta ν x - x + (ν / 2 + 1 / 4) * π : ℝ) : ℂ) * I) := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have e1 : cexp ((Real.log x : ℝ) : ℂ) = x := by rw [← ofReal_exp, Real.exp_log hx]
    have e2 : cexp (((Real.log x : ℝ) : ℂ) / 2) = ((√x : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp]; congr 1; push_cast; ring
    have hH : hankelH1 ν x = ((besselM ν x : ℝ) : ℂ) * cexp ((besselTheta ν x : ℝ) * I) := by
      obtain ⟨j, y⟩ := dlmf_10_18_4 h0.le hx
      rw [hankelH1, j, y, exp_mul_I]; push_cast; ring
    rw [besselKN, sub_add_cancel, hankNorm1L, e1, e2, ofReal_log hx.le, hankelH1L_log _ hx0, hH, hankelOmega]
    rw [show (((besselTheta ν x - x + (ν / 2 + 1 / 4) * π : ℝ) : ℂ) * I) = -(I * (x - ν * π / 2 - π / 4)) + (besselTheta ν x : ℝ) * I by
      push_cast; ring, Complex.exp_add]
    push_cast; ring
  -- the difference is a multiple of `2π`, continuous, with limit `0`
  set f : ℂ → ℂ := fun z => ((A z.re - (besselTheta ν z.re - z.re + (ν / 2 + 1 / 4) * π) : ℝ) : ℂ) * I with hf
  set S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Ioi 0
  have hS : IsPreconnected S := isPreconnected_Ioi.image _ continuous_ofReal.continuousOn
  have hAc : ContinuousOn A (Ioi 0) := fun t ht => by
    refine ((continuousAt_arg (hsl t)).comp (f := fun t : ℝ => besselKN ν (Real.log t - π / 2 * I)) ?_).continuousWithinAt
    exact (continuous_besselKN ν).continuousAt.comp ((continuous_ofReal.continuousAt.comp (Real.continuousAt_log (ne_of_gt ht))).sub continuousAt_const)
  have hreS : MapsTo re S (Ioi 0) := by rintro _ ⟨t, ht, rfl⟩; exact ht
  have hfc : ContinuousOn f S := by
    refine (continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
    exact (hAc.comp continuous_re.continuousOn hreS).sub ((((continuousOn_besselTheta ν h0.le).comp continuous_re.continuousOn hreS).sub
      continuous_re.continuousOn).add continuousOn_const)
  have hfe : ∀ z ∈ S, cexp (f z) = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (0 : ℝ) < t := ht
    have hp := hpol t ht'
    have hM := besselM_pos ν ht'
    have hr : 0 < √(π / 2) * √t * besselM ν t := by positivity
    have hn : ‖besselKN ν (Real.log t - π / 2 * I)‖ = √(π / 2) * √t * besselM ν t := by
      rw [hp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
    have hq := norm_mul_exp_arg_mul_I (besselKN ν (Real.log t - π / 2 * I))
    rw [hn] at hq
    rw [hp] at hq
    have hq' := mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') hq
    simp only [hf, ofReal_re]
    rw [ofReal_sub, sub_mul, Complex.exp_sub, ← hp] at *
    rw [show cexp ((A t : ℂ) * I) = _ from hq', div_self (Complex.exp_ne_zero _)]
  have hconst : ∀ t : ℝ, 0 < t → f t = f x := fun t ht => eq_of_exp_eq_one hS hfc hfe ⟨t, ht, rfl⟩ ⟨x, hx, rfl⟩
  have hlimA : Tendsto A atTop (𝓝 0) := by
    obtain ⟨C, R, hR, hC, h⟩ := exists_log_besselKN_bound ν
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (tendsto_const_nhds.div_atTop tendsto_id (a := C))
    filter_upwards [eventually_ge_atTop R] with t ht
    have ht0 : 0 < t := by linarith
    have e : Real.exp (((Real.log t : ℝ) : ℂ) - π / 2 * I).re = t := by simp [Real.exp_log ht0]
    have := h _ (by rw [e]; exact ht) (hstrip t)
    rw [e] at this
    refine le_trans ?_ this
    simp only [Function.comp_apply, hA]; rw [← log_im]; exact abs_im_le_norm _
  have hlim : Tendsto (fun t : ℝ => f t) atTop (𝓝 0) := by
    have h2 := tendsto_besselTheta_sub h0.le
    rw [besselThetaC_eq h0.le] at h2
    have h3 := (continuous_ofReal.tendsto _).comp (hlimA.sub (h2.add_const ((ν / 2 + 1 / 4) * π)))
    have h4 := h3.mul_const I
    simp only [neg_add_cancel, sub_zero, ofReal_zero, zero_mul] at h4
    exact h4
  have h5 : f x = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with t ht using (hconst t ht).symm
  simp only [hf, ofReal_re, mul_eq_zero, I_ne_zero, or_false, ofReal_eq_zero] at h5
  rw [hφ x hx, sub_eq_zero.1 h5]

end

/-! ### The imaginary axis -/

/-- `α(s) = ph(πI_ν(s) + sin(νπ)K_ν(s) + i cos(νπ)K_ν(s))`. -/
noncomputable def bnAlpha (ν s : ℝ) : ℝ :=
  arg (((π * besselIr ν s + Real.sin (ν * π) * besselKr ν s : ℝ) : ℂ) + ((Real.cos (ν * π) * besselKr ν s : ℝ) : ℂ) * I)

section

variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 3 / 2) (hint : ν ≠ 1) (hhalf : ν ≠ 1 / 2)
include h0 h1 hint

theorem bnAlpha_eq {s : ℝ} (hs : 0 < s) : bnAlpha ν s = arg (besselKN ν (Real.log s + π * I)) := by
  have := Real.pi_pos
  rw [besselKN_log_add_pi (bn_not_int h0 h1 hint) hs, arg_ofReal_mul (by positivity)]; rfl

/-- `ℜφ(is) = −½α(s)`. -/
theorem re_bnPhi_mul_I {s : ℝ} (hs : 0 < s) : (bnPhi ν ((s : ℂ) * I)).re = -(bnAlpha ν s / 2) := by
  have hl : log ((s : ℂ) * I) = Real.log s + π / 2 * I := by
    rw [log_ofReal_mul hs I_ne_zero, log_I]
  rw [bnPhi_of_ne ν (mul_ne_zero (ofReal_ne_zero.2 hs.ne') I_ne_zero), hl, add_sub_cancel_right,
    show ((Real.log s : ℝ) : ℂ) + π / 2 * I + π / 2 * I = Real.log s + π * I by ring, besselKN_log ν hs,
    ← ofReal_log (besselKN_log_pos ν hs).le, bnAlpha_eq h0 h1 hint hs]
  generalize besselKN ν (Real.log s + π * I) = w
  rw [show ∀ a : ℂ, a / (2 * I) = ((-(1 / 2) : ℝ) : ℂ) * (a * I) from fun a => by
    rw [div_eq_iff two_I_ne_zero]; push_cast; linear_combination a * I_sq, re_ofReal_mul, mul_I_re, sub_im, ofReal_im, log_im]
  ring

include hhalf

/-- `θ_ν(x) = x − (½ν + ¼)π − (x/π)∫₀^∞α(s)/(x² + s²)ds`. -/
theorem bnTheta_repr {x : ℝ} (hx : 0 < x) :
    besselTheta ν x - x + (ν / 2 + 1 / 4) * π = -(x / π) * ∫ s in Ioi (0 : ℝ), bnAlpha ν s / (x ^ 2 + s ^ 2) := by
  obtain ⟨C, hC⟩ := bnPhi_bound h0 h1 hint hhalf
  have h := halfPlane_repr_re (continuousOn_bnPhi h0 h1 hint hhalf) (differentiableOn_bnPhi h0 h1 hint hhalf) hC
    (fun z hz => bnPhi_conj h0 h1 hint hhalf hz) (u := (x : ℂ)) (by simpa using hx)
  have hi : ∫ y in Ioi (0 : ℝ), ((bnPhi ν (y * I)).re : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) =
      ((-(1 / 2) * ∫ y in Ioi (0 : ℝ), bnAlpha ν y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [re_bnPhi_mul_I h0 h1 hint hy]; push_cast; ring
  rw [bnPhi_ofReal h0 h1 hint hhalf hx, hi] at h
  have h' : besselTheta ν x - x + (ν / 2 + 1 / 4) * π =
      2 * x / π * (-(1 / 2) * ∫ y in Ioi (0 : ℝ), bnAlpha ν y / (x ^ 2 + y ^ 2)) := by exact_mod_cast h
  rw [h']; ring

end

end Azurite.DLMF
