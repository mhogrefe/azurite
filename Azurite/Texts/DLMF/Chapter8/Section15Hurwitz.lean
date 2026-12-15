/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section15
public import Azurite.Texts.DLMF.Chapter8.Section14
public import Azurite.Texts.DLMF.Chapter8.Section6Ray
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

/-!
# DLMF §8.15: 8.15.2

`a ∑_{k≥1} (e^{2πik(z+h)} Γ(a, 2πikz)/(2πik)^{a+1} + e^{−2πik(z+h)} Γ(a, −2πikz)/(−2πik)^{a+1})
= ζ(−a, z + h) + z^{a+1}/(a + 1) + (h − 1/2) z^a`, `h ∈ [0, 1]`.

Proved for `ℜa < −1` (where `ζ(−a, w)` is the series 25.11.1, `hurwitzZetaSeries`) and `ℜz > 0`;
DLMF obtains the remaining `a`, `z` by analytic continuation, which needs the continuation of `ζ`
(Chapter 25).  The proof (not DLMF's residue sketch):

* `hurJ_eq`: `∫₀^∞ (z + t)^{a−1} e^{−ct} dt = e^{cz} c^{−a} Γ(a, cz)` for `ℜc = 0`, `ℑc ≠ 0`
  (8.6.5 for `ℜc > 0` and real `z`, the limit `ℜc ↓ 0`, then the identity theorem in `z`);
* `hurJ_by_parts`: one integration by parts, so each term is `O(k⁻²)` (`term_8_15_2`);
* `hasSum_exp_add_exp_div_sq`: the Fourier series of `B₂` (Mathlib), summed under the integral;
* `em_hasSum`: Euler–Maclaurin to second order for `∑ (z + h + n)^a` with the periodic `B₂`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Tools -/

theorem norm_add_ofReal_cpow_le {z p : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) (hp : p.re ≤ 0) :
    ‖(z + t) ^ p‖ ≤ Real.exp (π * |p.im|) * (z.re + t) ^ p.re := by
  have hre : (z + t).re = z.re + t := by simp
  have hpos : 0 < z.re + t := by linarith
  have hw0 : z + (t : ℂ) ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
  rw [norm_cpow_of_ne_zero hw0, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hpos (hre ▸ re_le_norm _) hp)
    (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  refine Real.exp_le_exp.2 ?_
  calc -((z + t).arg * p.im) ≤ |(z + t).arg * p.im| := neg_le_abs _
    _ = |(z + t).arg| * |p.im| := abs_mul _ _
    _ ≤ π * |p.im| := by gcongr; exact abs_arg_le_pi _

/-- `(r + t)^q` is integrable on `(0, ∞)` for `r > 0`, `q < −1`. -/
theorem integrableOn_add_rpow {r q : ℝ} (hr : 0 < r) (hq : q < -1) :
    IntegrableOn (fun t : ℝ => (r + t) ^ q) (Ioi 0) := by
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hc : ContinuousOn (fun t : ℝ => (r + t) ^ q) (Ici 0) := fun t ht =>
    ((continuous_const.add continuous_id).continuousAt.rpow_const
      (Or.inl (by have : (0 : ℝ) ≤ t := ht; exact ne_of_gt (by show (0:ℝ) < r + t; linarith))))
      |>.continuousWithinAt
  rw [hu]
  refine IntegrableOn.union ?_ ?_
  · exact ((hc.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine (integrableOn_Ioi_rpow_of_lt hq one_pos).mono'
      ((hc.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht' : (1 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem measurable_add_cpow_mul_cexp (z p c : ℂ) :
    Measurable fun t : ℝ => (z + t) ^ p * cexp (-(c * t)) :=
  ((measurable_const.add measurable_ofReal).pow_const p).mul
    ((measurable_const.mul measurable_ofReal).neg.cexp)

theorem norm_add_cpow_mul_cexp_le {z p c : ℂ} (hz : 0 < z.re) (hp : p.re ≤ 0) (hc : 0 ≤ c.re)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(z + t) ^ p * cexp (-(c * t))‖ ≤ Real.exp (π * |p.im|) * (z.re + t) ^ p.re := by
  rw [norm_mul, Complex.norm_exp]
  have : (-(c * (t : ℂ))).re = -(c.re * t) := by simp
  rw [this]
  calc ‖(z + t) ^ p‖ * Real.exp (-(c.re * t)) ≤ ‖(z + t) ^ p‖ * 1 := by
        gcongr; rw [Real.exp_le_one_iff]; nlinarith
    _ ≤ _ := by rw [mul_one]; exact norm_add_ofReal_cpow_le hz ht hp

theorem integrableOn_add_cpow_mul_cexp {z p c : ℂ} (hz : 0 < z.re) (hp : p.re < -1)
    (hc : 0 ≤ c.re) :
    IntegrableOn (fun t : ℝ => (z + t) ^ p * cexp (-(c * t))) (Ioi 0) :=
  ((integrableOn_add_rpow hz hp).const_mul (Real.exp (π * |p.im|))).mono'
    (measurable_add_cpow_mul_cexp z p c).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      norm_add_cpow_mul_cexp_le hz (by linarith) hc (le_of_lt ht))

/-! ### The integrals `∫₀^∞ (z + t)^p e^{−ct} dt` -/

/-- `J_p(c, z) = ∫₀^∞ (z + t)^p e^{−ct} dt`. -/
noncomputable def hurJ (p c z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (z + t) ^ p * cexp (-(c * t))

/-- For `x > 0`, `ℜc > 0`: `∫₀^∞ (x + t)^{a−1} e^{−ct} dt = e^{cx} c^{−a} Γ(a, cx)` (8.6.5). -/
theorem hurJ_ofReal_eq_of_re_pos (a : ℂ) {c : ℂ} (hc : 0 < c.re) {x : ℝ} (hx : 0 < x) :
    hurJ (a - 1) c x = cexp (c * x) * c ^ (-a) * incGammaUpper a (c * x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hcx : 0 < (c * x).re := by simp; positivity
  rw [incGammaUpper_eq_ray a hcx, mul_ofReal_cpow _ _ hx.le, hurJ]
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ => ((x : ℂ) + t) ^ (a - 1) * cexp (-(c * t))) 0 hx
  rw [mul_zero] at hsub
  rw [show (∫ t in Ioi (0 : ℝ), ((x : ℂ) + t) ^ (a - 1) * cexp (-(c * t))) =
    x • ∫ s in Ioi (0 : ℝ), ((x : ℂ) + ((x * s : ℝ) : ℂ)) ^ (a - 1) * cexp (-(c * ((x * s : ℝ) : ℂ)))
    by rw [hsub, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]]
  rw [incGammaRayIntegral, Complex.real_smul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  have hxa : cexp (c * x) * (c ^ (-a) * (c ^ a * (x : ℂ) ^ a) * cexp (-(c * x))) =
      (x : ℂ) * (x : ℂ) ^ (a - 1) := by
    rw [show (x : ℂ) * (x : ℂ) ^ (a - 1) = (x : ℂ) ^ a by
      conv_rhs => rw [show a = 1 + (a - 1) by ring, cpow_add _ _ hx0, cpow_one], ← mul_assoc (c ^ (-a)), ← cpow_add _ _ hc0,
      neg_add_cancel, cpow_zero, one_mul, mul_comm, mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, mul_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  rw [show (x : ℂ) + ((x * s : ℝ) : ℂ) = ((x : ℝ) : ℂ) * ((1 + s : ℝ) : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg hx.le (by linarith), show c * ((x * s : ℝ) : ℂ) = c * x * s by
      push_cast; ring]
  linear_combination (-(((1 + s : ℝ) : ℂ) ^ (a - 1) * cexp (-(c * x * s)))) * hxa

/-- The limit `ℜc ↓ 0`: for `x > 0`, `ℜc = 0`, `ℑc ≠ 0`, `ℜa < 0`,
`∫₀^∞ (x + t)^{a−1} e^{−ct} dt = e^{cx} c^{−a} Γ(a, cx)`. -/
theorem hurJ_ofReal_eq (a : ℂ) (ha : a.re < 0) {c : ℂ} (hc : c.re = 0) (hc0 : c.im ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    hurJ (a - 1) c x = cexp (c * x) * c ^ (-a) * incGammaUpper a (c * x) := by
  set cn : ℕ → ℂ := fun n => c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hcn
  have hcn_re : ∀ n, 0 < (cn n).re := fun n => by
    simp only [cn, add_re, ofReal_re, hc, zero_add]; positivity
  have hlim : Tendsto cn atTop (𝓝 c) := by
    have h0 := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ofReal_zero] at h0
    have := h0.const_add c
    rw [add_zero] at this
    exact this
  have hxz : 0 < ((x : ℂ)).re := by simpa using hx
  have hp : (a - 1).re < -1 := by simp; linarith
  have hbound : IntegrableOn (fun t : ℝ => ‖((x : ℂ) + t) ^ (a - 1)‖) (Ioi 0) := by
    have h0 := integrableOn_add_cpow_mul_cexp hxz hp (c := 0) le_rfl
    have h1 : IntegrableOn (fun t : ℝ => ((x : ℂ) + t) ^ (a - 1)) (Ioi 0) :=
      h0.congr_fun (fun t _ => by simp) measurableSet_Ioi
    exact h1.norm
  have hL : Tendsto (fun n => hurJ (a - 1) (cn n) x) atTop (𝓝 (hurJ (a - 1) c x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (measurable_add_cpow_mul_cexp _ _ _).aestronglyMeasurable) hbound
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      (ae_of_all _ fun t => ?_)
    · rw [norm_mul, Complex.norm_exp]
      have ht' : (0 : ℝ) < t := ht
      have : (-(cn n * (t : ℂ))).re ≤ 0 := by
        simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        nlinarith [hcn_re n]
      calc ‖((x : ℂ) + t) ^ (a - 1)‖ * Real.exp (-(cn n * (t : ℂ))).re
          ≤ ‖((x : ℂ) + t) ^ (a - 1)‖ * 1 := by gcongr; exact Real.exp_le_one_iff.2 this
        _ = _ := mul_one _
    · exact ((hlim.mul_const (t : ℂ)).neg.cexp).const_mul _
  have hcs : c ∈ slitPlane := mem_slitPlane_of_im_ne hc0
  have hcxs : c * x ∈ slitPlane := mem_slitPlane_of_im_ne (by simp; exact ⟨hc0, hx.ne'⟩)
  have hR : Tendsto (fun n => cexp (cn n * x) * cn n ^ (-a) * incGammaUpper a (cn n * x)) atTop
      (𝓝 (cexp (c * x) * c ^ (-a) * incGammaUpper a (c * x))) := by
    have hcont : ContinuousAt (fun w : ℂ => cexp (w * x) * w ^ (-a) * incGammaUpper a (w * x))
        c :=
      ((continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt.mul
        (continuousAt_cpow_const hcs)).mul
        (ContinuousAt.comp (g := incGammaUpper a) (f := fun w : ℂ => w * (x : ℂ))
          (hasDerivAt_incGammaUpper a hcxs).continuousAt
          (continuousAt_id.mul continuousAt_const))
    exact hcont.tendsto.comp hlim
  refine tendsto_nhds_unique hL ?_
  refine hR.congr fun n => ?_
  exact (hurJ_ofReal_eq_of_re_pos a (hcn_re n) hx).symm

/-- Differentiation in `z`: `∂_z J_p(c, z) = p J_{p−1}(c, z)` (`ℜp < −1`, `ℜc ≥ 0`, `ℜz > 0`). -/
theorem hasDerivAt_hurJ {p c : ℂ} (hp : p.re < -1) (hc : 0 ≤ c.re) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (hurJ p c) (p * hurJ (p - 1) c z₀) z₀ := by
  set r := z₀.re / 2 with hr
  have hr0 : 0 < r := by positivity
  have hball : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have := (abs_le.1 (abs_re_le_norm (z - z₀))).1
    simp only [sub_re] at this
    linarith
  set F : ℂ → ℝ → ℂ := fun z t => (z + t) ^ p * cexp (-(c * t)) with hF
  set F' : ℂ → ℝ → ℂ := fun z t => p * ((z + t) ^ (p - 1) * cexp (-(c * t))) with hF'
  have hp1 : (p - 1).re < -1 := by simp; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := F) (F' := F') (x₀ := z₀)
    (bound := fun t => ‖p‖ * (Real.exp (π * |(p - 1).im|) * (r + t) ^ (p - 1).re))
    (Metric.ball_mem_nhds z₀ hr0)
    (Filter.Eventually.of_forall fun z => (measurable_add_cpow_mul_cexp _ _ _).aestronglyMeasurable)
    (integrableOn_add_cpow_mul_cexp hz₀ hp hc)
    ((measurable_const.mul (measurable_add_cpow_mul_cexp _ _ _)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => by
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      have hzr := hball z hz
      simp only [F']
      rw [norm_mul]
      gcongr
      refine (norm_add_cpow_mul_cexp_le (z := z) (p := p - 1) (c := c) (by linarith)
        (by linarith) hc ht').trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (x := r + t) (y := z.re + t)
        (by linarith) (by linarith) (by linarith)) (Real.exp_pos _).le)
    (((integrableOn_add_rpow hr0 (by simpa using hp1)).const_mul _).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => by
      have hzr := hball z hz
      have hmem : z + (t : ℂ) ∈ slitPlane :=
        mem_slitPlane_of_re_pos (by simp; linarith [le_of_lt (show (0:ℝ) < t from ht)])
      have := (((hasDerivAt_id z).add_const (t : ℂ)).cpow_const (c := p) hmem).mul_const
        (cexp (-(c * t)))
      refine this.congr_deriv ?_
      simp only [id, mul_one, F']
      ring)
  have h2 := h.2
  simp only [F', integral_const_mul] at h2
  exact h2

/-- **The rotation**: `∫₀^∞ (z + t)^{a−1} e^{−ct} dt = e^{cz} c^{−a} Γ(a, cz)` for `ℜz > 0`,
`ℜc = 0`, `ℑc ≠ 0`, `ℜa < 0`. -/
theorem hurJ_eq (a : ℂ) (ha : a.re < 0) {c : ℂ} (hc : c.re = 0) (hc0 : c.im ≠ 0) {z : ℂ}
    (hz : 0 < z.re) :
    hurJ (a - 1) c z = cexp (c * z) * c ^ (-a) * incGammaUpper a (c * z) := by
  have hp : (a - 1).re < -1 := by simp; linarith
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hf : DifferentiableOn ℂ (hurJ (a - 1) c) {w : ℂ | 0 < w.re} := fun w hw =>
    (hasDerivAt_hurJ hp hc.ge hw).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w => cexp (c * w) * c ^ (-a) * incGammaUpper a (c * w))
      {w : ℂ | 0 < w.re} := fun w hw => by
    have hw' : 0 < w.re := hw
    have hmem : c * w ∈ slitPlane := mem_slitPlane_of_im_ne (by
      simp [mul_im, hc]; exact ⟨hc0, hw'.ne'⟩)
    exact (((differentiableAt_id.const_mul c).cexp.mul_const _).mul
      ((hasDerivAt_incGammaUpper a hmem).differentiableAt.comp w
        (differentiableAt_id.const_mul c))).differentiableWithinAt
  exact eqOn_of_eq_on_pos_reals (hf.analyticOnNhd hU) (hg.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected hU (by simp)
    (fun x hx _ => hurJ_ofReal_eq a ha hc hc0 hx) hz

/-- Integration by parts: `J_{a−1}(c, z) = z^{a−1}/c + ((a − 1)/c) J_{a−2}(c, z)`
(`ℜa < 0`, `ℜc ≥ 0`, `c ≠ 0`, `ℜz > 0`). -/
theorem hurJ_by_parts {a : ℂ} (ha : a.re < 0) {c : ℂ} (hc : 0 ≤ c.re) (hc0 : c ≠ 0) {z : ℂ}
    (hz : 0 < z.re) :
    hurJ (a - 1) c z = z ^ (a - 1) / c + (a - 1) / c * hurJ (a - 2) c z := by
  have hp1 : (a - 1).re < -1 := by simp; linarith
  have hp2 : (a - 2).re < -1 := by simp; linarith
  set Φ : ℝ → ℂ := fun t => -((z + t) ^ (a - 1) * cexp (-(c * t))) / c with hΦ
  set Φ' : ℝ → ℂ := fun t => (z + t) ^ (a - 1) * cexp (-(c * t)) -
    (a - 1) / c * ((z + t) ^ (a - 2) * cexp (-(c * t))) with hΦ'
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hmem : z + (t : ℂ) ∈ slitPlane := mem_slitPlane_of_re_pos (by simp; linarith)
    have h1 := ((hasDerivAt_id (t : ℂ)).const_add z).cpow_const (c := a - 1) hmem
    have h2 := ((hasDerivAt_id (t : ℂ)).const_mul c).neg.cexp
    have h := ((h1.mul h2).neg.div_const c).comp_ofReal
    refine h.congr_deriv ?_
    simp only [id, mul_one, Φ', Pi.neg_apply]
    rw [show a - 1 - 1 = a - 2 by ring]
    field_simp
    ring
  have hint : IntegrableOn Φ' (Ioi 0) :=
    (integrableOn_add_cpow_mul_cexp hz hp1 hc).sub
      ((integrableOn_add_cpow_mul_cexp hz hp2 hc).const_mul _)
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => Real.exp (π * |(a - 1).im|) * (z.re + t) ^ (a - 1).re / ‖c‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (z.re + t) ^ (a - 1).re) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := -(a - 1).re) (by simp; linarith)).comp
          (tendsto_atTop_add_const_left _ z.re tendsto_id)
        simpa [Function.comp_def] using this
      simpa using (h1.const_mul (Real.exp (π * |(a - 1).im|))).div_const ‖c‖
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop 0] with t ht0
    simp only [Φ]
    rw [norm_div, norm_neg]
    gcongr
    exact norm_add_cpow_mul_cexp_le hz (by linarith) hc ht0
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0 le_rfl).continuousAt.continuousWithinAt
    (fun t ht => hd t (le_of_lt ht)) hint hlim
  simp only [Φ', Φ] at hmain
  rw [integral_sub (integrableOn_add_cpow_mul_cexp hz hp1 hc)
    ((integrableOn_add_cpow_mul_cexp hz hp2 hc).const_mul _), integral_const_mul] at hmain
  simp only [ofReal_zero, add_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hmain
  rw [hurJ, hurJ]
  linear_combination hmain

/-! ### The Fourier series of `B₂` -/

theorem bernoulliFun_two (x : ℝ) : bernoulliFun 2 x = x ^ 2 - x + 1 / 6 := by
  simp [bernoulliFun, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli]
  ring

theorem bernoulliFun_two_fract_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    bernoulliFun 2 (Int.fract y) = bernoulliFun 2 y := by
  rcases eq_or_lt_of_le hy.2 with h | h
  · rw [h, Int.fract_one, bernoulliFun_two, bernoulliFun_two]; norm_num
  · rw [Int.fract_eq_self.2 ⟨hy.1, h⟩]

/-- `∑_{k≥1} (e^{2πiku} + e^{−2πiku})/k² = 2π² B₂(frac u)`. -/
theorem hasSum_exp_add_exp_div_sq (u : ℝ) :
    HasSum (fun n : ℕ => (cexp (2 * π * I * ((n : ℂ) + 1) * u) +
      cexp (-(2 * π * I * ((n : ℂ) + 1) * u))) / ((n : ℂ) + 1) ^ 2)
      (2 * π ^ 2 * (bernoulliFun 2 (Int.fract u) : ℂ)) := by
  have h := hasSum_one_div_nat_pow_mul_fourier (k := 2) le_rfl
    (x := Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hf : ∀ m : ℤ, fourier m ((Int.fract u : ℝ) : UnitAddCircle) = cexp (2 * π * I * m * u) := by
    intro m
    rw [fourier_coe_apply]
    simp only [ofReal_one, div_one]
    rw [show ((Int.fract u : ℝ) : ℂ) = (u : ℂ) - ((⌊u⌋ : ℤ) : ℂ) by
        rw [← Int.self_sub_floor]; push_cast; ring,
      show 2 * π * I * m * (u - ((⌊u⌋ : ℤ) : ℂ)) = 2 * π * I * m * u -
        ((m * ⌊u⌋ : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_sub,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_mul, sub_zero] at h1
  convert h1 using 1
  · funext n
    rw [hf, hf]
    push_cast
    ring_nf
  · rw [Nat.factorial_two]
    push_cast
    ring_nf
    rw [I_sq]
    ring

/-! ### Euler–Maclaurin to second order -/

/-- The antiderivative `Ψ_c(w) = a(z + w)^{a−1} B₂(c − w)/2 − (z + w)^a (w − c + 1/2) +
(z + w)^{a+1}/(a + 1)` of `a(a − 1)(z + w)^{a−2} B₂(c − w)/2`. -/
noncomputable def emPsi (a z : ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  a * (z + w) ^ (a - 1) * ((((c : ℂ) - w) ^ 2 - ((c : ℂ) - w) + 1 / 6) / 2) -
    (z + w) ^ a * (w - c + 1 / 2) + (z + w) ^ (a + 1) / (a + 1)

theorem hasDerivAt_emPsi {a z : ℂ} (ha1 : a + 1 ≠ 0) (c : ℝ) {w : ℂ} (hw : z + w ∈ slitPlane) :
    HasDerivAt (emPsi a z c)
      (a * (a - 1) / 2 * ((z + w) ^ (a - 2) * (((c : ℂ) - w) ^ 2 - ((c : ℂ) - w) + 1 / 6))) w := by
  have hs := (hasDerivAt_id w).const_add z
  have h1 := hs.cpow_const (c := a - 1) hw
  have h2 := hs.cpow_const (c := a) hw
  have h3 := hs.cpow_const (c := a + 1) hw
  have hu := (hasDerivAt_id w).const_sub (c : ℂ)
  have hq := (((hu.pow 2).sub hu).add_const (1 / 6 : ℂ)).div_const 2
  have hl := ((hasDerivAt_id w).sub_const (c : ℂ)).add_const (1 / 2 : ℂ)
  have h := (((h1.const_mul a).mul hq).sub (h2.mul hl)).add (h3.div_const (a + 1))
  refine h.congr_deriv ?_
  simp only [id, mul_one, Pi.pow_apply, Pi.sub_apply]
  rw [show a - 1 - 1 = a - 2 by ring, show a + 1 - 1 = a by ring]
  field_simp
  ring

theorem continuousOn_em_integrand {a z : ℂ} (hz : 0 < z.re) (g : ℝ → ℂ) (hg : Continuous g) :
    ContinuousOn (fun t : ℝ => (z + t) ^ (a - 2) * g t) (Ici 0) := fun t ht =>
  (((continuousAt_const.add continuous_ofReal.continuousAt).cpow continuousAt_const
    (mem_slitPlane_of_re_pos (by simp; linarith [show (0 : ℝ) ≤ t from ht]))).mul
    hg.continuousAt).continuousWithinAt

theorem em_piece {a z : ℂ} (ha1 : a + 1 ≠ 0) (hz : 0 < z.re) (c : ℝ) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) :
    a * (a - 1) / 2 * ∫ t in α..β, (z + t) ^ (a - 2) * (bernoulliFun 2 (c - t) : ℂ) =
      emPsi a z c β - emPsi a z c α := by
  rw [← intervalIntegral.integral_const_mul (a * (a - 1) / 2)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => emPsi a z c t)
    (fun t ht => ?_) ?_
  · rw [uIcc_of_le hαβ] at ht
    have hw : z + (t : ℂ) ∈ slitPlane := mem_slitPlane_of_re_pos (by simp; linarith [ht.1])
    refine ((hasDerivAt_emPsi ha1 c hw).comp_ofReal).congr_deriv ?_
    rw [bernoulliFun_two]; push_cast; ring
  · have := continuousOn_em_integrand (a := a) hz (fun t => (bernoulliFun 2 (c - t) : ℂ))
      (continuous_ofReal.comp ((Polynomial.continuous _).comp (continuous_const.sub continuous_id)))
    have hc : ContinuousOn (fun x : ℝ => a * (a - 1) / 2 * ((z + x) ^ (a - 2) *
        (bernoulliFun 2 (c - x) : ℂ))) (Ici 0) := continuousOn_const.mul this
    exact (hc.mono (by rw [uIcc_of_le hαβ]; exact fun t ht => le_trans hα ht.1)).intervalIntegrable

theorem emPsi_of_sub_eq_zero (a z : ℂ) (c : ℝ) {w : ℂ} (hw : (c : ℂ) - w = 0) :
    emPsi a z c w = a * (z + w) ^ (a - 1) / 12 + (z + w) ^ (a + 1) / (a + 1) - (z + w) ^ a / 2 := by
  rw [emPsi, hw, show w - c + 1 / 2 = -((c : ℂ) - w) + 1 / 2 by ring, hw]; ring

theorem emPsi_of_sub_eq_one (a z : ℂ) (c : ℝ) {w : ℂ} (hw : (c : ℂ) - w = 1) :
    emPsi a z c w = a * (z + w) ^ (a - 1) / 12 + (z + w) ^ (a + 1) / (a + 1) + (z + w) ^ a / 2 := by
  rw [emPsi, hw, show w - c + 1 / 2 = -((c : ℂ) - w) + 1 / 2 by ring, hw]; ring

theorem abs_bernoulliFun_two_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : |bernoulliFun 2 y| ≤ 1 := by
  rw [bernoulliFun_two, abs_le]; constructor <;> nlinarith [hy.1, hy.2]

theorem measurable_em_integrand (a z : ℂ) (h : ℝ) :
    Measurable fun t : ℝ => (z + t) ^ (a - 2) * (bernoulliFun 2 (Int.fract (h - t)) : ℂ) :=
  ((measurable_const.add measurable_ofReal).pow_const _).mul (measurable_ofReal.comp
    ((Polynomial.continuous _).measurable.comp (measurable_fract.comp
      (measurable_const.sub measurable_id))))

theorem integrableOn_em_integrand {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) (h : ℝ) :
    IntegrableOn (fun t : ℝ => (z + t) ^ (a - 2) * (bernoulliFun 2 (Int.fract (h - t)) : ℂ))
      (Ioi 0) := by
  have hp : (a - 2).re < -1 := by simp; linarith
  refine ((integrableOn_add_rpow hz hp).const_mul (Real.exp (π * |(a - 2).im|))).mono'
    (measurable_em_integrand a z h).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_bernoulliFun_two_le ⟨Int.fract_nonneg (h - t), (Int.fract_lt_one _).le⟩
  calc ‖(z + t) ^ (a - 2)‖ * |bernoulliFun 2 (Int.fract (h - t))| ≤ ‖(z + t) ^ (a - 2)‖ * 1 := by
        gcongr
    _ ≤ _ := by
        rw [mul_one]
        exact norm_add_ofReal_cpow_le hz (le_of_lt ht) (by linarith)

theorem em_fract_eq {h : ℝ} (n : ℕ) {t : ℝ} (ht : t ∈ Icc (h + n) (h + n + 1)) :
    bernoulliFun 2 (Int.fract (h - t)) = bernoulliFun 2 ((h + n + 1 : ℝ) - t) := by
  have : Int.fract (h - t) = Int.fract ((h + n + 1 : ℝ) - t) := by
    rw [show (h + n + 1 : ℝ) - t = (h - t) + ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.fract_add_intCast]
  rw [this]
  exact bernoulliFun_two_fract_of_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The partial Euler–Maclaurin identity on `[0, h + N]`. -/
theorem em_partial {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (N : ℕ) :
    a * (a - 1) / 2 * ∫ t in (0 : ℝ)..(h + N), (z + t) ^ (a - 2) *
        (bernoulliFun 2 (Int.fract (h - t)) : ℂ) =
      a * (z + ((h + N : ℝ) : ℂ)) ^ (a - 1) / 12 + (z + ((h + N : ℝ) : ℂ)) ^ (a + 1) / (a + 1) -
        (z + ((h + N : ℝ) : ℂ)) ^ a / 2 - ∑ n ∈ Finset.range N, (z + ((h + n : ℝ) : ℂ)) ^ a -
        emPsi a z h 0 := by
  have ha1 : a + 1 ≠ 0 := fun h1 => by have := congrArg re h1; simp at this; linarith
  have hI := integrableOn_em_integrand ha hz h
  have hII : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → IntervalIntegrable (fun t : ℝ => (z + t) ^ (a - 2) *
      (bernoulliFun 2 (Int.fract (h - t)) : ℂ)) volume α β := fun hα hαβ =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).2
      (hI.mono_set fun t ht => lt_of_le_of_lt hα ht.1)
  induction N with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => (z + t) ^ (a - 2) *
      (bernoulliFun 2 (h - t) : ℂ)) (fun t ht => by
        rw [uIcc_of_le hh.1] at ht
        simp only
        rw [bernoulliFun_two_fract_of_mem ⟨by linarith [ht.2], by linarith [ht.1, hh.2]⟩]),
      em_piece ha1 hz h le_rfl hh.1, emPsi_of_sub_eq_zero a z h (by ring), ofReal_zero]
  | succ N ih =>
    have h0 : (0 : ℝ) ≤ h + N := by linarith [hh.1, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [show h + ((N + 1 : ℕ) : ℝ) = (h + N) + 1 by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hII le_rfl h0) (hII h0 (by linarith)),
      mul_add, ih, intervalIntegral.integral_congr (g := fun t : ℝ => (z + t) ^ (a - 2) *
      (bernoulliFun 2 ((h + N + 1 : ℝ) - t) : ℂ)) (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simp only
        rw [em_fract_eq N ht]),
      em_piece ha1 hz (h + N + 1) h0 (by linarith),
      emPsi_of_sub_eq_zero a z (h + N + 1) (by push_cast; ring),
      emPsi_of_sub_eq_one a z (h + N + 1) (by push_cast; ring), Finset.sum_range_succ]
    push_cast
    ring

theorem tendsto_add_cpow_zero {z p : ℂ} (hz : 0 < z.re) (hp : p.re < 0) (h : ℝ) (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ => (z + ((h + N : ℝ) : ℂ)) ^ p) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => Real.exp (π * |p.im|) * (z.re + (h + N)) ^ p.re) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := -p.re) (by linarith)).comp
      (tendsto_atTop_add_const_left _ (z.re + h) tendsto_natCast_atTop_atTop)
    simp only [neg_neg] at h1
    have := h1.const_mul (Real.exp (π * |p.im|))
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    simp only [Function.comp_apply]; ring_nf
  refine squeeze_zero_norm (fun N => ?_) ht
  exact norm_add_ofReal_cpow_le hz (by positivity) hp.le

/-- **Euler–Maclaurin for the Hurwitz series**: for `ℜa < −1`, `ℜz > 0`, `h ∈ [0, 1]`,
`∑ₙ (z + h + n)^a = −Ψ_h(0) − (a(a − 1)/2) ∫₀^∞ (z + t)^{a−2} B₂(frac(h − t)) dt`, with
`Ψ_h(0) = a z^{a−1} B₂(h)/2 + (h − 1/2) z^a + z^{a+1}/(a + 1)` (`emPsi`). -/
theorem em_hasSum {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (z + ((h + n : ℝ) : ℂ)) ^ a)
      (-(a * (a - 1) / 2 * ∫ t in Ioi (0 : ℝ), (z + t) ^ (a - 2) *
        (bernoulliFun 2 (Int.fract (h - t)) : ℂ)) - emPsi a z h 0) := by
  have hS : Summable fun n : ℕ => (z + ((h + n : ℝ) : ℂ)) ^ a := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_nat_rpow.2 ha).mul_left (Real.exp (π * |a.im|))) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine (norm_add_ofReal_cpow_le hz (by linarith [hh.1]) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (x := (n : ℝ))
      (y := z.re + (h + n)) (by linarith) (by linarith [hh.1]) (by linarith)) (Real.exp_pos _).le
  have hlim1 := hS.hasSum.tendsto_sum_nat
  have hI := integrableOn_em_integrand ha hz h
  have hint : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(h + N), (z + t) ^ (a - 2) *
      (bernoulliFun 2 (Int.fract (h - t)) : ℂ)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (z + t) ^ (a - 2) * (bernoulliFun 2 (Int.fract (h - t)) : ℂ))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hI
      (tendsto_atTop_add_const_left _ h tendsto_natCast_atTop_atTop))
  have hp1 : (a - 1).re < 0 := by simp; linarith
  have hp2 : (a + 1).re < 0 := by simp; linarith
  have hp0 : a.re < 0 := by linarith
  have hG := (((tendsto_add_cpow_zero hz hp1 h hh.1).const_mul a).div_const 12).add
    ((tendsto_add_cpow_zero hz hp2 h hh.1).div_const (a + 1))
  have hf := (tendsto_add_cpow_zero hz hp0 h hh.1).div_const 2
  have hlim2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (z + ((h + n : ℝ) : ℂ)) ^ a) atTop
      (𝓝 (-(a * (a - 1) / 2 * ∫ t in Ioi (0 : ℝ), (z + t) ^ (a - 2) *
        (bernoulliFun 2 (Int.fract (h - t)) : ℂ)) - emPsi a z h 0)) := by
    have := ((hG.sub hf).sub (hint.const_mul (a * (a - 1) / 2))).sub
      (tendsto_const_nhds (x := emPsi a z h 0))
    simp only [mul_zero, zero_div, add_zero, sub_zero, zero_sub] at this
    refine this.congr fun N => ?_
    have := em_partial ha hz hh N
    linear_combination -this
  have hfin := hS.hasSum
  rwa [tendsto_nhds_unique hlim1 hlim2] at hfin

/-! ### 8.15.2 -/

/-- **DLMF 25.11.1**: the Hurwitz zeta function `ζ(s, w) = ∑ₙ 1/(n + w)^s` (`ℜs > 1`). -/
noncomputable def hurwitzZetaSeries (s w : ℂ) : ℂ := ∑' n : ℕ, 1 / ((n : ℂ) + w) ^ s

/-- One term of 8.15.2: `e^{c(z+h)} Γ(a, cz)/c^{a+1} = e^{ch} (z^{a−1} + (a − 1) J_{a−2}(c, z))/c²`
(`ℜc = 0`, `ℑc ≠ 0`, `ℜa < 0`, `ℜz > 0`). -/
theorem term_8_15_2 {a : ℂ} (ha : a.re < 0) {c : ℂ} (hc : c.re = 0) (hc0 : c.im ≠ 0) {z : ℂ}
    (hz : 0 < z.re) (h : ℂ) :
    cexp (c * (z + h)) / c ^ (a + 1) * incGammaUpper a (c * z) =
      cexp (c * h) * (z ^ (a - 1) + (a - 1) * hurJ (a - 2) c z) / c ^ 2 := by
  have hc0' : c ≠ 0 := fun h => by simp [h] at hc0
  have hJ := hurJ_eq a ha hc hc0 hz
  have hB := hurJ_by_parts ha hc.ge hc0' hz
  have hca : c ^ a ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hc0')
  rw [show cexp (c * h) * (z ^ (a - 1) + (a - 1) * hurJ (a - 2) c z) / c ^ 2 =
    cexp (c * h) * (hurJ (a - 1) c z / c) by rw [hB]; field_simp, hJ, cpow_add _ _ hc0', cpow_one, cpow_neg, mul_add, Complex.exp_add]
  field_simp

theorem norm_cexp_mul_ofReal_of_re_zero {c : ℂ} (hc : c.re = 0) (u : ℝ) : ‖cexp (c * u)‖ = 1 := by
  rw [Complex.norm_exp]; simp [hc]

/-- **DLMF 8.15.2**, as a `HasSum`: for `ℜa < −1`, `ℜz > 0`, `h ∈ [0, 1]`,
`a ∑_{k≥1} (e^{2πik(z+h)} Γ(a, 2πikz)/(2πik)^{a+1} + e^{−2πik(z+h)} Γ(a, −2πikz)/(−2πik)^{a+1})
= ζ(−a, z + h) + z^{a+1}/(a + 1) + (h − 1/2) z^a`. -/
theorem dlmf_8_15_2_hasSum {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => a * (cexp (2 * π * I * (k + 1) * (z + h)) /
        (2 * π * I * (k + 1)) ^ (a + 1) * incGammaUpper a (2 * π * I * (k + 1) * z) +
      cexp (-(2 * π * I * (k + 1)) * (z + h)) / (-(2 * π * I * (k + 1))) ^ (a + 1) *
        incGammaUpper a (-(2 * π * I * (k + 1)) * z)))
      (hurwitzZetaSeries (-a) (z + h) + z ^ (a + 1) / (a + 1) + (h - 1 / 2) * z ^ a) := by
  have ha0 : a.re < 0 := by linarith
  set c : ℕ → ℂ := fun k => 2 * π * I * ((k : ℂ) + 1) with hcdef
  have hcre : ∀ k, (c k).re = 0 := fun k => by simp [c]
  have hcim : ∀ k, (c k).im ≠ 0 := fun k => by
    simp only [c, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im, natCast_re,
      natCast_im, one_re, one_im]
    simp; positivity
  have hncre : ∀ k, (-c k).re = 0 := fun k => by simp [hcre k]
  have hncim : ∀ k, (-c k).im ≠ 0 := fun k => by simpa using hcim k
  have hsq : ∀ k, c k ^ 2 = -(4 * π ^ 2 * ((k : ℂ) + 1) ^ 2) := fun k => by
    simp only [c]; ring_nf; rw [I_sq]; ring
  have hsq' : ∀ k, (-c k) ^ 2 = -(4 * π ^ 2 * ((k : ℂ) + 1) ^ 2) := fun k => by
    rw [neg_sq]; exact hsq k
  -- the Hurwitz series via Euler–Maclaurin
  have hZ : hurwitzZetaSeries (-a) (z + h) =
      -(a * (a - 1) / 2 * ∫ t in Ioi (0 : ℝ), (z + t) ^ (a - 2) *
        (bernoulliFun 2 (Int.fract (h - t)) : ℂ)) - emPsi a z h 0 := by
    rw [hurwitzZetaSeries, ← (em_hasSum ha hz hh).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [one_div, ← cpow_neg, neg_neg]; push_cast; ring_nf
  -- the Fourier series at `h`
  have hF1 := hasSum_exp_add_exp_div_sq h
  rw [show Int.fract h = Int.fract h from rfl, bernoulliFun_two_fract_of_mem hh] at hF1
  -- the Fourier series under the integral
  set L : ℕ → ℂ := fun k => cexp (c k * h) * hurJ (a - 2) (c k) z +
    cexp (-c k * h) * hurJ (a - 2) (-c k) z with hL
  set Iint : ℂ := ∫ t in Ioi (0 : ℝ), (z + t) ^ (a - 2) * (bernoulliFun 2 (Int.fract (h - t)) : ℂ)
  have hp2 : (a - 2).re < -1 := by simp; linarith
  have hInt2 := integrableOn_add_cpow_mul_cexp hz hp2 (c := 0) le_rfl
  set M : ℝ := ∫ t in Ioi (0 : ℝ), ‖(z + t) ^ (a - 2) * cexp (-(0 * t))‖
  set F : ℕ → ℝ → ℂ := fun k t => (z + t) ^ (a - 2) *
    ((cexp (2 * π * I * ((k : ℂ) + 1) * ((h - t : ℝ) : ℂ)) +
      cexp (-(2 * π * I * ((k : ℂ) + 1) * ((h - t : ℝ) : ℂ)))) / ((k : ℂ) + 1) ^ 2) with hFdef
  have hnormF : ∀ k, ∀ t : ℝ, ‖F k t‖ ≤ ‖(z + t) ^ (a - 2) * cexp (-(0 * t))‖ *
      (2 / ((k : ℝ) + 1) ^ 2) := by
    intro k t
    have e1 := norm_cexp_mul_ofReal_of_re_zero (hcre k) (h - t)
    have e2 := norm_cexp_mul_ofReal_of_re_zero (hncre k) (h - t)
    have hk1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hs : ‖cexp (2 * π * I * ((k : ℂ) + 1) * ((h - t : ℝ) : ℂ)) +
        cexp (-(2 * π * I * ((k : ℂ) + 1) * ((h - t : ℝ) : ℂ)))‖ ≤ 2 := by
      calc _ ≤ ‖cexp (c k * ((h - t : ℝ) : ℂ))‖ + ‖cexp (-c k * ((h - t : ℝ) : ℂ))‖ := by
            simp only [c, neg_mul]; exact norm_add_le _ _
        _ = 2 := by rw [e1, e2]; norm_num
    have h0 : ‖(z + t) ^ (a - 2) * cexp (-(0 * t))‖ = ‖(z + t) ^ (a - 2)‖ := by simp
    simp only [F]
    rw [norm_mul, norm_div, norm_pow, hk1, h0]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity))
      (norm_nonneg _)
  have hFi : ∀ k, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k =>
    (hInt2.norm.mul_const (2 / ((k : ℝ) + 1) ^ 2)).mono'
      ((((measurable_const.add measurable_ofReal).pow_const _).mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun t => hnormF k t)
  have hsum2 : Summable fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (this.mul_left 2).congr fun k => ?_
    push_cast; ring
  have hFs : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (hsum2.mul_left M)
    rw [show M * (2 / ((k : ℝ) + 1) ^ 2) = ∫ t in Ioi (0 : ℝ),
      ‖(z + t) ^ (a - 2) * cexp (-(0 * t))‖ * (2 / ((k : ℝ) + 1) ^ 2) by
        rw [integral_mul_const]]
    exact setIntegral_mono_on (hFi k).norm (hInt2.norm.mul_const _) measurableSet_Ioi
      (fun t _ => hnormF k t)
  have hswap := integral_tsum_of_summable_integral_norm hFi hFs
  have hFval : ∀ k, ∫ t in Ioi (0 : ℝ), F k t = L k / ((k : ℂ) + 1) ^ 2 := by
    intro k
    have h1 := integrableOn_add_cpow_mul_cexp hz hp2 (hcre k).ge
    have h2 := integrableOn_add_cpow_mul_cexp hz hp2 (hncre k).ge
    simp only [F, L, hurJ]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _)
      (h2.const_mul _), ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [c]
    push_cast
    have e1 : cexp (2 * π * I * ((k : ℂ) + 1) * ((h : ℂ) - t)) =
        cexp (2 * π * I * ((k : ℂ) + 1) * h) * cexp (-(2 * π * I * ((k : ℂ) + 1) * t)) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : cexp (-(2 * π * I * ((k : ℂ) + 1) * ((h : ℂ) - t))) =
        cexp (-(2 * π * I * ((k : ℂ) + 1)) * h) *
          cexp (-(-(2 * π * I * ((k : ℂ) + 1)) * t)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e1, e2]
    ring
  have hFsum : ∀ t : ℝ, ∑' k, F k t = (z + t) ^ (a - 2) *
      (2 * π ^ 2 * (bernoulliFun 2 (Int.fract (h - t)) : ℂ)) := fun t => by
    simp only [F]
    rw [tsum_mul_left, (hasSum_exp_add_exp_div_sq (h - t)).tsum_eq]
  have hF2 : HasSum (fun k => L k / ((k : ℂ) + 1) ^ 2) (2 * π ^ 2 * Iint) := by
    have hsF : Summable fun k => ∫ t in Ioi (0 : ℝ), F k t :=
      Summable.of_norm_bounded hFs fun k => norm_integral_le_integral_norm _
    have := hsF.hasSum
    rw [hswap] at this
    simp_rw [hFsum, hFval] at this
    convert this using 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only; ring
  -- assemble
  have hterm : ∀ k : ℕ, a * (cexp (2 * π * I * (k + 1) * (z + h)) /
        (2 * π * I * (k + 1)) ^ (a + 1) * incGammaUpper a (2 * π * I * (k + 1) * z) +
      cexp (-(2 * π * I * (k + 1)) * (z + h)) / (-(2 * π * I * (k + 1))) ^ (a + 1) *
        incGammaUpper a (-(2 * π * I * (k + 1)) * z)) =
      -(a / (4 * π ^ 2)) * (z ^ (a - 1) * ((cexp (2 * π * I * ((k : ℂ) + 1) * h) +
        cexp (-(2 * π * I * ((k : ℂ) + 1) * h))) / ((k : ℂ) + 1) ^ 2) +
        (a - 1) * (L k / ((k : ℂ) + 1) ^ 2)) := by
    intro k
    have t1 := term_8_15_2 ha0 (hcre k) (hcim k) hz h
    have t2 := term_8_15_2 ha0 (hncre k) (hncim k) hz h
    simp only [c] at t1 t2
    rw [t1, t2]
    simp only [L, c]
    rw [hsq k, hsq' k]
    have hk : ((k : ℂ) + 1) ≠ 0 := by
      rw [show ((k : ℂ) + 1) = (((k + 1 : ℕ)) : ℂ) by push_cast; ring]; exact_mod_cast k.succ_ne_zero
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [c, hsq, neg_mul] at *
    field_simp
    ring
  have hsumAll := ((hF1.mul_left (z ^ (a - 1))).add (hF2.mul_left (a - 1))).mul_left
    (-(a / (4 * π ^ 2)))
  convert hsumAll using 1
  · funext k; exact hterm k
  · rw [hZ, emPsi, bernoulliFun_two]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf

/-- **DLMF 8.15.2** (`ℜa < −1`, `ℜz > 0`, `h ∈ [0, 1]`; `ζ(−a, z + h)` the series 25.11.1). -/
theorem dlmf_8_15_2 {a z : ℂ} (ha : a.re < -1) (hz : 0 < z.re) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    a * ∑' k : ℕ, (cexp (2 * π * I * (k + 1) * (z + h)) /
        (2 * π * I * (k + 1)) ^ (a + 1) * incGammaUpper a (2 * π * I * (k + 1) * z) +
      cexp (-(2 * π * I * (k + 1)) * (z + h)) / (-(2 * π * I * (k + 1))) ^ (a + 1) *
        incGammaUpper a (-(2 * π * I * (k + 1)) * z)) =
      hurwitzZetaSeries (-a) (z + h) + z ^ (a + 1) / (a + 1) + (h - 1 / 2) * z ^ a := by
  rw [← tsum_mul_left]
  exact (dlmf_8_15_2_hasSum ha hz hh).tsum_eq

end Azurite.DLMF
