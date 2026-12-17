/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Laplace
public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes
public import Azurite.Texts.DLMF.Chapter5.Section9
public import Azurite.Texts.DLMF.Chapter5.Section12

@[expose] public section

/-!
# The terminant bound `|Λ_p| ≤ 1 + χ(p)` (after Nemes 2017b, Prop. B.3)

For `p, c > 0` and `ζ` off `(−∞, 0]`,

  `|∫₀^∞ y^{2p−1} e^{−cy²} ζ/(ζ + y²) dy| ≤ (1 + χ(p)) Γ(p)/(2c^p)`

(`norm_terminant_le`); the left side is `Γ(p)/(2c^p) Λ_p(cζ)` in Dingle's notation. Proof: write
`ζ/(ζ + y²) = 1 − y²/(ζ + y²)` and `1/(ζ + y²) = d ∫₀^∞ e^{−(ζ+y²)dτ} dτ` with `d = ζ^{−1/2}`
(`ℜd > 0`, `ℜ(ζd) > 0`), swap the integrals, evaluate the Gaussian moment
`∫ y^{2p+1}e^{−(c+dτ)y²} = Γ(p+1)/(2(c + dτ)^{p+1})` (5.9.1) and use
`|c + dτ|² ≥ c² + |d|²τ²` and `p ∫₀^∞ (1 + u²)^{−(p+1)/2} du = χ(p)` (5.12.3).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### `p ∫₀^∞ (1 + u²)^{−(p+1)/2} du = χ(p)` -/

theorem integral_beta_half {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-((p + 1) / 2)) =
      Real.Gamma (1 / 2) * Real.Gamma (p / 2) / Real.Gamma ((p + 1) / 2) := by
  have h := dlmf_5_12_3 (a := ((1 / 2 : ℝ) : ℂ)) (b := ((p / 2 : ℝ) : ℂ)) (by simp)
    (by simp; positivity)
  rw [dlmfBeta] at h
  have hc : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) /
      (1 + (t : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-((p + 1) / 2)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have e1 : (t : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) = ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]; push_cast; ring_nf
    have e2 : (1 + (t : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) =
        (((1 + t) ^ ((p + 1) / 2 : ℝ) : ℝ) : ℂ) := by
      rw [ofReal_cpow (by linarith)]; push_cast; ring_nf
    rw [e1, e2, Real.rpow_neg (x := 1 + t) (by linarith)]
    push_cast; ring
  rw [hc, ← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  have h' : ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-((p + 1) / 2)) =
      Real.Gamma (1 / 2) * Real.Gamma (p / 2) / Real.Gamma (1 / 2 + p / 2) := by exact_mod_cast h
  rw [h']; congr 2; ring

theorem integral_one_add_sq_rpow {p : ℝ} (hp : 0 < p) :
    ∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-((p + 1) / 2)) = airyChi p / p := by
  have hs := integral_comp_rpow_Ioi (fun t : ℝ => t ^ (-(1 / 2) : ℝ) * (1 + t) ^ (-((p + 1) / 2)))
    (p := 2) two_ne_zero
  rw [integral_beta_half hp] at hs
  have hl : ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      ((x ^ (2 : ℝ)) ^ (-(1 / 2) : ℝ) * (1 + x ^ (2 : ℝ)) ^ (-((p + 1) / 2))) =
      2 * ∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-((p + 1) / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    rw [smul_eq_mul, ← Real.rpow_mul hx0.le, show (2 : ℝ) * -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show x ^ (2 : ℝ) = x ^ 2 by norm_cast, abs_two]
    field_simp
  rw [hl] at hs
  have hg := Real.Gamma_add_one (s := p / 2) (by positivity)
  rw [airyChi, show p / 2 + 1 / 2 = (p + 1) / 2 by ring, hg, ← Real.Gamma_one_half_eq]
  have hG := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)).ne'
  have hI : ∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-((p + 1) / 2)) =
      Real.Gamma (1 / 2) * Real.Gamma (p / 2) / Real.Gamma ((p + 1) / 2) / 2 := by linarith
  rw [hI]; field_simp

theorem integrableOn_one_add_sq_rpow {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-((p + 1) / 2))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_one_add_sq_rpow hp]
  have := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < p / 2 + 1))
  have := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < p / 2 + 1 / 2))
  have := Real.sqrt_pos.2 Real.pi_pos
  unfold airyChi; positivity

/-- `∫₀^∞ y^{2p−1} e^{−cy²} dy = Γ(p)/(2c^p)`. -/
theorem integral_term_gauss {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * Real.exp (-c * y ^ 2) = Real.Gamma p / (2 * c ^ p) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * p - 1) (b := c) two_pos
    (by linarith) hc
  have e : ∀ y : ℝ, y ^ (2 : ℝ) = y ^ 2 := fun y => by norm_cast
  simp only [e] at h
  rw [h, show (2 * p - 1 + 1) / 2 = p by ring, show -(2 * p - 1 + 1) / 2 = -p by ring,
    Real.rpow_neg hc.le]
  field_simp

theorem integrableOn_term_gauss {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => y ^ (2 * p - 1) * Real.exp (-c * y ^ 2)) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith)

/-! ### The direction `d = ζ^{−1/2}` -/

theorem re_cpow_half_pos_slit {ζ : ℂ} (hζ : ζ ∈ slitPlane) : 0 < (ζ ^ (1 / 2 : ℂ)).re := by
  have h0 := slitPlane_ne_zero hζ
  have hw0 : ζ ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => h0 h.1
  have ha : |(1 / 2 : ℝ) * arg ζ| < π := by
    have := abs_arg_le_pi ζ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [Real.pi_pos]
  have harg : arg (ζ ^ (1 / 2 : ℂ)) = 1 / 2 * arg ζ := by
    rw [← log_im, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      log_cpow_of_abs_lt h0 ha]
    simp [log_im]
  have hlt : |arg (ζ ^ (1 / 2 : ℂ))| < π / 2 := by
    have := abs_arg_le_pi ζ
    rw [harg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hne : |arg ζ| ≠ π := by
      intro h
      rcases abs_eq (Real.pi_pos.le) |>.1 h with h | h
      · exact (mem_slitPlane_iff_arg.1 hζ).1 h
      · linarith [neg_pi_lt_arg ζ]
    have : |arg ζ| < π := lt_of_le_of_ne this hne
    linarith
  have hc := Complex.cos_arg hw0
  have : 0 < Real.cos (arg (ζ ^ (1 / 2 : ℂ))) := by
    rw [← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (arg (ζ ^ (1 / 2 : ℂ)))], hlt⟩
  rw [hc] at this
  exact (div_pos_iff_of_pos_right (norm_pos_iff.2 hw0)).1 this

theorem re_inv_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w⁻¹).re := by
  rw [inv_re]
  have : 0 < normSq w := normSq_pos.2 (fun h => by rw [h] at hw; simp at hw)
  positivity

/-! ### Pieces of the terminant bound -/

/-- `1/w = d ∫₀^∞ e^{−wdτ} dτ` when `ℜ(wd) > 0`. -/
theorem one_div_eq_integral_exp {w d : ℂ} (hd : d ≠ 0) (h : 0 < (w * d).re) :
    1 / w = d * ∫ τ in Ioi (0 : ℝ), cexp (-(w * d) * τ) := by
  have hw : w ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_re] at h; exact lt_irrefl _ h
  rw [integral_exp_mul_complex_Ioi (by simpa using h) 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

/-- `|∫₀^∞ y^q e^{−zy²} dy| = Γ((q+1)/2)/(2|z|^{(q+1)/2})` for `q > −1`, `ℜz > 0`. -/
theorem norm_integral_cgauss {q : ℝ} (hq : -1 < q) {z : ℂ} (hz : 0 < z.re) :
    ‖∫ y in Ioi (0 : ℝ), ((y ^ q : ℝ) : ℂ) * cexp (-(z * (y : ℂ) ^ 2))‖ =
      Real.Gamma ((q + 1) / 2) / (2 * ‖z‖ ^ ((q + 1) / 2)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have h := dlmf_5_9_1 (ν := ((q + 1 : ℝ) : ℂ)) (μ := 2) (z := z) (by simp; linarith) two_pos hz
  have hI : ∫ y in Ioi (0 : ℝ), ((y ^ q : ℝ) : ℂ) * cexp (-(z * (y : ℂ) ^ 2)) =
      ∫ t in Ioi (0 : ℝ), cexp (-(z * ((t ^ (2 : ℝ) : ℝ) : ℂ))) * (t : ℂ) ^ (((q + 1 : ℝ) : ℂ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [ofReal_cpow ht0.le, show (t ^ (2 : ℝ) : ℝ) = t ^ 2 by norm_cast]
    push_cast; ring_nf
  rw [hI, ← h]
  have hw : ((q + 1 : ℝ) : ℂ) / ((2 : ℝ) : ℂ) = (((q + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hw, Complex.Gamma_ofReal, norm_mul, norm_mul, norm_div, norm_div, norm_one, norm_real,
    Real.norm_of_nonneg (by positivity), bess_norm_cpow_real hz0, norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos (by linarith)).le]
  field_simp

/-- `∫₀^∞ (c² + a²τ²)^{−(p+1)/2} dτ = χ(p)/(p a c^p)`. -/
theorem integral_sq_add_sq_rpow {p c a : ℝ} (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) :
    ∫ τ in Ioi (0 : ℝ), (c ^ 2 + a ^ 2 * τ ^ 2) ^ (-((p + 1) / 2)) =
      airyChi p / (p * a * c ^ p) := by
  have hpt : ∀ τ : ℝ, (c ^ 2 + a ^ 2 * τ ^ 2) ^ (-((p + 1) / 2)) =
      c ^ (-(p + 1)) * (1 + (a / c * τ) ^ 2) ^ (-((p + 1) / 2)) := fun τ => by
    rw [show c ^ 2 + a ^ 2 * τ ^ 2 = c ^ 2 * (1 + (a / c * τ) ^ 2) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    push_cast; ring_nf
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_comp_mul_left_Ioi
    (fun u => (1 + u ^ 2) ^ (-((p + 1) / 2))) 0 (by positivity : 0 < a / c), mul_zero,
    smul_eq_mul, integral_one_add_sq_rpow hp, Real.rpow_neg hc.le,
    Real.rpow_add hc, Real.rpow_one]
  field_simp

theorem integrableOn_sq_add_sq_rpow {p c a : ℝ} (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ => (c ^ 2 + a ^ 2 * τ ^ 2) ^ (-((p + 1) / 2))) (Ioi 0) := by
  have h0 : IntegrableOn (fun x : ℝ => (1 + (a / c * x) ^ 2) ^ (-((p + 1) / 2))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => (1 + u ^ 2) ^ (-((p + 1) / 2))) 0
      (by positivity : 0 < a / c)).2 (by rw [mul_zero]; exact integrableOn_one_add_sq_rpow hp)
  have h : IntegrableOn (fun x : ℝ => c ^ (-(p + 1)) * (1 + (a / c * x) ^ 2) ^ (-((p + 1) / 2)))
      (Ioi 0) := h0.integrable.const_mul (c ^ (-(p + 1)))
  refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  rw [show c ^ 2 + a ^ 2 * τ ^ 2 = c ^ 2 * (1 + (a / c * τ) ^ 2) by field_simp,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  push_cast; ring_nf

/-! ### The terminant bound -/

theorem norm_cexp_neg_mul_le_one {a : ℂ} (ha : 0 ≤ a.re) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖cexp (-a * τ)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_one_iff.2 (by nlinarith)

theorem norm_add_mul_sq_ge {c : ℝ} (hc : 0 < c) {d : ℂ} (hd : 0 < d.re) {τ : ℝ} (hτ : 0 ≤ τ) :
    c ^ 2 + ‖d‖ ^ 2 * τ ^ 2 ≤ ‖(c : ℂ) + d * τ‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, zero_add, mul_zero, sub_zero]
  nlinarith [mul_nonneg (mul_nonneg hc.le hd.le) hτ]

/-- **The tail of the terminant**: `|∫₀^∞ y^{2p+1}e^{−cy²}/(ζ + y²) dy| ≤ χ(p) Γ(p)/(2c^p)`. -/
theorem norm_terminant_tail_le {p c : ℝ} (hp : 0 < p) (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * p + 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ) / (ζ + (y : ℂ) ^ 2)‖ ≤
      airyChi p * (Real.Gamma p / (2 * c ^ p)) := by
  set w := ζ ^ (1 / 2 : ℂ) with hwdef
  have hw : 0 < w.re := re_cpow_half_pos_slit hζ
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; exact lt_irrefl _ hw
  set d := w⁻¹ with hddef
  have hd : 0 < d.re := re_inv_pos hw
  have hd0 : d ≠ 0 := inv_ne_zero hw0
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hζd : ζ * d = w := by
    rw [hddef]; nth_rewrite 1 [← cpow_half_sq ζ]; rw [← hwdef]; field_simp
  set g : ℝ → ℝ := fun y => y ^ (2 * p + 1) * Real.exp (-c * y ^ 2) with hgdef
  have hg : IntegrableOn g (Ioi 0) := by
    have := integrableOn_term_gauss (p := p + 1) (by linarith) hc
    refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [hgdef, show 2 * (p + 1) - 1 = 2 * p + 1 by ring]
  have hgc : Continuous g := by
    have : Continuous fun y : ℝ => y ^ (2 * p + 1) := Real.continuous_rpow_const (by linarith)
    simp only [hgdef]; fun_prop
  set F : ℝ → ℝ → ℂ := fun y τ => (g y : ℂ) * (d * cexp (-((ζ + (y : ℂ) ^ 2) * d) * τ)) with hF
  have hpos : ∀ y : ℝ, 0 < ((ζ + (y : ℂ) ^ 2) * d).re := fun y => by
    rw [add_mul, add_re, hζd]
    have : 0 ≤ ((y : ℂ) ^ 2 * d).re := by
      rw [← ofReal_pow, re_ofReal_mul]; positivity
    linarith
  have hge : ∀ y : ℝ, w.re ≤ ((ζ + (y : ℂ) ^ 2) * d).re := fun y => by
    rw [add_mul, add_re, hζd]
    have : 0 ≤ ((y : ℂ) ^ 2 * d).re := by
      rw [← ofReal_pow, re_ofReal_mul]; positivity
    linarith
  -- step 1: insert the τ-integral
  have h1 : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p + 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ) /
      (ζ + (y : ℂ) ^ 2) = ∫ y in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), F y τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [hF]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← one_div_eq_integral_exp hd0 (hpos y), div_eq_mul_one_div]
  -- step 2: integrability on the product
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have he : Integrable (fun τ : ℝ => ‖d‖ * Real.exp (-w.re * τ)) (volume.restrict (Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 hw).const_mul _
    have hgn : Integrable (fun y : ℝ => ‖g y‖) (volume.restrict (Ioi 0)) := hg.norm
    have hB := hgn.mul_prod he
    refine hB.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def]
      fun_prop
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun q hq => ?_
      obtain ⟨hy, hτ⟩ := hq
      have hτ' : (0 : ℝ) ≤ q.2 := le_of_lt hτ
      simp only [Function.uncurry_def, hF, norm_mul, norm_real, Real.norm_eq_abs]
      rw [Complex.norm_exp]
      gcongr
      have hge := hge q.1
      rw [show (-((ζ + (q.1 : ℂ) ^ 2) * d) * (q.2 : ℂ)).re = -(((ζ + (q.1 : ℂ) ^ 2) * d).re * q.2) by
        simp]
      nlinarith
  -- step 3: swap
  rw [h1, integral_integral_swap hint]
  -- step 4–6: bound the τ-integrand
  have hbound : ∀ τ ∈ Ioi (0 : ℝ), ‖∫ y in Ioi (0 : ℝ), F y τ‖ ≤
      ‖d‖ * (Real.Gamma (p + 1) / 2) * (c ^ 2 + ‖d‖ ^ 2 * τ ^ 2) ^ (-((p + 1) / 2)) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := le_of_lt hτ
    have hz : 0 < ((c : ℂ) + d * τ).re := by
      simp only [add_re, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero]; nlinarith
    have hz0 : (c : ℂ) + d * τ ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
    have hinner : ∫ y in Ioi (0 : ℝ), F y τ = d * cexp (-(ζ * d) * τ) *
        ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p + 1) : ℝ) : ℂ) * cexp (-(((c : ℂ) + d * τ) * (y : ℂ) ^ 2)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      simp only [hF, hgdef]
      push_cast
      have : cexp (-(c : ℂ) * (y : ℂ) ^ 2) * cexp (-((ζ + (y : ℂ) ^ 2) * d) * τ) =
          cexp (-(ζ * d) * τ) * cexp (-(((c : ℂ) + d * τ) * (y : ℂ) ^ 2)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination (((y ^ (2 * p + 1) : ℝ) : ℂ) * d) * this
    rw [hinner, norm_mul, norm_mul, norm_integral_cgauss (by linarith) hz,
      show (2 * p + 1 + 1) / 2 = p + 1 by ring]
    have hE : ‖cexp (-(ζ * d) * τ)‖ ≤ 1 :=
      norm_cexp_neg_mul_le_one (by rw [hζd]; exact hw.le) hτ0
    have hsq := norm_add_mul_sq_ge hc hd hτ0
    have hpow : (c ^ 2 + ‖d‖ ^ 2 * τ ^ 2) ^ ((p + 1) / 2) ≤ ‖(c : ℂ) + d * τ‖ ^ (p + 1) := by
      rw [show ‖(c : ℂ) + d * τ‖ ^ (p + 1) = (‖(c : ℂ) + d * τ‖ ^ 2) ^ ((p + 1) / 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring]
      exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
    have hG := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < p + 1)
    have hpos2 : 0 < (c ^ 2 + ‖d‖ ^ 2 * τ ^ 2) ^ ((p + 1) / 2) := by positivity
    rw [Real.rpow_neg (by positivity)]
    calc ‖d‖ * ‖cexp (-(ζ * d) * τ)‖ * (Real.Gamma (p + 1) / (2 * ‖(c : ℂ) + d * τ‖ ^ (p + 1)))
        ≤ ‖d‖ * 1 * (Real.Gamma (p + 1) / (2 * (c ^ 2 + ‖d‖ ^ 2 * τ ^ 2) ^ ((p + 1) / 2))) := by
          gcongr
      _ = ‖d‖ * (Real.Gamma (p + 1) / 2) * ((c ^ 2 + ‖d‖ ^ 2 * τ ^ 2) ^ ((p + 1) / 2))⁻¹ := by
          field_simp
  have hBint := (integrableOn_sq_add_sq_rpow hp hc hdn).integrable.const_mul
    (‖d‖ * (Real.Gamma (p + 1) / 2))
  refine (norm_integral_le_of_norm_le hBint ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall hbound))).trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul, integral_sq_add_sq_rpow hp hc hdn,
    Real.Gamma_add_one hp.ne']
  field_simp

/-- **The terminant bound** (Nemes 2017b, Prop. B.3, in Laplace form): for `p, c > 0` and `ζ` off
`(−∞, 0]`, `|∫₀^∞ y^{2p−1} e^{−cy²} ζ/(ζ + y²) dy| ≤ (1 + χ(p)) Γ(p)/(2c^p)`. -/
theorem norm_terminant_le {p c : ℝ} (hp : 0 < p) (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2))‖ ≤
      (1 + airyChi p) * (Real.Gamma p / (2 * c ^ p)) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_add_sq_ge hζ
  have hf : IntegrableOn (fun y : ℝ => y ^ (2 * p - 1) * Real.exp (-c * y ^ 2)) (Ioi 0) :=
    integrableOn_term_gauss hp hc
  have hg : IntegrableOn (fun y : ℝ => y ^ (2 * p + 1) * Real.exp (-c * y ^ 2)) (Ioi 0) := by
    have := integrableOn_term_gauss (p := p + 1) (by linarith) hc
    refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [show 2 * (p + 1) - 1 = 2 * p + 1 by ring]
  have hgK : IntegrableOn (fun y : ℝ => ((y ^ (2 * p + 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ) /
      (ζ + (y : ℂ) ^ 2)) (Ioi 0) := by
    refine (hg.integrable.const_mul (1 / c₀)).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun y hy => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have h1 : Continuous fun y : ℝ => y ^ (2 * p + 1) := Real.continuous_rpow_const (by linarith)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y _ => add_sq_ne_zero_of_slit hζ y
    · have hy0 : (0 : ℝ) < y := hy
      rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_one_div,
        mul_comm (1 / c₀)]
      gcongr
      exact hlow y
  have hsplit : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p - 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ) *
      (ζ / (ζ + (y : ℂ) ^ 2)) = ((Real.Gamma p / (2 * c ^ p) : ℝ) : ℂ) -
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * p + 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ) / (ζ + (y : ℂ) ^ 2) := by
    have hf' : Integrable (fun y : ℝ => ((y ^ (2 * p - 1) * Real.exp (-c * y ^ 2) : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := hf.ofReal
    rw [← integral_term_gauss hp hc, integral_complex_ofReal.symm, ← integral_sub hf' hgK.integrable]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    have hd := add_sq_ne_zero_of_slit hζ y
    have hpow : y ^ (2 * p + 1) = y ^ (2 * p - 1) * y ^ 2 := by
      rw [show (2 * p + 1) = (2 * p - 1) + 2 by ring, Real.rpow_add hy0]; norm_cast
    rw [hpow]
    push_cast
    field_simp
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_real, Real.norm_of_nonneg (by have := Real.Gamma_pos_of_pos hp; positivity)]
  have := norm_terminant_tail_le hp hc hζ
  linarith

end Azurite.DLMF
