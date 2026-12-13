/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.BrentZimmermann.Chapter4.ErrorFunctionSeries
public import Azurite.Texts.DLMF.Chapter6.Section2Sine
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-!
# DLMF §7.2(i)–(ii): error functions and Dawson's integral

Formalizations of <https://dlmf.nist.gov/7.2.i> and <https://dlmf.nist.gov/7.2.ii>,
equations 7.2.1–7.2.5.

* 7.2.1: `erf z`, the integral along the segment from `0` to `z`; `erfPrim z = ∫_0^z e^{−t²} dt`
  is an entire primitive of `e^{−z²}` (`hasDerivAt_erfPrim`, from Mathlib's
  `Differentiable.isExactOn_univ` and the segment FTC `segment_eq_sub`).
* 7.2.2: `erfc z`, the integral along the horizontal ray from `z` (it converges for every `z`);
  `dlmf_7_2_2` (`erfc = 1 − erf`), `dlmf_7_2_2_contour` (any contour from `z` going to `∞`
  inside a sector `|ph t| ≤ π/4 − δ`).
* 7.2.3: `faddeeva z`; `dlmf_7_2_3` (`w(z) = e^{−z²} erfc(−iz)`).
* entire: `dlmf_7_2_i_erf_entire`, `dlmf_7_2_i_erfc_entire`, `dlmf_7_2_i_faddeeva_entire`,
  `dlmf_7_2_ii_dawson_entire`.
* 7.2.4: `dlmf_7_2_4_erf`, `dlmf_7_2_4_erfc` (`z → ∞` in `|ph z| ≤ π/4 − δ`, as the filter
  `cobounded ℂ ⊓ 𝓟 (erfSector δ)`), via the vertical estimate `norm_erfPrim_sub_re_le` and the
  Gaussian integral on the real axis.
* 7.2.5: `dawson z`.
* real values: `erf_ofReal`, `erfc_ofReal` (= Brent–Zimmermann's `BZ.erf`, `BZ.erfc`).
-/

open Complex Filter Topology Set MeasureTheory Bornology
open scoped Real Interval

namespace Azurite.DLMF

/-! ### The primitive `∫_0^z e^{−t²} dt` -/

/-- `∫_0^z e^{−t²} dt` along the segment from `0` to `z`. -/
noncomputable def erfPrim (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, cexp (-(z * s) ^ 2) * z

theorem differentiable_cexp_neg_sq : Differentiable ℂ fun w : ℂ => cexp (-w ^ 2) :=
  ((differentiable_id.pow 2).neg).cexp

theorem continuous_cexp_neg_sq : Continuous fun w : ℂ => cexp (-w ^ 2) :=
  differentiable_cexp_neg_sq.continuous

/-- **`erfPrim` is an entire primitive of `e^{−z²}`.** -/
theorem hasDerivAt_erfPrim (z : ℂ) : HasDerivAt erfPrim (cexp (-z ^ 2)) z := by
  obtain ⟨F, hF⟩ := differentiable_cexp_neg_sq.isExactOn_univ
  have hF' : ∀ w, HasDerivAt F (cexp (-w ^ 2)) w := fun w => hF w (mem_univ w)
  have heq : erfPrim = fun w => F w - F 0 := by
    funext w
    exact segment_eq_sub hF' continuous_cexp_neg_sq (fun _ _ => rfl) w
  rw [heq]
  exact (hF' z).sub_const _

theorem differentiable_erfPrim : Differentiable ℂ erfPrim := fun z =>
  (hasDerivAt_erfPrim z).differentiableAt

theorem erfPrim_zero : erfPrim 0 = 0 := by simp [erfPrim]

/-- On the real axis, `erfPrim x = ∫_0^x e^{−t²} dt`. -/
theorem erfPrim_ofReal (x : ℝ) : erfPrim x = ((∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) : ℝ) : ℂ) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => erfPrim t) (cexp (-(t : ℂ) ^ 2)) t :=
    fun t _ => (hasDerivAt_erfPrim t).comp_ofReal
  have hc : Continuous fun t : ℝ => cexp (-(t : ℂ) ^ 2) :=
    continuous_cexp_neg_sq.comp continuous_ofReal
  rw [← intervalIntegral.integral_ofReal]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  rw [ofReal_zero, erfPrim_zero, sub_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show cexp (-(t : ℂ) ^ 2) = ((Real.exp (-t ^ 2) : ℝ) : ℂ)
  rw [← ofReal_pow, ← ofReal_neg, ← ofReal_exp]

/-- `∫_0^x e^{−t²} dt → √π/2` as `x → +∞`. -/
theorem tendsto_erfPrim_ofReal :
    Tendsto (fun x : ℝ => erfPrim x) atTop (𝓝 ((√π / 2 : ℝ) : ℂ)) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
    simpa using this
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  rw [hval] at h
  simp only [erfPrim_ofReal]
  exact (continuous_ofReal.tendsto _).comp h

/-- **The vertical estimate**: `|∫_x^{x+iy} e^{−t²} dt| ≤ |y| e^{−(x² − y²)}`. -/
theorem norm_erfPrim_sub_re_le (z : ℂ) :
    ‖erfPrim z - erfPrim z.re‖ ≤ |z.im| * Real.exp (-(z.re ^ 2 - z.im ^ 2)) := by
  set x := z.re
  set y := z.im
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => erfPrim (x + s * y * I))
      (cexp (-(x + s * y * I) ^ 2) * (y * I)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℂ => (x : ℂ) + s * y * I) (y * I) (s : ℂ) := by
      have := ((hasDerivAt_id (s : ℂ)).mul_const ((y : ℂ) * I)).const_add (x : ℂ)
      simpa [mul_assoc] using this
    have := (hasDerivAt_erfPrim _).comp (s : ℂ) h1
    exact this.comp_ofReal
  have hc : Continuous fun s : ℝ => cexp (-((x : ℂ) + s * y * I) ^ 2) * (y * I) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at hftc
  have hz : (x : ℂ) + y * I = z := re_add_im z
  rw [hz] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ Ι (0 : ℝ) 1, ‖cexp (-((x : ℂ) + s * y * I) ^ 2) * (y * I)‖ ≤
      |y| * Real.exp (-(x ^ 2 - y ^ 2)) := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_exp, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hre : (-((x : ℂ) + s * y * I) ^ 2).re = -(x ^ 2 - s ^ 2 * y ^ 2) := by
      simp only [neg_re, sq, mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im,
        add_im]
      ring
    rw [hre]
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg y]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using this

/-! ### The sector `|ph z| ≤ π/4 − δ` -/

/-- The closed sector `|ph z| ≤ π/4 − δ` of 7.2.4. -/
def erfSector (δ : ℝ) : Set ℂ := {z | |arg z| ≤ π / 4 - δ}

/-- In the sector, `ℜz ≥ cos θ |z|` and `ℜz² ≥ cos 2θ |z|²`, `θ = max (π/4 − δ) 0`. -/
theorem erfSector_bounds {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ erfSector δ) :
    Real.cos (max (π / 4 - δ) 0) * ‖z‖ ≤ z.re ∧
      Real.cos (2 * max (π / 4 - δ) 0) * ‖z‖ ^ 2 ≤ z.re ^ 2 - z.im ^ 2 := by
  set θ := max (π / 4 - δ) 0
  have hθ0 : 0 ≤ θ := le_max_right _ _
  have hz' : |arg z| ≤ θ := (show |arg z| ≤ π / 4 - δ from hz).trans (le_max_left _ _)
  have hθ : θ ≤ π / 2 := by
    have := abs_nonneg (arg z)
    rcases le_total (π / 4 - δ) 0 with h | h
    · rw [show θ = 0 from max_eq_right h]; positivity
    · rw [show θ = π / 4 - δ from max_eq_left h]
      have := Real.pi_pos
      linarith
  have hcos : Real.cos θ ≤ Real.cos (arg z) := by
    rw [← Real.cos_abs (arg z)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz'
  have hcos2 : Real.cos (2 * θ) ≤ Real.cos (2 * arg z) := by
    rw [← Real.cos_abs (2 * arg z), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  constructor
  · rw [← norm_mul_cos_arg z, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
  · rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z]
    have : (‖z‖ * Real.cos (arg z)) ^ 2 - (‖z‖ * Real.sin (arg z)) ^ 2 =
        Real.cos (2 * arg z) * ‖z‖ ^ 2 := by
      rw [Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq (arg z)
      linear_combination (-‖z‖ ^ 2) * this
    rw [this]
    exact mul_le_mul_of_nonneg_right hcos2 (by positivity)

theorem cos_pos_of_erfSector {δ : ℝ} (hδ : 0 < δ) :
    0 < Real.cos (max (π / 4 - δ) 0) ∧ 0 < Real.cos (2 * max (π / 4 - δ) 0) := by
  have hθ : max (π / 4 - δ) 0 < π / 4 := max_lt (by linarith) (by positivity)
  have hθ0 : 0 ≤ max (π / 4 - δ) 0 := le_max_right _ _
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩⟩

/-- **`∫_0^z e^{−t²} dt → √π/2` as `z → ∞` in `|ph z| ≤ π/4 − δ`.** -/
theorem tendsto_erfPrim_sector {δ : ℝ} (hδ : 0 < δ) :
    Tendsto erfPrim (cobounded ℂ ⊓ 𝓟 (erfSector δ)) (𝓝 ((√π / 2 : ℝ) : ℂ)) := by
  obtain ⟨hc1, hc2⟩ := cos_pos_of_erfSector hδ
  set c₁ := Real.cos (max (π / 4 - δ) 0)
  set c₂ := Real.cos (2 * max (π / 4 - δ) 0)
  set L := cobounded ℂ ⊓ 𝓟 (erfSector δ)
  have hmem : ∀ᶠ z in L, z ∈ erfSector δ := mem_inf_of_right (mem_principal_self _)
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) L atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hre : Tendsto (fun z : ℂ => z.re) L atTop := by
    refine tendsto_atTop_mono' L ?_ (hnorm.const_mul_atTop hc1)
    filter_upwards [hmem] with z hz using (erfSector_bounds hδ hz).1
  have h1 : Tendsto (fun z : ℂ => erfPrim (z.re : ℂ)) L (𝓝 ((√π / 2 : ℝ) : ℂ)) :=
    tendsto_erfPrim_ofReal.comp hre
  have h2 : Tendsto (fun z : ℂ => erfPrim z - erfPrim z.re) L (𝓝 0) := by
    have hg : Tendsto (fun z : ℂ => (c₂ * ‖z‖)⁻¹) L (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hnorm.const_mul_atTop hc2)
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hmem, hnorm.eventually_gt_atTop 0] with z hz hpos
    refine (norm_erfPrim_sub_re_le z).trans ?_
    have hb := (erfSector_bounds hδ hz).2
    have hexp : Real.exp (-(z.re ^ 2 - z.im ^ 2)) ≤ Real.exp (-(c₂ * ‖z‖ ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hx : c₂ * ‖z‖ ^ 2 ≤ Real.exp (c₂ * ‖z‖ ^ 2) := by
      have := Real.add_one_le_exp (c₂ * ‖z‖ ^ 2); linarith
    calc |z.im| * Real.exp (-(z.re ^ 2 - z.im ^ 2))
        ≤ ‖z‖ * Real.exp (-(c₂ * ‖z‖ ^ 2)) :=
          mul_le_mul (abs_im_le_norm z) hexp (Real.exp_pos _).le (norm_nonneg _)
      _ ≤ (c₂ * ‖z‖)⁻¹ := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          nlinarith
  have := h1.add h2
  simp only [add_sub_cancel, add_zero] at this
  exact this

/-! ### Definitions -/

/-- **DLMF 7.2.1**: the error function `erf z = (2/√π) ∫_0^z e^{−t²} dt` (along the segment). -/
noncomputable def erf (z : ℂ) : ℂ :=
  2 / ((√π : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, cexp (-(z * s) ^ 2) * z

/-- **DLMF 7.2.2**: the complementary error function `erfc z = (2/√π) ∫_z^∞ e^{−t²} dt`, along
the horizontal ray from `z` (which converges for every `z`; any other path to `∞` inside
`|ph t| < π/4` gives the same value, `dlmf_7_2_2_contour`). -/
noncomputable def erfc (z : ℂ) : ℂ :=
  2 / ((√π : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), cexp (-(z + s) ^ 2)

/-- **DLMF 7.2.3**: the Faddeeva function `w(z) = e^{−z²} (1 + (2i/√π) ∫_0^z e^{t²} dt)`. -/
noncomputable def faddeeva (z : ℂ) : ℂ :=
  cexp (-z ^ 2) * (1 + 2 * I / ((√π : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, cexp ((z * s) ^ 2) * z)

/-- **DLMF 7.2.5**: Dawson's integral `F(z) = e^{−z²} ∫_0^z e^{t²} dt`. -/
noncomputable def dawson (z : ℂ) : ℂ :=
  cexp (-z ^ 2) * ∫ s in (0 : ℝ)..1, cexp ((z * s) ^ 2) * z

theorem erf_eq (z : ℂ) : erf z = 2 / ((√π : ℝ) : ℂ) * erfPrim z := rfl

theorem sqrt_pi_ne_zero : ((√π : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- `∫_0^z e^{t²} dt = i ∫_0^{−iz} e^{−t²} dt`. -/
theorem integral_exp_sq_eq (z : ℂ) :
    ∫ s in (0 : ℝ)..1, cexp ((z * s) ^ 2) * z = I * erfPrim (-I * z) := by
  rw [erfPrim, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h : -(-I * z * (s : ℂ)) ^ 2 = (z * s) ^ 2 := by
    ring_nf; rw [I_sq]; ring
  rw [h]
  ring_nf
  rw [I_sq]
  ring

/-! ### The complementary error function along the ray -/

theorem integrableOn_erfc (z : ℂ) :
    IntegrableOn (fun s : ℝ => cexp (-(z + s) ^ 2)) (Ioi 0) := by
  have hg : Integrable (fun s : ℝ => Real.exp (z.im ^ 2) * Real.exp (-1 * (s + z.re) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (b := 1) one_pos).comp_add_right z.re).const_mul _
  refine (hg.mono' (by fun_prop) (ae_of_all _ fun s => ?_)).integrableOn
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (le_of_eq ?_)
  simp only [neg_re, sq, mul_re, add_re, ofReal_re, add_im, ofReal_im]
  ring

/-- `∫_0^R e^{−(z+s)²} ds → √π/2 − ∫_0^z e^{−t²} dt` as `R → ∞`. -/
theorem tendsto_erfPrim_add (z : ℂ) :
    Tendsto (fun R : ℝ => erfPrim (z + R)) atTop (𝓝 ((√π / 2 : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun R : ℝ => erfPrim ((z.re + R : ℝ) : ℂ)) atTop
      (𝓝 ((√π / 2 : ℝ) : ℂ)) :=
    tendsto_erfPrim_ofReal.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h2 : Tendsto (fun R : ℝ => erfPrim (z + R) - erfPrim ((z.re + R : ℝ) : ℂ)) atTop
      (𝓝 0) := by
    have hg : Tendsto (fun R : ℝ => |z.im| * Real.exp (z.im ^ 2) *
        Real.exp (-(z.re + R) ^ 2)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ z.re tendsto_id)))
      simpa [Function.comp_def] using this.const_mul (|z.im| * Real.exp (z.im ^ 2))
    refine squeeze_zero_norm (fun R => ?_) hg
    have h := norm_erfPrim_sub_re_le (z + R)
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at h
    rw [mul_assoc, ← Real.exp_add]
    convert h using 3
    ring
  have := h1.add h2
  simp only [add_sub_cancel, add_zero] at this
  exact this

/-- **DLMF 7.2.2**: `erfc z = 1 − erf z`, for every `z`. -/
theorem dlmf_7_2_2 (z : ℂ) : erfc z = 1 - erf z := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_erfc z) tendsto_id
  have heq : ∀ R : ℝ, ∫ s in (0 : ℝ)..R, cexp (-(z + s) ^ 2) = erfPrim (z + R) - erfPrim z :=
    fun R => integral_shift_eq_sub hasDerivAt_erfPrim continuous_cexp_neg_sq (fun _ _ => rfl) z R
  simp only [id, heq] at hlim
  have h := tendsto_nhds_unique hlim ((tendsto_erfPrim_add z).sub_const (erfPrim z))
  rw [erfc, erf_eq, h]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  push_cast
  field_simp

/-- **DLMF 7.2.2 along any path**: for a contour `c` from `z` going to `∞` inside a sector
`|ph t| ≤ π/4 − δ`, `δ > 0`, `∫_z^∞ e^{−t²} dt = (√π/2) erfc z`. -/
theorem dlmf_7_2_2_contour {z : ℂ} {c : ℝ → ℂ} {a δ : ℝ} (hδ : 0 < δ) (hca : c a = z)
    (hc : ∀ b, a ≤ b → IsContour c a b)
    (hlim : Tendsto c atTop (cobounded ℂ ⊓ 𝓟 (erfSector δ))) :
    ContourConvergesAtTop (fun t => cexp (-t ^ 2)) c a (((√π / 2 : ℝ) : ℂ) * erfc z) := by
  have heq : ∀ᶠ b in atTop, erfPrim (c b) - erfPrim z =
      contourIntegral (fun t => cexp (-t ^ 2)) c a b := by
    filter_upwards [eventually_ge_atTop a] with b hb
    rw [contourIntegral_eq_sub_of_hasDerivAt (hc b hb) (U := univ) (fun _ _ => mem_univ _)
      (fun w _ => hasDerivAt_erfPrim w) continuous_cexp_neg_sq.continuousOn, hca]
  refine (((tendsto_erfPrim_sector hδ).comp hlim).sub_const (erfPrim z)).congr' heq |>.trans ?_
  rw [dlmf_7_2_2, erf_eq]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  push_cast
  field_simp
  exact le_rfl

/-! ### Entire functions -/

theorem hasDerivAt_erf (z : ℂ) : HasDerivAt erf (2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2)) z :=
  (hasDerivAt_erfPrim z).const_mul _

/-- **DLMF §7.2(i)**: `erf` is entire. -/
theorem dlmf_7_2_i_erf_entire : Differentiable ℂ erf := fun z => (hasDerivAt_erf z).differentiableAt

/-- **DLMF §7.2(i)**: `erfc` is entire. -/
theorem dlmf_7_2_i_erfc_entire : Differentiable ℂ erfc := by
  have : erfc = fun z => 1 - erf z := funext dlmf_7_2_2
  rw [this]
  exact (differentiable_const _).sub dlmf_7_2_i_erf_entire

/-- **DLMF 7.2.3**: `w(z) = e^{−z²} erfc(−iz)`. -/
theorem dlmf_7_2_3 (z : ℂ) : faddeeva z = cexp (-z ^ 2) * erfc (-I * z) := by
  rw [faddeeva, dlmf_7_2_2, erf_eq, integral_exp_sq_eq]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- **DLMF §7.2(i)**: `w` is entire. -/
theorem dlmf_7_2_i_faddeeva_entire : Differentiable ℂ faddeeva := by
  have : faddeeva = fun z => cexp (-z ^ 2) * erfc (-I * z) := funext dlmf_7_2_3
  rw [this]
  exact differentiable_cexp_neg_sq.mul (dlmf_7_2_i_erfc_entire.comp (differentiable_id.const_mul _))

/-- `F(z) = i e^{−z²} ∫_0^{−iz} e^{−t²} dt`. -/
theorem dawson_eq (z : ℂ) : dawson z = cexp (-z ^ 2) * (I * erfPrim (-I * z)) := by
  rw [dawson, integral_exp_sq_eq]

/-- **DLMF §7.2(i)** ("as is `F(z)`"): Dawson's integral is entire. -/
theorem dlmf_7_2_ii_dawson_entire : Differentiable ℂ dawson := by
  have : dawson = fun z => cexp (-z ^ 2) * (I * erfPrim (-I * z)) := funext dawson_eq
  rw [this]
  exact differentiable_cexp_neg_sq.mul
    ((differentiable_erfPrim.comp (differentiable_id.const_mul _)).const_mul _)

/-! ### Values at infinity -/

/-- **DLMF 7.2.4**: `erf z → 1` as `z → ∞` in `|ph z| ≤ π/4 − δ` (`δ > 0`). -/
theorem dlmf_7_2_4_erf {δ : ℝ} (hδ : 0 < δ) :
    Tendsto erf (cobounded ℂ ⊓ 𝓟 (erfSector δ)) (𝓝 1) := by
  have h := (tendsto_erfPrim_sector hδ).const_mul (2 / ((√π : ℝ) : ℂ))
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hv : 2 / ((√π : ℝ) : ℂ) * ((√π / 2 : ℝ) : ℂ) = 1 := by
    push_cast; field_simp
  rw [hv] at h
  exact h

/-- **DLMF 7.2.4**: `erfc z → 0` as `z → ∞` in `|ph z| ≤ π/4 − δ` (`δ > 0`). -/
theorem dlmf_7_2_4_erfc {δ : ℝ} (hδ : 0 < δ) :
    Tendsto erfc (cobounded ℂ ⊓ 𝓟 (erfSector δ)) (𝓝 0) := by
  have h := (dlmf_7_2_4_erf hδ).const_sub 1
  rw [sub_self] at h
  exact h.congr fun z => (dlmf_7_2_2 z).symm

/-! ### Real values -/

/-- On the real axis `erf` is Brent–Zimmermann's real error function. -/
theorem erf_ofReal (x : ℝ) : erf x = (BZ.erf x : ℂ) := by
  rw [erf_eq, erfPrim_ofReal, BZ.erf_eq_integral]
  push_cast
  ring

/-- On the real axis `erfc` is Brent–Zimmermann's real complementary error function. -/
theorem erfc_ofReal (x : ℝ) : erfc x = (BZ.erfc x : ℂ) := by
  rw [dlmf_7_2_2, erf_ofReal, BZ.erf]
  push_cast
  ring

end Azurite.DLMF
