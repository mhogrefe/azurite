/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11Uniform
public import Azurite.Texts.DLMF.Chapter5.Section11BoydRotate
public import Azurite.Texts.DLMF.Chapter5.Section12Holo

@[expose] public section

/-!
# §8.11: `Γ(a, z)` on the Riemann surface as an integral along a rotated ray

For `ℜz > 0`, 8.6.5 is `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt`. Along the ray
`t = r e^{iω}` (`|ω| < π`) the integral `rayInt ω a ζ` converges for `ℜ(ζ e^{iω}) > 0` and is
analytic in `ζ` there (`differentiableOn_rayInt`); for `ζ` in both half-planes it equals the
integral along the positive axis (`rayInt_eq_zero`, contour rotation). Since
`Γ(a, e^w) = eiP (1 − a) w` (`incGammaUpperW`) is entire in `w`, the identity theorem gives

`Γ(a, e^w) = e^{aw} e^{−e^w} rayInt ω a (e^w)` for `|ℑw + ω| < π/2` (`incGammaUpperW_eq_rayInt`),

for every fixed `a`. The parameter `a` may then be specialized to a function of `w`
(`a = e^w + 1` for `Γ(z + 1, z)`, `a = e^w` for `Γ(a, λa)`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Geometry of `1 + r e^{iψ}` -/

theorem one_add_polar_re_im (r ψ : ℝ) :
    (1 + (r : ℂ) * cexp (ψ * I)).re = 1 + r * Real.cos ψ ∧
      (1 + (r : ℂ) * cexp (ψ * I)).im = r * Real.sin ψ := by
  constructor <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem one_add_polar_mem_slitPlane {ψ : ℝ} (hψ : |ψ| < π) {r : ℝ} (hr : 0 ≤ r) :
    1 + (r : ℂ) * cexp (ψ * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff, (one_add_polar_re_im r ψ).1, (one_add_polar_re_im r ψ).2]
  by_cases h : r * Real.sin ψ = 0
  · left
    rcases mul_eq_zero.1 h with h0 | h0
    · rw [h0]; norm_num
    · have := (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hψ).1 (abs_lt.1 hψ).2).1 h0
      rw [this, Real.cos_zero]; linarith
  · exact Or.inr h

theorem norm_one_add_polar_sq (r ψ : ℝ) :
    ‖1 + (r : ℂ) * cexp (ψ * I)‖ ^ 2 = 1 + 2 * r * Real.cos ψ + r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, (one_add_polar_re_im r ψ).1,
    (one_add_polar_re_im r ψ).2]
  nlinarith [Real.sin_sq_add_cos_sq ψ]

theorem norm_one_add_polar_ge {ψ : ℝ} (hψ : |ψ| ≤ π) {r : ℝ} (_hr : 0 ≤ r) :
    (1 + r) * Real.cos (ψ / 2) ≤ ‖1 + (r : ℂ) * cexp (ψ * I)‖ := by
  have hc : 0 ≤ Real.cos (ψ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hψ).1], by linarith [(abs_le.1 hψ).2]⟩
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_one_add_polar_sq, show ψ = 2 * (ψ / 2) by ring, Real.cos_two_mul,
    show 2 * (ψ / 2) / 2 = ψ / 2 by ring]
  have h1 : Real.cos (ψ / 2) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (ψ / 2)]
  nlinarith [mul_nonneg (sq_nonneg (1 - r)) (sub_nonneg.2 h1)]

theorem norm_one_add_polar_le (ψ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖1 + (r : ℂ) * cexp (ψ * I)‖ ≤ 1 + r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I,
    mul_one]

theorem rpow_le_of_between {x c R s : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 1 ≤ R) (h1 : c * R ≤ x)
    (h2 : x ≤ R) : x ^ s ≤ c ^ (-|s|) * R ^ |s| := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  have hcinv : 1 ≤ c ^ (-|s|) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc1 (by simp)
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    calc x ^ s ≤ R ^ s := Real.rpow_le_rpow hx.le h2 hs
      _ ≤ c ^ (-s) * R ^ s := by
          rw [abs_of_nonneg hs] at hcinv
          exact le_mul_of_one_le_left (by positivity) hcinv
  · rw [abs_of_neg hs, neg_neg]
    calc x ^ s ≤ (c * R) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs.le
      _ = c ^ s * R ^ s := Real.mul_rpow hc.le (by linarith)
      _ ≤ c ^ s * R ^ (-s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)

/-! ### The integrand along a ray -/

/-- `e^{−ζt} (1 + t)^{a−1}`. -/
noncomputable def rayF (a ζ t : ℂ) : ℂ := cexp (-(ζ * t)) * (1 + t) ^ (a - 1)

/-- `∫ e^{−ζt} (1 + t)^{a−1} dt` along the ray `t = r e^{iω}`. -/
noncomputable def rayInt (ω : ℝ) (a ζ : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), rotRay (rayF a ζ) ω r

/-- The constant in the bound of `(1 + t)^{a−1}` on rays `|ph t| ≤ |ω|`. -/
noncomputable def rayK (ω : ℝ) (a : ℂ) : ℝ :=
  Real.cos (ω / 2) ^ (-|a.re - 1|) * Real.exp (π * |a.im|)

theorem rayK_nonneg (ω : ℝ) (a : ℂ) (hω : |ω| < π) : 0 ≤ rayK ω a := by
  have : 0 < Real.cos (ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hω).1], by linarith [(abs_lt.1 hω).2]⟩
  unfold rayK; positivity

theorem norm_one_add_cpow_le {ω : ℝ} (hω : |ω| < π) (a : ℂ) {ψ : ℝ} (hψ : |ψ| ≤ |ω|) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖(1 + (r : ℂ) * cexp (ψ * I)) ^ (a - 1)‖ ≤ rayK ω a * (1 + r) ^ |a.re - 1| := by
  have hcω : 0 < Real.cos (ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hω).1], by linarith [(abs_lt.1 hω).2]⟩
  have hcψ : Real.cos (ω / 2) ≤ Real.cos (ψ / 2) := by
    rw [← Real.cos_abs (ω / 2), ← Real.cos_abs (ψ / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
    · rw [abs_div, abs_two]; linarith [Real.pi_pos]
    · rw [abs_div, abs_div, abs_two]; linarith
  have hlow : Real.cos (ω / 2) * (1 + r) ≤ ‖1 + (r : ℂ) * cexp (ψ * I)‖ := by
    refine le_trans ?_ (norm_one_add_polar_ge (hψ.trans hω.le) hr)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcψ (by linarith)
  have h := norm_cpow_le_exp (1 + (r : ℂ) * cexp (ψ * I)) (a - 1)
  have hb := rpow_le_of_between (s := (a - 1).re) hcω (Real.cos_le_one _) (by linarith : 1 ≤ 1 + r)
    hlow (norm_one_add_polar_le ψ hr)
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h hb
  calc _ ≤ ‖1 + (r : ℂ) * cexp (ψ * I)‖ ^ (a.re - 1) * Real.exp (π * |a.im|) := h
    _ ≤ Real.cos (ω / 2) ^ (-|a.re - 1|) * (1 + r) ^ |a.re - 1| * Real.exp (π * |a.im|) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by rw [rayK]; ring

theorem norm_rayF_le {ω : ℝ} (hω : |ω| < π) (a ζ : ℂ) {ψ : ℝ} (hψ : |ψ| ≤ |ω|) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖rayF a ζ (r * cexp (ψ * I))‖ ≤
      Real.exp (-(r * (ζ * cexp (ψ * I)).re)) * (rayK ω a * (1 + r) ^ |a.re - 1|) := by
  rw [rayF, norm_mul, Complex.norm_exp]
  refine mul_le_mul (le_of_eq ?_) (norm_one_add_cpow_le hω a hψ hr) (norm_nonneg _)
    (Real.exp_pos _).le
  congr 1
  rw [show ζ * ((r : ℂ) * cexp (ψ * I)) = (r : ℂ) * (ζ * cexp (ψ * I)) by ring, neg_re,
    re_ofReal_mul]

theorem differentiableAt_rayF (a ζ : ℂ) {t : ℂ} (ht : 1 + t ∈ slitPlane) :
    DifferentiableAt ℂ (rayF a ζ) t := by
  unfold rayF
  exact ((differentiableAt_id.const_mul ζ).neg.cexp).mul
    (((differentiableAt_id.const_add 1).cpow (differentiableAt_const _) ht))

theorem continuous_rotRay_rayF {ω : ℝ} (hω : |ω| < π) (a ζ : ℂ) :
    ContinuousOn (fun r : ℝ => rotRay (rayF a ζ) ω r) (Ici 0) := by
  intro r hr
  have hd := differentiableAt_rayF a ζ (one_add_polar_mem_slitPlane hω (show (0 : ℝ) ≤ r from hr))
  have hc : ContinuousAt (fun r : ℝ => (r : ℂ) * cexp (ω * I)) r := by fun_prop
  have h := ContinuousAt.comp (g := rayF a ζ) (f := fun r : ℝ => (r : ℂ) * cexp (ω * I))
    hd.continuousAt hc
  exact (continuousAt_const.mul h).continuousWithinAt

theorem aestronglyMeasurable_rotRay_rayF {ω : ℝ} (hω : |ω| < π) (a ζ : ℂ) :
    AEStronglyMeasurable (fun r : ℝ => rotRay (rayF a ζ) ω r) (volume.restrict (Ioi 0)) :=
  ((continuous_rotRay_rayF hω a ζ).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

/-- The dominating function on `ℜ(ζ e^{iω}) ≥ b`. -/
theorem norm_rotRay_rayF_le {ω : ℝ} (hω : |ω| < π) (a : ℂ) {ζ : ℂ} {b : ℝ}
    (hb : b ≤ (ζ * cexp (ω * I)).re) {r : ℝ} (hr : 0 ≤ r) :
    ‖rotRay (rayF a ζ) ω r‖ ≤ rayK ω a * ((1 + r) ^ |a.re - 1| * Real.exp (-(b * r))) := by
  rw [rotRay, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_rayF_le hω a ζ le_rfl hr).trans ?_
  have hK := rayK_nonneg ω a hω
  have he : Real.exp (-(r * (ζ * cexp (ω * I)).re)) ≤ Real.exp (-(b * r)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ Real.exp (-(b * r)) * (rayK ω a * (1 + r) ^ |a.re - 1|) :=
        mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

theorem integrableOn_rotRay_rayF {ω : ℝ} (hω : |ω| < π) (a : ℂ) {ζ : ℂ}
    (hζ : 0 < (ζ * cexp (ω * I)).re) :
    IntegrableOn (fun r : ℝ => rotRay (rayF a ζ) ω r) (Ioi 0) :=
  Integrable.mono' ((integrableOn_one_add_rpow_mul_exp_neg_mul _ hζ).const_mul (rayK ω a))
    (aestronglyMeasurable_rotRay_rayF hω a ζ)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun _ hr =>
      norm_rotRay_rayF_le hω a le_rfl (le_of_lt hr)))

/-- `rayInt ω a` is analytic on the half-plane `ℜ(ζ e^{iω}) > 0`. -/
theorem differentiableOn_rayInt {ω : ℝ} (hω : |ω| < π) (a : ℂ) :
    DifferentiableOn ℂ (rayInt ω a) {ζ | 0 < (ζ * cexp (ω * I)).re} := by
  have hopen : IsOpen {ζ : ℂ | 0 < (ζ * cexp (ω * I)).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  refine differentiableOn_integral_of_holo (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun ζ (r : ℝ) => rotRay (rayF a ζ) ω r)
    (F' := fun ζ (r : ℝ) => -((r : ℂ) * cexp (ω * I)) * rotRay (rayF a ζ) ω r)
    (fun ζ _ => aestronglyMeasurable_rotRay_rayF hω a ζ)
    (fun ζ _ => ((by fun_prop : Continuous fun r : ℝ => -((r : ℂ) * cexp (ω * I))
      ).aestronglyMeasurable.mul (aestronglyMeasurable_rotRay_rayF hω a ζ))) fun ζ₀ hζ₀ => ?_
  have hζ₀' : 0 < (ζ₀ * cexp (ω * I)).re := hζ₀
  set c := (ζ₀ * cexp (ω * I)).re / 4 with hc
  have hc0 : 0 < c := by positivity
  have hre : ∀ ζ ∈ Metric.closedBall ζ₀ (2 * c), 2 * c ≤ (ζ * cexp (ω * I)).re := by
    intro ζ hζ
    have h1 : |((ζ - ζ₀) * cexp (ω * I)).re| ≤ 2 * c := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← dist_eq_norm]
      exact Metric.mem_closedBall.1 hζ
    have h2 : (ζ * cexp (ω * I)).re = (ζ₀ * cexp (ω * I)).re + ((ζ - ζ₀) * cexp (ω * I)).re := by
      rw [← add_re]; congr 1; ring
    rw [h2]; linarith [(abs_le.1 h1).1]
  refine ⟨c, hc0, fun ζ hζ => ?_, fun r => rayK ω a * ((1 + r) ^ |a.re - 1| *
    Real.exp (-(2 * c * r))), (integrableOn_one_add_rpow_mul_exp_neg_mul _
      (by positivity : (0 : ℝ) < 2 * c)).const_mul _, ?_, ?_⟩
  · have := hre ζ (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hζ)
    show 0 < (ζ * cexp (ω * I)).re
    linarith
  · refine ae_of_all _ fun r ζ _ => ?_
    have h1 : HasDerivAt (fun ζ : ℂ => cexp (-(ζ * ((r : ℂ) * cexp (ω * I)))))
        (cexp (-(ζ * ((r : ℂ) * cexp (ω * I)))) * -((r : ℂ) * cexp (ω * I))) ζ :=
      (((hasDerivAt_id ζ).mul_const ((r : ℂ) * cexp (ω * I))).neg).cexp |>.congr_deriv (by simp)
    have h2 := (h1.mul_const ((1 + (r : ℂ) * cexp (ω * I)) ^ (a - 1))).const_mul (cexp (ω * I))
    refine h2.congr_deriv ?_
    simp only [rotRay, rayF]
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr ζ hζ => ?_)
    exact norm_rotRay_rayF_le hω a (hre ζ hζ) (le_of_lt hr)

theorem one_add_pow_le_two_pow_mul (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ n ≤ 2 ^ n * (1 + r ^ n) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + r ^ n) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg hr n])
  · calc (1 + r) ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * r ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + r ^ n) := by gcongr; linarith

/-- **Rotation of the ray**: for `ζ = e^w` with `|ℑw| < π/2` and `|ℑw + ω| < π/2`, the integral
along the ray `ph t = ω` is the integral along the positive axis. -/
theorem rayInt_eq_zero {ω : ℝ} (hω : |ω| < π) (a : ℂ) {w : ℂ} (h1 : |w.im| < π / 2)
    (h2 : |w.im + ω| < π / 2) : rayInt ω a (cexp w) = rayInt 0 a (cexp w) := by
  set m := max |w.im| |w.im + ω| with hm
  have hmπ : m < π / 2 := max_lt h1 h2
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have hcm : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith, hmπ⟩
  have hψ : ∀ ψ ∈ [[ω, (0 : ℝ)]], |ψ| ≤ |ω| ∧ |w.im + ψ| ≤ m := by
    intro ψ hψ
    rw [mem_uIcc] at hψ
    refine ⟨?_, ?_⟩
    · rcases hψ with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [abs_of_nonpos h', abs_of_nonpos (h.trans h')]; linarith
      · rw [abs_of_nonneg h, abs_of_nonneg (h.trans h')]; linarith
    · rw [abs_le]
      have ha := abs_le.1 (le_max_left |w.im| |w.im + ω|)
      have hb := abs_le.1 (le_max_right |w.im| |w.im + ω|)
      rcases hψ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> linarith
  have hre : ∀ ψ ∈ [[ω, (0 : ℝ)]], Real.exp w.re * Real.cos m ≤ (cexp w * cexp (ψ * I)).re := by
    intro ψ hψ'
    rw [← Complex.exp_add, Complex.exp_re]
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, mul_im, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.cos_abs (w.im + ψ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (hψ ψ hψ').2
  set n := ⌈|a.re - 1|⌉₊ with hn
  unfold rayInt
  refine integral_rotRay_eq (C := rayK ω a * 2 ^ n) (c := Real.exp w.re * Real.cos m) (p := n)
    (fun r ψ hr hψ' => differentiableAt_rayF a _
      (one_add_polar_mem_slitPlane (lt_of_le_of_lt (hψ ψ hψ').1 hω) hr.le)) (by positivity)
    fun r ψ hr hψ' => ?_
  refine (norm_rayF_le hω a _ (hψ ψ hψ').1 hr.le).trans ?_
  have hK := rayK_nonneg ω a hω
  have he : Real.exp (-(r * (cexp w * cexp (ψ * I)).re)) ≤
      Real.exp (-(Real.exp w.re * Real.cos m * r)) :=
    Real.exp_le_exp.2 (by nlinarith [hre ψ hψ'])
  have hp : (1 + r) ^ |a.re - 1| ≤ 2 ^ n * (1 + r ^ n) := by
    refine le_trans ?_ (one_add_pow_le_two_pow_mul n hr.le)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  calc _ ≤ Real.exp (-(Real.exp w.re * Real.cos m * r)) * (rayK ω a * (2 ^ n * (1 + r ^ n))) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left hp hK) (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

theorem rayInt_zero (a ζ : ℂ) : rayInt 0 a ζ = incGammaRayIntegral a ζ := by
  unfold rayInt incGammaRayIntegral
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [rotRay, rayF, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, one_mul]
  push_cast
  rfl

/-- **`Γ(a, e^w)` along a rotated ray**: for `|ω| < π` and `|ℑw + ω| < π/2`,
`Γ(a, e^w) = e^{aw} e^{−e^w} ∫ e^{−e^w t} (1 + t)^{a−1} dt` over the ray `ph t = ω`. -/
theorem incGammaUpperW_eq_rayInt {ω : ℝ} (hω : |ω| < π) (a : ℂ) {w : ℂ}
    (hw : |w.im + ω| < π / 2) :
    incGammaUpperW a w = cexp (a * w) * cexp (-cexp w) * rayInt ω a (cexp w) := by
  set S : Set ℂ := {w | |w.im + ω| < π / 2} with hS
  have hSo : IsOpen S :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.add continuous_const)) continuous_const
  have hSc : Convex ℝ S := by
    have : S = {w : ℂ | -(π / 2) - ω < w.im} ∩ {w : ℂ | w.im < π / 2 - ω} := by
      ext w
      simp only [hS, mem_ofPred_eq, mem_inter_iff, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hf : DifferentiableOn ℂ (incGammaUpperW a) S :=
    (differentiable_eiP (1 - a)).differentiableOn
  have hmaps : ∀ w ∈ S, cexp w ∈ {ζ : ℂ | 0 < (ζ * cexp (ω * I)).re} := by
    intro w hw
    show 0 < (cexp w * cexp (ω * I)).re
    rw [← Complex.exp_add, Complex.exp_re]
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, mul_im, add_zero]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hw).1, (abs_lt.1 hw).2⟩)
  have hg : DifferentiableOn ℂ
      (fun w => cexp (a * w) * cexp (-cexp w) * rayInt ω a (cexp w)) S := by
    refine (DifferentiableOn.mul (by fun_prop) (by fun_prop)).mul ?_
    exact (differentiableOn_rayInt hω a).comp Complex.differentiable_exp.differentiableOn hmaps
  -- the base point `w₀ = −(ω/2) i`
  set w₀ : ℂ := ((-(ω / 2) : ℝ) : ℂ) * I with hw₀
  have hw₀im : w₀.im = -(ω / 2) := by simp [hw₀]
  have hωh : |ω / 2| < π / 2 := by rw [abs_div, abs_two]; linarith
  have hw₀S : w₀ ∈ S := by
    show |w₀.im + ω| < π / 2
    rw [hw₀im, show -(ω / 2) + ω = ω / 2 by ring]; exact hωh
  have hnear : ∀ᶠ w in 𝓝 w₀, |w.im| < π / 2 ∧ |w.im + ω| < π / 2 := by
    have hc1 : ContinuousAt (fun w : ℂ => |w.im|) w₀ := by fun_prop
    have hc2 : ContinuousAt (fun w : ℂ => |w.im + ω|) w₀ := by fun_prop
    refine (hc1.eventually_lt continuousAt_const ?_).and (hc2.eventually_lt continuousAt_const ?_)
    · rw [hw₀im, abs_neg]; exact hωh
    · rw [hw₀im, show -(ω / 2) + ω = ω / 2 by ring]; exact hωh
  have heq : incGammaUpperW a =ᶠ[𝓝 w₀]
      fun w => cexp (a * w) * cexp (-cexp w) * rayInt ω a (cexp w) := by
    filter_upwards [hnear] with w ⟨h1, h2⟩
    have hre : 0 < (cexp w).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩)
    have hsl : cexp w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hre)
    have hlog : Complex.log (cexp w) = w :=
      Complex.log_exp (by linarith [(abs_lt.1 h1).1, Real.pi_pos])
        (by linarith [(abs_lt.1 h1).2, Real.pi_pos])
    have h3 := incGammaUpperW_log a hsl
    rw [hlog] at h3
    rw [h3, incGammaUpper_eq_ray a hre, rayInt_eq_zero hω a h1 h2, rayInt_zero,
      cpow_def_of_ne_zero (Complex.exp_ne_zero w), hlog, mul_comm w a]
  exact (hf.analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hSo)
    hSc.isPreconnected hw₀S heq hw

end Azurite.DLMF
