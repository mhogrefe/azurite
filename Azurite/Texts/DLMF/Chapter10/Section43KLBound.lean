/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43KJ
public import Azurite.Texts.DLMF.Chapter10.Section43
public import Azurite.Texts.DLMF.Chapter10.Section32ProdJ
public import Azurite.Texts.DLMF.Chapter10.Section34
public import Azurite.Texts.DLMF.Chapter5.Section4

@[expose] public section

/-!
# DLMF §10.43(v): the Kontorovich–Lebedev transform — bounds for `K_ν(ξ)/Γ(ν)`

`klK ν ξ = K_ν(ξ)/Γ(ν)` is entire in `ν`, and `klK (iy) x · klK (−iy) ξ = π⁻¹y sinh(πy)K_{iy}(x)K_{iy}(ξ)` is
the kernel of the inversion. The main result is `exists_norm_klK_le`:
`‖klK p ξ‖ ≤ C(1 + ξ)^{3/2}/ξ` for all `ξ > 0`, uniformly in the strip `0 ≤ ℜp ≤ 1`.

* For `y² ≥ 2ξ²`: `‖ξK_{1+iy}(ξ)‖² − ‖ξK_{iy}(ξ)‖²` decreases in `ξ` (`klE_antitone`) from `‖Γ(1+iy)‖²`, and
  `|y|‖K_{iy}(ξ)‖ ≤ ξ‖K_{1+iy}(ξ)‖`.
* For `y² < 2ξ²`: shift the path in 10.32.9 (`norm_besselK_rot_le`).
* Inside the strip: Phragmén–Lindelöf.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `K_ν(ξ)/Γ(ν)`. -/
noncomputable def klK (ν : ℂ) (ξ : ℝ) : ℂ := besselK ν ξ * (Gamma ν)⁻¹

theorem differentiable_klK {ξ : ℝ} (hξ : 0 < ξ) : Differentiable ℂ fun ν => klK ν ξ :=
  (besselK_entire_nu (ofReal_ne_zero.2 hξ.ne')).mul Complex.differentiable_one_div_Gamma

/-! ### Shifting the path -/

theorem one_add_sq_half_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have h1 := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring, Real.cosh_sq] at h1
  have h2 : |t / 2| ≤ |Real.sinh (t / 2)| := by
    rcases le_total 0 (t / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]; exact Real.self_le_sinh_iff.2 h
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h)]
      linarith [Real.sinh_le_self_iff.2 h]
  have h3 := sq_le_sq.2 h2
  nlinarith

/-- `‖K_ν(x)‖ ≤ e^{θℑν}K_{ℜν}(x cos θ)`, `|θ| < ½π`. -/
theorem norm_besselK_rot_le (ν : ℂ) {x θ : ℝ} (hx : 0 < x) (hθ : |θ| < π / 2) :
    ‖besselK ν x‖ ≤ Real.exp (ν.im * θ) * ‖besselK (ν.re : ℂ) ((x * Real.cos θ : ℝ) : ℂ)‖ := by
  have hπ := Real.pi_pos
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.1 hθ)
  have hxc : 0 < x * Real.cos θ := mul_pos hx hcos
  set r : ℝ → ℝ := fun t => ‖macK (x * Real.cos θ) (ν.re : ℂ) t‖ with hr
  have hri : Integrable r := (integrable_macK hxc (ν.re : ℂ)).norm
  have hrv : ∫ t, r t = 2 * ‖besselK (ν.re : ℂ) ((x * Real.cos θ : ℝ) : ℂ)‖ := by
    have h1 := integral_macK hxc (ν.re : ℂ)
    have h2 : ∀ t : ℝ, macK (x * Real.cos θ) (ν.re : ℂ) t = ((r t : ℝ) : ℂ) := fun t => by
      have e : macK (x * Real.cos θ) (ν.re : ℂ) t =
          ((Real.exp (-(x * Real.cos θ * Real.cosh t) - ν.re * t) : ℝ) : ℂ) := by
        rw [macK, ← ofReal_cosh]; push_cast; rfl
      simp only [hr]
      rw [e, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [h2] at h1
    rw [integral_complex_ofReal] at h1
    have h3 := congrArg norm h1
    rwa [norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), norm_mul,
      RCLike.norm_ofNat] at h3
  have hn : ∀ t : ℝ, ‖macK x ν (t + θ * I)‖ = Real.exp (ν.im * θ) * r t := fun t => by
    have h1 := norm_macK (x * Real.cos θ) (ν.re : ℂ) t 0
    rw [ofReal_zero, zero_mul, add_zero] at h1
    simp only [hr]
    rw [h1, norm_macK, ← Real.exp_add, Real.cos_zero, ofReal_re, ofReal_im]
    congr 1; ring
  -- the shifted segment
  have hseg : ∀ B : ℝ, 0 ≤ B → ‖∫ b in (0 : ℝ)..B, macK x ν (B + θ * I - 2 * b)‖ ≤
      Real.exp (ν.im * θ) * ‖besselK (ν.re : ℂ) ((x * Real.cos θ : ℝ) : ℂ)‖ := fun B hB => by
    have h1 := intervalIntegral.integral_comp_sub_mul (a := (0 : ℝ)) (b := B) r
      (two_ne_zero (α := ℝ)) B
    have hr0 : ∀ t, 0 ≤ r t := fun t => norm_nonneg _
    calc _ ≤ ∫ b in (0 : ℝ)..B, ‖macK x ν (B + θ * I - 2 * b)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hB
      _ = Real.exp (ν.im * θ) * ∫ b in (0 : ℝ)..B, r (B - 2 * b) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun b _ => ?_
          rw [← hn]; congr 2; push_cast; ring
      _ ≤ Real.exp (ν.im * θ) * (2⁻¹ * ∫ t, r t) := by
          rw [h1, smul_eq_mul, mul_zero, sub_zero, intervalIntegral.integral_of_le (by linarith)]
          have h2 : ∫ t in Ioc (B - 2 * B) B, r t ≤ ∫ t, r t :=
            setIntegral_le_integral hri (Eventually.of_forall hr0)
          gcongr
      _ = _ := by rw [hrv]; ring
  -- the tails
  have htail : ∀ μ : ℂ, ∀ φ : ℝ, |φ| < π / 2 → Tendsto (fun B : ℝ => macKQ x μ B φ) atTop (𝓝 0) :=
    fun μ φ hφ => by
      have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.1 hφ)
      obtain ⟨C, hC0, hC⟩ := norm_macKQ_le hx μ
      have hlim : Tendsto (fun B : ℝ => C * Real.exp (|μ.re| * B - x * Real.cos φ * Real.cosh B)) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun B : ℝ => |μ.re| * B - x * Real.cos φ * Real.cosh B) atTop atBot := by
          set q := x * Real.cos φ with hq
          have hq0 : 0 < q := mul_pos hx hc
          have h2 : Tendsto (fun B : ℝ => q * B) atTop atTop := tendsto_id.const_mul_atTop hq0
          have h3 : Tendsto (fun B : ℝ => B * (|μ.re| - q / 2 * B)) atTop atBot := by
            refine tendsto_id.atTop_mul_atBot₀ ?_
            have h5 : Tendsto (fun B : ℝ => q / 2 * B) atTop atTop :=
              tendsto_id.const_mul_atTop (by positivity)
            have h6 : Tendsto (fun B : ℝ => |μ.re| + -(q / 2 * B)) atTop atBot :=
              tendsto_atBot_add_const_left atTop |μ.re| (tendsto_neg_atTop_atBot.comp h5)
            exact h6.congr fun B => by ring
          refine tendsto_atBot_mono' _ ?_ h3
          filter_upwards [eventually_ge_atTop 0] with B hB
          have h4 : 1 + B ^ 2 / 2 ≤ Real.cosh B := one_add_sq_half_le_cosh B
          nlinarith
        have := (Real.tendsto_exp_atBot.comp h1).const_mul C
        rwa [mul_zero] at this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with B hB
      have h1 := hC B φ (by linarith) (Or.inl hB)
      rw [abs_of_nonneg hB, mul_comm (Real.exp _), ← le_div_iff₀ (Real.exp_pos _), mul_div_assoc,
        ← Real.exp_sub] at h1
      refine h1.trans (le_of_eq ?_)
      congr 2; ring
  have hlim : Tendsto (fun B : ℝ => ∫ b in (0 : ℝ)..B, macK x ν (B + θ * I - 2 * b)) atTop
      (𝓝 (1 / 2 * (2 * besselK ν x - 0 - 0))) := by
    simp only [integral_macK_seg hx]
    refine ((tendsto_const_nhds.sub (htail ν θ hθ)).sub ?_).const_mul _
    refine (htail (-ν) (-θ) (by rwa [abs_neg])).congr fun B => ?_
    rw [macKR_eq]; congr 1; ring
  rw [sub_zero, sub_zero, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul] at hlim
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_ge_atTop 0] with B hB using hseg B hB

/-! ### `K₀` and `K₁` -/

/-- `K₀(z) ≤ (π/(2z))^{1/2}`. -/
theorem norm_besselK_zero_le {z : ℝ} (hz : 0 < z) : ‖besselK 0 z‖ ≤ √(π / (2 * z)) := by
  have h := integral_macK hz 0
  have hg : Integrable fun t : ℝ => Real.exp (-(z / 2) * t ^ 2) := integrable_exp_neg_mul_sq (half_pos hz)
  have hb : ‖∫ t : ℝ, macK z 0 t‖ ≤ ∫ t : ℝ, Real.exp (-(z / 2) * t ^ 2) := by
    refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun t => ?_)
    have h1 := norm_macK z 0 t 0
    rw [ofReal_zero, zero_mul, add_zero] at h1
    rw [h1, Real.cos_zero]
    refine Real.exp_le_exp.2 ?_
    have h4 : 1 + t ^ 2 / 2 ≤ Real.cosh t := one_add_sq_half_le_cosh t
    simp only [zero_re, zero_im]
    nlinarith
  rw [h, norm_mul, RCLike.norm_ofNat, integral_gaussian] at hb
  have e : √(π / (z / 2)) = 2 * √(π / (2 * z)) := by
    rw [show π / (z / 2) = 2 ^ 2 * (π / (2 * z)) by field_simp,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e] at hb; linarith

/-- `K_{ν+1}′ = −K_ν − ((ν+1)/z)K_{ν+1}` for the scaled function `ξK_{ν+1}(ξ)`. -/
theorem hasDerivAt_mul_besselK_succ (ν : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun ξ : ℝ => (ξ : ℂ) * besselK (ν + 1) ξ) (-(ξ * besselK ν ξ) - ν * besselK (ν + 1) ξ) ξ ∧
    HasDerivAt (fun ξ : ℝ => (ξ : ℂ) * besselK ν ξ)
      (besselK ν ξ + ν * besselK ν ξ - ξ * besselK (ν + 1) ξ) ξ := by
  have hz : 0 < (ξ : ℂ).re := by simpa using hξ
  have hξc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ.ne'
  have h1 := (hasDerivAt_besselK (ν + 1) hz).comp_ofReal
  have h2 := (hasDerivAt_besselK ν hz).comp_ofReal
  have r1 := besselK_rec (ν + 1) hξc
  have r2 := besselK_rec ν hξc
  rw [show ν + 1 - 1 = ν by ring] at h1 r1
  have hid : HasDerivAt (fun ξ : ℝ => (ξ : ℂ)) 1 ξ := ofRealCLM.hasDerivAt
  constructor
  · refine (hid.mul h1).congr_deriv ?_
    have e : besselK (ν + 1 + 1) ξ = besselK ν ξ + 2 * (ν + 1) / ξ * besselK (ν + 1) ξ := by
      linear_combination -r1
    rw [e]; field_simp; ring
  · refine (hid.mul h2).congr_deriv ?_
    have e : besselK (ν - 1) ξ = besselK (ν + 1) ξ - 2 * ν / ξ * besselK ν ξ := by
      linear_combination r2
    rw [e]; field_simp; ring

/-- `K₁(z) ≤ 1/z`. -/
theorem norm_besselK_one_le {z : ℝ} (hz : 0 < z) : ‖besselK 1 z‖ ≤ 1 / z := by
  have h0 : ∀ t : ℝ, 0 < t → (0 : ℝ) < besselKr 0 t := fun t ht => besselKr_pos 0 ht
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => t * besselKr 1 t) (-(t * besselKr 0 t)) t :=
    fun t ht => by
      have h := (hasDerivAt_mul_besselK_succ 0 ht).1
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
      have e : (Complex.reCLM ∘ fun ξ : ℝ => (ξ : ℂ) * besselK (0 + 1) ξ) = fun t : ℝ => t * besselKr 1 t := by
        funext s
        simp only [Function.comp_apply, reCLM_apply, zero_add, re_ofReal_mul, besselKr, ofReal_one]
      rw [e] at h2
      refine h2.congr_deriv ?_
      simp only [reCLM_apply, zero_mul, sub_zero, neg_re, re_ofReal_mul, besselKr, ofReal_zero]
  have hanti : AntitoneOn (fun t : ℝ => t * besselKr 1 t) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' : (0 : ℝ) < t := interior_subset ht
    rw [(hd t ht').deriv]
    have := h0 t ht'
    nlinarith [mul_pos ht' this]
  have hlim := (tendsto_cpow_mul_besselK_zero (ν := 1) (by simp)).norm
  rw [sub_self, cpow_zero, one_mul, Complex.Gamma_one, norm_one] at hlim
  have hle : z * besselKr 1 z ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hz] with t ht
    refine (hanti ht.1 hz ht.2.le).trans ?_
    rw [cpow_one, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    refine mul_le_mul_of_nonneg_left ?_ ht.1.le
    rw [besselKr, ofReal_one]; exact re_le_norm _
  have hv : ‖besselK 1 z‖ = besselKr 1 z := by
    have h1 := besselKr_eq 1 hz
    rw [ofReal_one] at h1
    rw [← h1, norm_real, Real.norm_of_nonneg (besselKr_pos 1 hz).le]
  rw [hv, le_div_iff₀ hz]; linarith

/-! ### The energy -/

/-- `|y|‖K_{iy}(ξ)‖ ≤ ξ‖K_{1+iy}(ξ)‖`. -/
theorem abs_mul_norm_besselK_I_le (y : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    |y| * ‖besselK (I * y) ξ‖ ≤ ξ * ‖besselK (I * y + 1) ξ‖ := by
  have hz : 0 < (ξ : ℂ).re := by simpa using hξ
  have hξc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ.ne'
  have harg : (ξ : ℂ).arg ≠ π := by rw [arg_ofReal_of_nonneg hξ.le]; exact Real.pi_pos.ne
  have h1 := (dlmf_10_34_7_complex (I * y + 1) harg hξc).2
  rw [conj_ofReal] at h1
  have e1 : conj (I * (y : ℂ) + 1) = -(I * y - 1) := by
    simp only [map_add, map_mul, conj_I, conj_ofReal, map_one]; ring
  rw [e1, besselK_neg _ hz] at h1
  have h2 := besselK_rec (I * y) hξc
  have h3 : ‖besselK (I * y - 1) ξ‖ = ‖besselK (I * y + 1) ξ‖ := by rw [h1, norm_conj]
  have h4 : 2 * (|y| / ξ * ‖besselK (I * y) ξ‖) ≤ 2 * ‖besselK (I * y + 1) ξ‖ := by
    have h5 := norm_sub_le (besselK (I * y - 1) ξ) (besselK (I * y + 1) ξ)
    rw [h2, h3, norm_neg, norm_mul, norm_div, norm_mul, norm_mul, norm_I, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hξ.le, RCLike.norm_ofNat] at h5
    calc _ = 2 * (1 * |y|) / ξ * ‖besselK (I * y) ξ‖ := by ring
      _ ≤ _ := by linarith
  have h6 : |y| / ξ * ‖besselK (I * y) ξ‖ ≤ ‖besselK (I * y + 1) ξ‖ := by linarith
  calc _ = ξ * (|y| / ξ * ‖besselK (I * y) ξ‖) := by field_simp
    _ ≤ _ := by gcongr

/-- `‖ξK_{1+iy}(ξ)‖² − ‖ξK_{iy}(ξ)‖²`. -/
noncomputable def klE (y ξ : ℝ) : ℝ :=
  ‖(ξ : ℂ) * besselK (I * y + 1) ξ‖ ^ 2 - ‖(ξ : ℂ) * besselK (I * y) ξ‖ ^ 2

theorem hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have h1 := h.norm_sq
  refine h1.congr_deriv ?_
  rw [Complex.inner, mul_comm f']

theorem hasDerivAt_klE (y : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (klE y) (-(2 * ξ * ‖besselK (I * y) ξ‖ ^ 2)) ξ := by
  obtain ⟨d1, d2⟩ := hasDerivAt_mul_besselK_succ (I * y) hξ
  refine ((hasDerivAt_norm_sq d1).sub (hasDerivAt_norm_sq d2)).congr_deriv ?_
  set a := besselK (I * y) ξ
  set b := besselK (I * y + 1) ξ
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [map_mul, conj_ofReal, mul_re, sub_re, neg_re, add_re, mul_im, sub_im, neg_im, add_im, ofReal_re,
    ofReal_im, I_re, I_im, conj_re, conj_im]
  ring

theorem klE_antitone (y : ℝ) : AntitoneOn (klE y) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_klE y ht).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_klE y (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  have ht' : (0 : ℝ) < t := interior_subset ht
  rw [(hasDerivAt_klE y ht').deriv, neg_nonpos]
  positivity

theorem tendsto_klE (y : ℝ) : Tendsto (klE y) (𝓝[>] 0) (𝓝 (‖Gamma (I * y + 1)‖ ^ 2)) := by
  have hre : (I * (y : ℂ)).re = 0 := by simp
  have h1 := (tendsto_cpow_mul_besselK_zero (ν := I * y + 1) (by rw [add_re, hre]; simp)).norm
  have h2 := (tendsto_cpow_succ_mul_besselK_zero (ν := I * y) (by rw [hre]; norm_num)).norm
  have h3 := (h1.pow 2).sub (h2.pow 2)
  have e : ‖(2 : ℂ) ^ (I * (y : ℂ) + 1 - 1)‖ = 1 := by
    rw [add_sub_cancel_right, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_ofReal_pos two_pos, hre,
      Real.rpow_zero]
  rw [norm_mul, e, one_mul, norm_zero, zero_pow two_ne_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hn : ‖(t : ℂ) ^ (I * (y : ℂ) + 1)‖ = ‖(t : ℂ)‖ := by
    rw [norm_cpow_ofReal_pos ht0, add_re, hre, one_re, zero_add, Real.rpow_one, norm_real,
      Real.norm_of_nonneg ht0.le]
  rw [klE, norm_mul, norm_mul, norm_mul, norm_mul, hn]

theorem klE_le (y : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : klE y ξ ≤ ‖Gamma (I * y + 1)‖ ^ 2 := by
  refine ge_of_tendsto (tendsto_klE y) ?_
  filter_upwards [Ioo_mem_nhdsGT hξ] with t ht using klE_antitone y ht.1 hξ ht.2.le

/-! ### The lines `ℜp = 0` and `ℜp = 1` -/

/-- `(1 + ξ)^{3/2}/ξ`. -/
noncomputable def klW (ξ : ℝ) : ℝ := (1 + ξ) * √(1 + ξ) / ξ

theorem klW_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < klW ξ := by unfold klW; positivity

theorem sqrt_le_klW {ξ : ℝ} (hξ : 0 < ξ) : √(1 + ξ) ≤ klW ξ := by
  rw [klW, le_div_iff₀ hξ]
  nlinarith [Real.sqrt_nonneg (1 + ξ)]

theorem one_add_div_le_klW {ξ : ℝ} (hξ : 0 < ξ) : (1 + ξ) / ξ ≤ klW ξ := by
  have h : 1 ≤ √(1 + ξ) := by rw [Real.one_le_sqrt]; linarith
  rw [klW]
  gcongr
  nlinarith

theorem norm_inv_Gamma_I {y : ℝ} (hy : y ≠ 0) :
    ‖(Gamma (I * y))⁻¹‖ ≤ √|y| * Real.exp (π / 2 * |y|) := by
  have hπ := Real.pi_pos
  have h1 := congrArg norm (Gamma_I_mul_Gamma_neg_I_mul hy)
  have h2 : Gamma (-(I * (y : ℂ))) = conj (Gamma (I * y)) := by
    rw [← Gamma_conj]; congr 1; simp
  rw [h2, norm_mul, norm_conj, norm_real] at h1
  have hs : 0 < y * Real.sinh (π * y) := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact mul_pos_of_neg_of_neg h (Real.sinh_neg_iff.2 (by nlinarith))
    · exact mul_pos h (Real.sinh_pos_iff.2 (by positivity))
  rw [Real.norm_of_nonneg (by positivity)] at h1
  have h3 : y * Real.sinh (π * y) = |y| * Real.sinh (π * |y|) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [mul_neg π, Real.sinh_neg]; ring
  have h4 : Real.sinh (π * |y|) ≤ Real.exp (π * |y|) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (π * |y|), Real.exp_pos (-(π * |y|))]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_inv, inv_pow, sq ‖Gamma (I * y)‖, h1, inv_div, mul_pow, Real.sq_sqrt (abs_nonneg _), h3,
    ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (π / 2 * |y|) = π * |y| by push_cast; ring,
    div_le_iff₀ hπ]
  have h5 : |y| * Real.sinh (π * |y|) ≤ |y| * Real.exp (π * |y|) := by gcongr
  have h6 : 0 ≤ |y| * Real.exp (π * |y|) := by positivity
  nlinarith [Real.pi_gt_three]

theorem norm_inv_Gamma_one_add_I (y : ℝ) : ‖(Gamma (I * y + 1))⁻¹‖ ≤ Real.exp (π / 2 * |y|) := by
  by_cases hy : y = 0
  · subst hy; simp
  have hπ := Real.pi_pos
  have hy' : 0 < |y| := abs_pos.2 hy
  have hI : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hy)
  have h1 := congrArg norm (Gamma_I_mul_Gamma_neg_I_mul hy)
  have h2 : Gamma (-(I * (y : ℂ))) = conj (Gamma (I * y)) := by
    rw [← Gamma_conj]; congr 1; simp
  rw [h2, norm_mul, norm_conj, norm_real] at h1
  have h3 : y * Real.sinh (π * y) = |y| * Real.sinh (π * |y|) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [mul_neg π, Real.sinh_neg]; ring
  have hu : 0 < π * |y| := by positivity
  have hs := Real.sinh_pos_iff.2 hu
  rw [h3, Real.norm_of_nonneg (by positivity)] at h1
  have h4 : Real.sinh (π * |y|) ≤ π * |y| * Real.exp (π * |y|) := by
    have h5 := Real.add_one_le_exp (-(2 * (π * |y|)))
    have h6 : Real.exp (-(π * |y|)) = Real.exp (π * |y|) * Real.exp (-(2 * (π * |y|))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq, h6]
    nlinarith [Real.exp_pos (π * |y|)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Gamma_add_one _ hI, norm_inv, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    inv_pow, mul_pow, sq ‖Gamma (I * y)‖, h1, ← Real.exp_natCast_mul,
    show ((2 : ℕ) : ℝ) * (π / 2 * |y|) = π * |y| by push_cast; ring]
  have e : (|y| ^ 2 * (π / (|y| * Real.sinh (π * |y|))))⁻¹ = Real.sinh (π * |y|) / (π * |y|) := by
    field_simp
  rw [e, div_le_iff₀ hu]; linarith

/-- The rotated bound for `y² ≤ 2ξ²`: `δ = 1/(1 + |y|)`. -/
theorem exists_kl_rot {σ y ξ : ℝ} (hξ : 0 < ξ) : ∃ z : ℝ, 0 < z ∧ 2 * ξ / (π * (1 + |y|)) ≤ z ∧
    ‖besselK (I * y + σ) ξ‖ ≤ Real.exp 1 * Real.exp (-(π / 2 * |y|)) * ‖besselK (σ : ℂ) (z : ℂ)‖ := by
  have hπ := Real.pi_gt_three
  have hy := abs_nonneg y
  set δ := 1 / (1 + |y|) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hsin : 2 / π * δ ≤ Real.sin δ := Real.mul_le_sin hδ0.le (by linarith)
  have hsin0 : 0 < Real.sin δ := lt_of_lt_of_le (by positivity) hsin
  have him : (I * (y : ℂ) + σ).im = y := by simp
  have hre : (I * (y : ℂ) + σ).re = σ := by simp
  have hyd : |y| * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ : ∃ θ : ℝ, |θ| < π / 2 ∧ Real.cos θ = Real.sin δ ∧
      y * θ = -(|y| * (π / 2 - δ)) := by
    rcases le_total 0 y with h | h
    · exact ⟨-(π / 2 - δ), by rw [abs_neg, abs_of_pos (by linarith)]; linarith,
        by rw [Real.cos_neg, Real.cos_pi_div_two_sub], by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨π / 2 - δ, by rw [abs_of_pos (by linarith)]; linarith, Real.cos_pi_div_two_sub δ,
        by rw [abs_of_nonpos h]; ring⟩
  refine ⟨ξ * Real.sin δ, by positivity, ?_, ?_⟩
  · calc 2 * ξ / (π * (1 + |y|)) = ξ * (2 / π * δ) := by rw [hδ]; field_simp
      _ ≤ _ := by gcongr
  · have h := norm_besselK_rot_le (I * y + σ) hξ hθ1
    rw [him, hre, hθ2, hθ3] at h
    refine h.trans ?_
    gcongr
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

theorem norm_klK_line_le (y : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ‖klK (I * y) ξ‖ ≤ Real.exp 1 * π * √(1 + ξ) ∧ ‖klK (I * y + 1) ξ‖ ≤ Real.exp 1 * π * klW ξ := by
  have hπ := Real.pi_gt_three
  have hy := abs_nonneg y
  have hW := klW_pos hξ
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have heπ : 3 ≤ Real.exp 1 * π := by nlinarith
  have hE : Real.exp (-(π / 2 * |y|)) * Real.exp (π / 2 * |y|) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rcases le_or_gt (2 * ξ ^ 2) (y ^ 2) with h | h
  · -- the energy bound
    have hy0 : y ≠ 0 := by rintro rfl; nlinarith [sq_pos_of_pos hξ]
    have hy' : 0 < |y| := abs_pos.2 hy0
    have h1 := klE_le y hξ
    have h2 := abs_mul_norm_besselK_I_le y hξ
    rw [klE, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hξ.le] at h1
    set a := ‖besselK (I * y) ξ‖ with ha
    set b := ‖besselK (I * y + 1) ξ‖ with hb
    set Γ := ‖Gamma (I * y + 1)‖ with hΓ
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hI : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hy0)
    have hΓ0 : 0 < Γ := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
    have h3 : (|y| * a) ^ 2 ≤ (ξ * b) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : 2 * (ξ * a) ^ 2 ≤ (|y| * a) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; nlinarith [sq_nonneg a]
    have h5 : (ξ * b) ^ 2 ≤ (2 * Γ) ^ 2 := by nlinarith [sq_nonneg Γ]
    have h6 : ξ * b ≤ 2 * Γ := le_of_sq_le_sq h5 (by positivity)
    constructor
    · have e : ‖klK (I * y) ξ‖ = |y| * a / Γ := by
        rw [klK, norm_mul, norm_inv, hΓ, Gamma_add_one _ hI, norm_mul, norm_mul, norm_I, one_mul, norm_real,
          Real.norm_eq_abs, ← ha]
        have := norm_pos_iff.2 (Gamma_ne_zero (s := I * y) fun m hm => by
          have := congrArg im hm; simp at this; exact hy0 this)
        field_simp
      have h7 : |y| * a / Γ ≤ 2 := by rw [div_le_iff₀ hΓ0]; linarith
      have h8 : 1 ≤ √(1 + ξ) := by rw [Real.one_le_sqrt]; linarith
      rw [e]; nlinarith
    · have e : ‖klK (I * y + 1) ξ‖ = ξ * b / Γ / ξ := by
        rw [klK, norm_mul, norm_inv, ← hΓ, ← hb]; field_simp
      have h7 : ξ * b / Γ ≤ 2 := by rw [div_le_iff₀ hΓ0]; linarith
      have h8 : 1 / ξ ≤ klW ξ := le_trans (by gcongr; linarith) (one_add_div_le_klW hξ)
      rw [e]
      calc _ ≤ 2 / ξ := by gcongr
        _ = 2 * (1 / ξ) := by ring
        _ ≤ Real.exp 1 * π * klW ξ := mul_le_mul (by linarith) h8 (by positivity) (by positivity)
  · -- the rotated path
    have hyξ : |y| ≤ 2 * ξ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq_abs]; nlinarith [sq_pos_of_pos hξ]
    constructor
    · by_cases hy0 : y = 0
      · subst hy0
        have : klK (I * ((0 : ℝ) : ℂ)) ξ = 0 := by simp [klK]
        rw [this, norm_zero]; positivity
      obtain ⟨z, hz0, hz1, hz2⟩ := exists_kl_rot (σ := 0) (y := y) hξ
      rw [ofReal_zero, add_zero] at hz2
      have hK := norm_besselK_zero_le hz0
      have hG := norm_inv_Gamma_I hy0
      have hs : √|y| * √(π / (2 * z)) ≤ π * √(1 + ξ) := by
        rw [← Real.sqrt_mul hy, show π * √(1 + ξ) = √(π ^ 2 * (1 + ξ)) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
        refine Real.sqrt_le_sqrt ?_
        have h7 : π / (2 * z) ≤ π ^ 2 * (1 + |y|) / (4 * ξ) := by
          rw [div_le_iff₀ (by positivity)] at hz1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc |y| * (π / (2 * z)) ≤ 2 * ξ * (π ^ 2 * (1 + 2 * ξ) / (4 * ξ)) := by
              refine mul_le_mul hyξ (h7.trans ?_) (by positivity) (by positivity)
              gcongr
          _ = π ^ 2 * (1 / 2 + ξ) := by field_simp; ring
          _ ≤ _ := by gcongr; norm_num
      rw [klK, norm_mul]
      calc _ ≤ (Real.exp 1 * Real.exp (-(π / 2 * |y|)) * √(π / (2 * z))) *
            (√|y| * Real.exp (π / 2 * |y|)) := by
            refine mul_le_mul (hz2.trans ?_) hG (norm_nonneg _) (by positivity)
            gcongr
        _ = Real.exp 1 * (√|y| * √(π / (2 * z))) * (Real.exp (-(π / 2 * |y|)) * Real.exp (π / 2 * |y|)) := by
            ring
        _ ≤ Real.exp 1 * (π * √(1 + ξ)) * 1 := by rw [hE]; gcongr
        _ = _ := by ring
    · obtain ⟨z, hz0, hz1, hz2⟩ := exists_kl_rot (σ := 1) (y := y) hξ
      rw [ofReal_one] at hz2
      have hK := norm_besselK_one_le hz0
      have hG := norm_inv_Gamma_one_add_I y
      have h7 : 1 / z ≤ π * ((1 + ξ) / ξ) := by
        rw [div_le_iff₀ (by positivity)] at hz1
        rw [← mul_div_assoc, div_le_div_iff₀ hz0 hξ]
        nlinarith [mul_pos hz0 Real.pi_pos, mul_le_mul_of_nonneg_left hyξ (mul_pos hz0 Real.pi_pos).le]
      rw [klK, norm_mul]
      calc _ ≤ (Real.exp 1 * Real.exp (-(π / 2 * |y|)) * (1 / z)) * Real.exp (π / 2 * |y|) := by
            refine mul_le_mul (hz2.trans ?_) hG (norm_nonneg _) (by positivity)
            gcongr
        _ = Real.exp 1 * (1 / z) * (Real.exp (-(π / 2 * |y|)) * Real.exp (π / 2 * |y|)) := by ring
        _ ≤ Real.exp 1 * (π * ((1 + ξ) / ξ)) * 1 := by rw [hE]; gcongr
        _ ≤ _ := by
            have := one_add_div_le_klW hξ
            rw [mul_one, ← mul_assoc]; gcongr

/-! ### The strip -/

theorem norm_inv_Gamma_strip_le {p : ℂ} (h0 : 0 ≤ p.re) (h1 : p.re ≤ 1) (hi : 1 ≤ |p.im|) :
    ‖(Gamma p)⁻¹‖ ≤ Real.exp (π * |p.im|) := by
  have hπ := Real.pi_pos
  have hp1 : 1 - p ≠ 0 := fun e => by
    have := congrArg im e; simp at this; rw [this] at hi; norm_num at hi
  have hs : Complex.sin (π * p) ≠ 0 := by
    rw [mul_comm, sin_mul_pi_ne_zero_iff]
    intro n e; rw [e, intCast_im, abs_zero] at hi; norm_num at hi
  have hr := Complex.Gamma_mul_Gamma_one_sub p
  have h2 := Gamma_add_one (1 - p) hp1
  have e : (Gamma p)⁻¹ = Gamma (1 - p + 1) * Complex.sin (π * p) / (π * (1 - p)) := by
    have hg : Gamma p ≠ 0 := by
      intro e; rw [e, zero_mul] at hr
      exact div_ne_zero (ofReal_ne_zero.2 hπ.ne') hs hr.symm
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    rw [h2]
    rw [eq_div_iff hs] at hr
    rw [mul_comm (π : ℂ) p] at hr ⊢
    field_simp
    linear_combination -hr
  have hG : ‖Gamma (1 - p + 1)‖ ≤ 1 := by
    have hre : (1 - p + 1).re = 2 - p.re := by simp; ring
    refine (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans ?_
    rw [hre]
    have := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      h0 (show 0 ≤ 1 - p.re by linarith) (by ring)
    simp only [smul_eq_mul, mul_one, Real.Gamma_one, Real.Gamma_two] at this
    calc _ = Real.Gamma (p.re + (1 - p.re) * 2) := by congr 1; ring
      _ ≤ _ := this
      _ = 1 := by ring
  have hS : ‖Complex.sin (π * p)‖ ≤ Real.exp (π * |p.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans (le_of_eq ?_)
    rw [im_ofReal_mul, abs_mul, abs_of_pos hπ]
  have hd : 1 ≤ ‖(π : ℂ) * (1 - p)‖ := by
    have h3 : 1 ≤ ‖1 - p‖ := hi.trans (by
      have := abs_im_le_norm (1 - p); simpa using this)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hπ.le]
    nlinarith [Real.pi_gt_three]
  rw [e, norm_div, norm_mul, div_le_iff₀ (by linarith)]
  have := Real.exp_pos (π * |p.im|)
  calc _ ≤ 1 * Real.exp (π * |p.im|) := by gcongr
    _ ≤ _ := by nlinarith

/-- **The uniform bound**: `‖K_p(ξ)/Γ(p)‖ ≤ C(1 + ξ)^{3/2}/ξ` for `0 ≤ ℜp ≤ 1`, `ξ > 0`. -/
theorem exists_norm_klK_le : ∃ C : ℝ, 0 < C ∧ ∀ p : ℂ, 0 ≤ p.re → p.re ≤ 1 → ∀ ξ : ℝ, 0 < ξ →
    ‖klK p ξ‖ ≤ C * klW ξ := by
  refine ⟨Real.exp 1 * π, by positivity, fun p h0 h1 ξ hξ => ?_⟩
  have hline : ∀ z : ℂ, z = I * (z.im : ℂ) + (z.re : ℂ) := fun z => by
    conv_lhs => rw [← re_add_im z]
    ring
  refine PhragmenLindelof.vertical_strip (a := 0) (b := 1) (f := fun p => klK p ξ)
    (differentiable_klK hξ).diffContOnCl ?_ (fun z hz => ?_) (fun z hz => ?_) h0 h1
  · -- growth
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun s : ℝ => besselK (s : ℂ) ξ)
      ((besselK_entire_nu (ofReal_ne_zero.2 hξ.ne')).continuous.comp continuous_ofReal).continuousOn
    refine ⟨1, by rw [sub_zero, div_one]; linarith [Real.pi_gt_three], π, ?_⟩
    refine Asymptotics.IsBigO.of_bound (max M 0) ?_
    have hev : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo 0 1), 1 ≤ |z.im| ∧ z.re ∈ Ioo (0 : ℝ) 1 :=
      (eventually_inf_principal.2 (((eventually_ge_atTop (1 : ℝ)).comap (_root_.abs ∘ im)).mono
        fun z hz hz2 => ⟨hz, hz2⟩))
    filter_upwards [hev] with z hz
    have k1 : ‖besselK z ξ‖ ≤ max M 0 := by
      refine (norm_besselK_le z hξ (by rw [ofReal_re])).trans ?_
      exact (hM z.re ⟨hz.2.1.le, hz.2.2.le⟩).trans (le_max_left _ _)
    rw [klK, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul k1 ((norm_inv_Gamma_strip_le hz.2.1.le hz.2.2.le hz.1).trans
      (Real.exp_le_exp.2 ?_)) (norm_nonneg _) (le_max_right _ _)
    have := Real.add_one_le_exp |z.im|
    rw [one_mul]
    nlinarith [Real.pi_pos]
  · have h := (norm_klK_line_le z.im hξ).1
    have e := hline z
    rw [hz, ofReal_zero, add_zero] at e
    rw [← e] at h
    refine h.trans ?_
    have := sqrt_le_klW hξ
    gcongr
  · have h := (norm_klK_line_le z.im hξ).2
    have e := hline z
    rw [hz, ofReal_one] at e
    rw [← e] at h; exact h

end Azurite.DLMF
