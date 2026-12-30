/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section6

@[expose] public section

/-!
# DLMF §7.7(i) Integral Representations: Error Functions and Dawson's Integral

7.7.1 and 7.7.5–7.7.9 (7.7.2–7.7.4 are in `Section7Analytic.lean`).

Tools: the error function along a rotated ray, `∫_0^∞ e^{−(ζ+αs)²} α ds = (√π/2) erfc ζ` for
`|ℑα| < ℜα` (`integral_exp_neg_add_mul_sq`, from `tendsto_erfPrim_sector`), and the principal
square root `a^{1/2}` for `ℜa > 0` (`cpow_half_props`, `cpow_half_eq_of_sq`).

* 7.7.1: differentiate `e^{−λ²z²} ∫_0^∞ e^{−λ²z²t²}/(t²+1) dt + √π ∫_0^{λz} e^{−u²} du` in `λ`
  (it is constant), first for `|ℑz| < ℜz`, then on the closed sector by continuity.
* 7.7.5: the same with `∫_0^1 e^{−λ²b²(1+t²)}/(1+t²) dt + (π/4) erf(λb)²`, for any `b` with
  `b² = a` (no condition on `a` is needed).
* 7.7.6: complete the square; 7.7.7: both sides have derivative `−e^{−a²x²−b²/x²}` and vanish at
  `∞`; 7.7.8: `x → 0+` in 7.7.7; 7.7.9: a primitive.
-/

open Complex Filter Topology Set MeasureTheory Bornology
open scoped Real Interval

namespace Azurite.DLMF

/-! ### Sectors -/

/-- `|sin θ| < cos θ` for `|θ| < π/4`. -/
theorem abs_sin_lt_cos {θ : ℝ} (h : |θ| < π / 4) : |Real.sin θ| < Real.cos θ := by
  have key : ∀ φ : ℝ, 0 ≤ φ → φ < π / 4 → |Real.sin φ| < Real.cos φ := by
    intro φ h0 h1
    have hpi := Real.pi_pos
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)),
      ← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rcases le_total 0 θ with h0 | h0
  · exact key θ h0 (lt_of_abs_lt h)
  · have := key (-θ) (by linarith) (by rw [abs_of_nonpos h0] at h; linarith)
    rwa [Real.sin_neg, abs_neg, Real.cos_neg] at this

/-- `|ph z| < π/4` gives `|ℑz| < ℜz` (`z ≠ 0`). -/
theorem abs_im_lt_re_of_abs_arg_lt {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 4) :
    |z.im| < z.re := by
  rw [← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg, abs_mul, abs_norm]
  exact mul_lt_mul_of_pos_left (abs_sin_lt_cos h) (norm_pos_iff.2 hz)

/-- `|ph z| ≤ π/4` gives `|ℑz| ≤ ℜz`. -/
theorem abs_im_le_re_of_abs_arg_le {z : ℂ} (h : |arg z| ≤ π / 4) : |z.im| ≤ z.re := by
  rw [← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg, abs_mul, abs_norm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases h.lt_or_eq with h | h
  · exact (abs_sin_lt_cos h).le
  · have h2 : (0 : ℝ) ≤ √2 / 2 := by positivity
    rcases abs_eq (by positivity) |>.1 h with h | h
    · rw [h, Real.sin_pi_div_four, Real.cos_pi_div_four, abs_of_nonneg h2]
    · rw [h, Real.sin_neg, Real.cos_neg, abs_neg, Real.sin_pi_div_four, Real.cos_pi_div_four,
        abs_of_nonneg h2]

/-- `|ℑα| < ℜα` gives `|ph α| < π/4`. -/
theorem abs_arg_lt_pi_div_four {α : ℂ} (h : |α.im| < α.re) : |arg α| < π / 4 := by
  have hre : 0 < α.re := lt_of_le_of_lt (abs_nonneg _) h
  have hn : 0 < ‖α‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hre
  have hsq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him2 : α.im ^ 2 < α.re ^ 2 := sq_lt_sq' (neg_lt_of_abs_lt h) (lt_of_abs_lt h)
  have hy2 : (α.im / ‖α‖) ^ 2 < (√2 / 2) ^ 2 := by
    rw [show (√2 / 2) ^ 2 = (1 : ℝ) / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      div_pow, div_lt_div_iff₀ (by positivity) (by norm_num), hsq]
    nlinarith
  have hy := abs_lt.1 (abs_lt_of_sq_lt_sq hy2 (by positivity))
  have hs : Real.sin (π / 4) = √2 / 2 := Real.sin_pi_div_four
  have hpi := Real.pi_pos
  rw [Complex.arg_of_re_nonneg hre.le, abs_lt]
  constructor
  · rw [Real.lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩, Real.sin_neg, hs]; linarith [hy.1]
  · rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩, hs]; exact hy.2

/-- `r(x) g(x) → ∞` inside an error-function sector when `r → +∞` and `g → α`, `|ℑα| < ℜα`. -/
theorem tendsto_mul_erfSector {X : Type*} {l : Filter X} {r : X → ℝ} {g : X → ℂ} {α : ℂ}
    (hα : |α.im| < α.re) (hr : Tendsto r l atTop) (hg : Tendsto g l (𝓝 α)) :
    Tendsto (fun x => (r x : ℂ) * g x) l
      (cobounded ℂ ⊓ 𝓟 (erfSector ((π / 4 - |arg α|) / 2))) := by
  have hre : 0 < α.re := lt_of_le_of_lt (abs_nonneg _) hα
  have hα0 : α ≠ 0 := fun h0 => by simp [h0] at hre
  have harg := abs_arg_lt_pi_div_four hα
  have hslit : α ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hre)
  have hrpos : ∀ᶠ x in l, 0 < r x := hr.eventually_gt_atTop 0
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    refine (hr.atTop_mul_pos (norm_pos_iff.2 hα0) hg.norm).congr' ?_
    filter_upwards [hrpos] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  · have hA := (continuousAt_arg hslit).tendsto.comp hg
    have hδ : 0 < (π / 4 - |arg α|) / 2 := by linarith
    filter_upwards [hrpos, hA.eventually (Metric.ball_mem_nhds _ hδ)] with x hx hb
    simp only [erfSector, mem_ofPred_eq]
    rw [arg_ofReal_mul hx _]
    rw [Real.dist_eq, Function.comp_apply] at hb
    have := abs_sub_abs_le_abs_sub (arg (g x)) (arg α)
    linarith

/-! ### The error function along a rotated ray -/

theorem hasDerivAt_erfc_complex (w : ℂ) :
    HasDerivAt erfc (-(2 / ((√π : ℝ) : ℂ) * cexp (-w ^ 2))) w := by
  have h : erfc = fun w => 1 - 2 / ((√π : ℝ) : ℂ) * erfPrim w := by
    funext w; rw [dlmf_7_2_2, erf_eq]
  rw [h]
  simpa using ((hasDerivAt_erfPrim w).const_mul (2 / ((√π : ℝ) : ℂ))).const_sub 1

/-- `∫_0^∞ e^{−(ζ + αs)²} α ds = (√π/2) erfc ζ` for `|ℑα| < ℜα`: the path `ζ + αs` runs to
infinity inside a sector `|ph t| ≤ π/4 − δ`. -/
theorem integral_exp_neg_add_mul_sq {α : ℂ} (hα : |α.im| < α.re) (ζ : ℂ) :
    ∫ s in Ioi (0 : ℝ), cexp (-(ζ + α * s) ^ 2) * α = ((√π / 2 : ℝ) : ℂ) * erfc ζ := by
  have hα2 : 0 < (α ^ 2).re := by
    rw [sq, Complex.mul_re]
    nlinarith [sq_lt_sq' (neg_lt_of_abs_lt hα) (lt_of_abs_lt hα)]
  have hint : IntegrableOn (fun s : ℝ => cexp (-(ζ + α * s) ^ 2) * α) (Ioi 0) := by
    have := (integrable_cexp_quadratic hα2 (-(2 * ζ * α)) (-ζ ^ 2)).mul_const α
    refine this.integrableOn.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only
    congr 2
    ring
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => erfPrim (ζ + α * s))
      (cexp (-(ζ + α * s) ^ 2) * α) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => ζ + α * (s : ℂ)) α s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul α).const_add ζ
    exact (hasDerivAt_erfPrim _).comp s h1
  have hftc : ∀ R : ℝ, ∫ s in (0 : ℝ)..R, cexp (-(ζ + α * s) ^ 2) * α =
      erfPrim (ζ + α * R) - erfPrim ζ := by
    intro R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous fun s : ℝ => cexp (-(ζ + α * s) ^ 2) * α).intervalIntegrable
        _ _)]
    simp
  have hδ : 0 < (π / 4 - |arg α|) / 2 := by linarith [abs_arg_lt_pi_div_four hα]
  have hlim : Tendsto (fun R : ℝ => erfPrim (ζ + α * R)) atTop (𝓝 ((√π / 2 : ℝ) : ℂ)) := by
    have hg : Tendsto (fun R : ℝ => α + ζ * ((R : ℂ))⁻¹) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add (tendsto_ofReal_inv_atTop.const_mul ζ)
    refine ((tendsto_erfPrim_sector hδ).comp (tendsto_mul_erfSector hα tendsto_id hg)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply, id]
    congr 1
    have : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
    field_simp
    ring
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  simp only [id, hftc] at h1
  have h2 := tendsto_nhds_unique h1 (hlim.sub_const (erfPrim ζ))
  rw [h2, dlmf_7_2_2, erf_eq]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  push_cast
  field_simp

/-! ### The principal square root -/

/-- If `v² = u` and `ℜv > 0`, then `v` is the principal square root of `u`. -/
theorem cpow_half_eq_of_sq {u v : ℂ} (hv : v ^ 2 = u) (hre : 0 < v.re) : u ^ (1 / 2 : ℂ) = v := by
  have h1 : (u ^ (1 / 2 : ℂ)) ^ 2 = v ^ 2 := by rw [sq_cpow_one_half, hv]
  have h2 : 0 ≤ (u ^ (1 / 2 : ℂ)).re := by
    rw [one_div, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have h3 : (u ^ (1 / 2 : ℂ) - v) * (u ^ (1 / 2 : ℂ) + v) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · have := congrArg Complex.re h
    simp only [add_re, zero_re] at this
    linarith

/-- For `ℜa > 0`, `α = a^{1/2}` has `α² = a`, `ℜα > 0` and `|ℑα| < ℜα`. -/
theorem cpow_half_props {a : ℂ} (ha : 0 < a.re) :
    (a ^ (1 / 2 : ℂ)) ^ 2 = a ∧ 0 < (a ^ (1 / 2 : ℂ)).re ∧
      |(a ^ (1 / 2 : ℂ)).im| < (a ^ (1 / 2 : ℂ)).re := by
  have h1 := sq_cpow_one_half a
  have h2 : 0 < (a ^ (1 / 2 : ℂ)).re := by
    rw [one_div, Complex.cpow_inv_two_re]
    refine Real.sqrt_pos.2 (by linarith [Complex.re_le_norm a])
  refine ⟨h1, h2, ?_⟩
  have h3 : 0 < ((a ^ (1 / 2 : ℂ)) ^ 2).re := by rw [h1]; exact ha
  rw [sq, Complex.mul_re] at h3
  exact abs_lt_of_sq_lt_sq (by nlinarith) h2.le

/-- `√(π/a) = √π/√a` for `ℜa > 0`. -/
theorem cpow_half_pi_div {a : ℂ} (ha : 0 < a.re) :
    ((π : ℂ) / a) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) / a ^ (1 / 2 : ℂ) := by
  obtain ⟨h1, h2, -⟩ := cpow_half_props ha
  have hα : a ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_re] at h2
    exact lt_irrefl _ h2
  refine cpow_half_eq_of_sq ?_ ?_
  · rw [div_pow, h1, ← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  · rw [Complex.div_re]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (Real.sqrt_pos.2 Real.pi_pos) h2)
      (Complex.normSq_pos.2 hα)

/-! ### 7.7.6 -/

/-- 7.7.6 with any `α`, `|ℑα| < ℜα`, in place of `√a`. -/
theorem integral_exp_neg_quadratic_Ioi {α : ℂ} (hα : |α.im| < α.re) (b c : ℂ) (x : ℝ) :
    ∫ t in Ioi x, cexp (-(α ^ 2 * t ^ 2 + 2 * b * t + c)) =
      ((√π : ℝ) : ℂ) / (2 * α) * cexp ((b ^ 2 - α ^ 2 * c) / α ^ 2) * erfc (α * x + b / α) := by
  have hre : 0 < α.re := lt_of_le_of_lt (abs_nonneg _) hα
  have hα0 : α ≠ 0 := fun h0 => by simp [h0] at hre
  have h := integral_exp_neg_add_mul_sq hα (α * x + b / α)
  rw [setIntegral_Ioi_shift]
  have hpt : ∀ s : ℝ, cexp (-(α ^ 2 * ((s + x : ℝ) : ℂ) ^ 2 + 2 * b * ((s + x : ℝ) : ℂ) + c)) =
      (cexp ((b ^ 2 - α ^ 2 * c) / α ^ 2) / α) *
        (cexp (-(α * x + b / α + α * s) ^ 2) * α) := by
    intro s
    rw [show cexp ((b ^ 2 - α ^ 2 * c) / α ^ 2) / α * (cexp (-(α * x + b / α + α * s) ^ 2) * α) =
      cexp ((b ^ 2 - α ^ 2 * c) / α ^ 2) * cexp (-(α * x + b / α + α * s) ^ 2) by field_simp,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul, h]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  push_cast
  field_simp

/-- **7.7.6**: `∫_x^∞ e^{−(at²+2bt+c)} dt = ½√(π/a) e^{(b²−ac)/a} erfc(√a x + b/√a)`,
`ℜa > 0`. -/
theorem dlmf_7_7_6 {a : ℂ} (ha : 0 < a.re) (b c : ℂ) (x : ℝ) :
    ∫ t in Ioi x, cexp (-(a * t ^ 2 + 2 * b * t + c)) =
      1 / 2 * ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp ((b ^ 2 - a * c) / a) *
        erfc (a ^ (1 / 2 : ℂ) * x + b / a ^ (1 / 2 : ℂ)) := by
  obtain ⟨h1, -, h3⟩ := cpow_half_props ha
  have h := integral_exp_neg_quadratic_Ioi h3 b c x
  rw [h1] at h
  rw [h, cpow_half_pi_div ha]
  ring

/-! ### 7.7.7 and 7.7.8 -/

/-- The right side of 7.7.7 as a function of the lower limit. -/
noncomputable def erfcPairRhs (a b w : ℂ) : ℂ :=
  ((√π : ℝ) : ℂ) / (4 * a) * (cexp (2 * a * b) * erfc (a * w + b / w) +
    cexp (-(2 * a * b)) * erfc (a * w - b / w))

theorem hasDerivAt_erfcPairRhs {a : ℂ} (ha : a ≠ 0) (b : ℂ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (erfcPairRhs a b) (-cexp (-a ^ 2 * w ^ 2 - b ^ 2 / w ^ 2)) w := by
  have hp : HasDerivAt (fun w => a * w + b / w) (a - b / w ^ 2) w := by
    have h1 := ((hasDerivAt_id w).const_mul a).add ((hasDerivAt_inv hw).const_mul b)
    convert h1 using 1
    · funext v; simp [div_eq_mul_inv]
    · simp only [mul_one]; ring
  have hm : HasDerivAt (fun w => a * w - b / w) (a + b / w ^ 2) w := by
    have h1 := ((hasDerivAt_id w).const_mul a).sub ((hasDerivAt_inv hw).const_mul b)
    convert h1 using 1
    · funext v; simp [div_eq_mul_inv]
    · simp only [mul_one]; ring
  have h := ((((hasDerivAt_erfc_complex _).comp w hp).const_mul (cexp (2 * a * b))).add
    (((hasDerivAt_erfc_complex _).comp w hm).const_mul (cexp (-(2 * a * b))))).const_mul
      (((√π : ℝ) : ℂ) / (4 * a))
  refine h.congr_deriv ?_
  set E := cexp (-a ^ 2 * w ^ 2 - b ^ 2 / w ^ 2)
  have e1 : cexp (2 * a * b) * cexp (-(a * w + b / w) ^ 2) = E := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have e2 : cexp (-(2 * a * b)) * cexp (-(a * w - b / w) ^ 2) = E := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hK : ((√π : ℝ) : ℂ) / (4 * a) * (2 / ((√π : ℝ) : ℂ)) *
      ((a - b / w ^ 2) + (a + b / w ^ 2)) = 1 := by
    field_simp; ring
  linear_combination (-(((√π : ℝ) : ℂ) / (4 * a) * (2 / ((√π : ℝ) : ℂ)) * (a - b / w ^ 2))) * e1 +
    (-(((√π : ℝ) : ℂ) / (4 * a) * (2 / ((√π : ℝ) : ℂ)) * (a + b / w ^ 2))) * e2 + (-E) * hK

theorem continuousAt_exp_gauss_pair (a b : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun t : ℝ => cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) t := by
  have hne : ((t : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr ht)
  exact (((by fun_prop : Continuous fun t : ℝ => -a ^ 2 * (t : ℂ) ^ 2).continuousAt).sub
    (continuousAt_const.div (by fun_prop) hne)).cexp

/-- `|e^{−a²t²−b²/t²}| ≤ e^{c} |e^{−a²t²}|` when `−ℜ(b²)/t² ≤ c`. -/
theorem norm_exp_gauss_pair_le (a b : ℂ) (t c : ℝ) (hc : -(b ^ 2).re / t ^ 2 ≤ c) :
    ‖cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)‖ ≤ Real.exp c * ‖cexp (-a ^ 2 * t ^ 2)‖ := by
  rw [sub_eq_add_neg, Complex.exp_add, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  rw [neg_re, show ((t : ℂ)) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  linarith [show -((b ^ 2).re / t ^ 2) = -(b ^ 2).re / t ^ 2 by ring]

theorem integrable_exp_neg_sq_mul_sq {a : ℂ} (hα : |a.im| < a.re) :
    Integrable fun t : ℝ => cexp (-a ^ 2 * t ^ 2) := by
  have hα2 : 0 < (a ^ 2).re := by
    rw [sq, Complex.mul_re]
    nlinarith [sq_lt_sq' (neg_lt_of_abs_lt hα) (lt_of_abs_lt hα)]
  simpa using integrable_cexp_quadratic hα2 0 0

/-- The limit of the right side of 7.7.7 at `+∞`. -/
theorem tendsto_erfcPairRhs_atTop {a : ℂ} (hα : |a.im| < a.re) (b : ℂ) :
    Tendsto (fun T : ℝ => erfcPairRhs a b T) atTop (𝓝 0) := by
  have hδ : 0 < (π / 4 - |arg a|) / 2 := by linarith [abs_arg_lt_pi_div_four hα]
  have hlim : ∀ σ : ℂ, Tendsto (fun T : ℝ => erfc (a * T + σ * b / T)) atTop (𝓝 0) := by
    intro σ
    have hg : Tendsto (fun T : ℝ => a + σ * b * ((T : ℂ))⁻¹ ^ 2) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add ((tendsto_ofReal_inv_atTop.pow 2).const_mul (σ * b))
    refine ((dlmf_7_2_4_erfc hδ).comp (tendsto_mul_erfSector hα tendsto_id hg)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
    simp only [Function.comp_apply, id]
    congr 1
    field_simp
  have h := ((hlim 1).const_mul (cexp (2 * a * b))).add ((hlim (-1)).const_mul
    (cexp (-(2 * a * b))))
  have h' := h.const_mul (((√π : ℝ) : ℂ) / (4 * a))
  simp only [mul_zero, add_zero] at h'
  refine h'.congr fun T => ?_
  simp only [erfcPairRhs, one_mul, neg_mul, neg_div, ← sub_eq_add_neg]

/-- **7.7.7**: `∫_x^∞ e^{−a²t²−b²/t²} dt
= (√π/(4a)) (e^{2ab} erfc(ax + b/x) + e^{−2ab} erfc(ax − b/x))`, `x > 0`, `|ph a| < π/4`. -/
theorem dlmf_7_7_7 {x : ℝ} (hx : 0 < x) {a : ℂ} (ha0 : a ≠ 0) (ha : |arg a| < π / 4) (b : ℂ) :
    ∫ t in Ioi x, cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) =
      ((√π : ℝ) : ℂ) / (4 * a) * (cexp (2 * a * b) * erfc (a * x + b / x) +
        cexp (-(2 * a * b)) * erfc (a * x - b / x)) := by
  have hα := abs_im_lt_re_of_abs_arg_lt ha0 ha
  have hint : IntegrableOn (fun t : ℝ => cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) (Ioi x) := by
    refine (((integrable_exp_neg_sq_mul_sq hα).norm.const_mul
      (Real.exp (‖b‖ ^ 2 / x ^ 2))).integrableOn).mono' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun t ht =>
        (continuousAt_exp_gauss_pair a b (hx.trans ht).ne').continuousWithinAt) measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht' : x < t := ht
      refine norm_exp_gauss_pair_le a b t _ ?_
      have h1 : -(b ^ 2).re ≤ ‖b‖ ^ 2 := by
        have := Complex.abs_re_le_norm (b ^ 2)
        rw [norm_pow] at this
        linarith [neg_abs_le ((b ^ 2).re)]
      calc -(b ^ 2).re / t ^ 2 ≤ ‖b‖ ^ 2 / t ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ ‖b‖ ^ 2 / x ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith)
  have hftc : ∀ T : ℝ, x ≤ T → ∫ t in x..T, cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) =
      erfcPairRhs a b x - erfcPairRhs a b T := by
    intro T hT
    have hd : ∀ t ∈ uIcc x T, HasDerivAt (fun t : ℝ => -erfcPairRhs a b t)
        (cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) t := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hx.trans_le ht.1).ne'
      have := ((hasDerivAt_erfcPairRhs ha0 b ht0).comp_ofReal).neg
      rw [neg_neg] at this
      exact this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (hint.mono_set (Ioc_subset_Ioi_self)))]
    ring
  have h1 := intervalIntegral_tendsto_integral_Ioi x hint tendsto_id
  have h2 : Tendsto (fun T : ℝ => ∫ t in x..T, cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)) atTop
      (𝓝 (erfcPairRhs a b x - 0)) := by
    refine (tendsto_const_nhds.sub (tendsto_erfcPairRhs_atTop hα b)).congr' ?_
    filter_upwards [eventually_ge_atTop x] with T hT
    exact (hftc T hT).symm
  rw [tendsto_nhds_unique h1 h2, sub_zero, erfcPairRhs]

/-- **7.7.8**: `∫_0^∞ e^{−a²t²−b²/t²} dt = (√π/(2a)) e^{−2ab}`, `|ph a| < π/4`, `|ph b| < π/4`. -/
theorem dlmf_7_7_8 {a b : ℂ} (ha0 : a ≠ 0) (ha : |arg a| < π / 4) (hb0 : b ≠ 0)
    (hb : |arg b| < π / 4) :
    ∫ t in Ioi (0 : ℝ), cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2) =
      ((√π : ℝ) : ℂ) / (2 * a) * cexp (-(2 * a * b)) := by
  have hα := abs_im_lt_re_of_abs_arg_lt ha0 ha
  have hβ := abs_im_lt_re_of_abs_arg_lt hb0 hb
  have hb2 : 0 ≤ (b ^ 2).re := by
    rw [sq, Complex.mul_re]
    nlinarith [sq_lt_sq' (neg_lt_of_abs_lt hβ) (lt_of_abs_lt hβ)]
  set E := fun t : ℝ => cexp (-a ^ 2 * t ^ 2 - b ^ 2 / t ^ 2)
  have hE : Integrable E := by
    refine (integrable_exp_neg_sq_mul_sq hα).norm.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (by fun_prop : Measurable E).aestronglyMeasurable
    · have := norm_exp_gauss_pair_le a b t 0 (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity))
      rwa [Real.exp_zero, one_mul] at this
  -- the left side as `x → 0+`
  have hL : Tendsto (fun x : ℝ => ∫ t in Ioi x, E t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), E t)) := by
    have hp := (hE.continuous_primitive 0).tendsto 0
    simp only [intervalIntegral.integral_same] at hp
    have := (tendsto_const_nhds (x := ∫ t in Ioi (0 : ℝ), E t) (f := 𝓝[>] (0 : ℝ))).sub
      (hp.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    rw [← Ioc_union_Ioi_eq_Ioi hx'.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hE.integrableOn hE.integrableOn, intervalIntegral.integral_of_le hx'.le]
    ring
  -- the right side as `x → 0+`
  have hδ : 0 < (π / 4 - |arg b|) / 2 := by linarith [abs_arg_lt_pi_div_four hβ]
  have hlim : ∀ σ : ℂ, Tendsto (fun x : ℝ => erfc (σ * a * x + b / x)) (𝓝[>] 0) (𝓝 0) := by
    intro σ
    have hg : Tendsto (fun x : ℝ => b + σ * a * (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 b) := by
      have : Tendsto (fun x : ℝ => b + σ * a * (x : ℂ) ^ 2) (𝓝 0)
          (𝓝 (b + σ * a * ((0 : ℝ) : ℂ) ^ 2)) :=
        ((by fun_prop : Continuous fun x : ℝ => b + σ * a * (x : ℂ) ^ 2).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ((dlmf_7_2_4_erfc hδ).comp
      (tendsto_mul_erfSector hβ tendsto_inv_nhdsGT_zero hg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    simp only [Function.comp_apply]
    congr 1
    push_cast
    field_simp
    ring
  have hR : Tendsto (fun x : ℝ => erfcPairRhs a b x) (𝓝[>] 0)
      (𝓝 (((√π : ℝ) : ℂ) / (4 * a) * (cexp (2 * a * b) * 0 + cexp (-(2 * a * b)) * (2 - 0)))) := by
    refine (((hlim 1).const_mul _).add (((hlim (-1)).const_sub 2).const_mul _)).const_mul _
      |>.congr fun x => ?_
    simp only [erfcPairRhs, one_mul]
    rw [show (a : ℂ) * x - b / x = -(-1 * a * x + b / x) by ring, dlmf_7_4_2]
  have heq : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∫ t in Ioi x, E t = erfcPairRhs a b x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact dlmf_7_7_7 hx ha0 ha b
  have := tendsto_nhds_unique hL (hR.congr' (heq.mono fun x hx => hx.symm))
  rw [this]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  field_simp
  ring

/-! ### 7.7.9 -/

theorem hasDerivAt_erf_primitive (w : ℂ) :
    HasDerivAt (fun w => w * erf w + cexp (-w ^ 2) / ((√π : ℝ) : ℂ)) (erf w) w := by
  have h := ((hasDerivAt_id w).mul (hasDerivAt_erf w)).add
    (((hasDerivAt_pow 2 w).neg.cexp).div_const ((√π : ℝ) : ℂ))
  refine h.congr_deriv ?_
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  simp only [id, Pi.neg_apply]
  field_simp
  ring

/-- **7.7.9**: `∫_0^x erf t dt = x erf x + (e^{−x²} − 1)/√π`. -/
theorem dlmf_7_7_9 (x : ℝ) :
    ∫ t in (0 : ℝ)..x, erf t = x * erf x + (cexp (-(x : ℂ) ^ 2) - 1) / ((√π : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hasDerivAt_erf_primitive t).comp_ofReal)
    ((dlmf_7_2_i_erf_entire.continuous.comp continuous_ofReal).intervalIntegrable _ _)]
  simp only [ofReal_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, Complex.exp_zero]
  ring

/-- 7.7.9 for complex `z`, the integral taken along `[0, z]`. -/
theorem dlmf_7_7_9_complex (z : ℂ) :
    originSegInt erf z = z * erf z + (cexp (-z ^ 2) - 1) / ((√π : ℝ) : ℂ) := by
  rw [originSegInt_eq_of_hasDerivAt dlmf_7_2_i_erf_entire hasDerivAt_erf_primitive]
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, Complex.exp_zero]
  ring

/-! ### 7.7.5 -/

theorem one_add_sq_ofReal_ne_zero (t : ℝ) : (1 + (t : ℂ) ^ 2) ≠ 0 := by
  have : (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ofReal_ne_zero]; positivity

theorem erf_zero : erf 0 = 0 := by rw [erf_eq, erfPrim_zero, mul_zero]

theorem sqrt_pi_sq_complex : ((√π : ℝ) : ℂ) ^ 2 = π := by
  rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

/-- 7.7.5 for any `b`: `∫_0^1 e^{−b²t²}/(t²+1) dt = (π/4) e^{b²}(1 − erf(b)²)`. Differentiate
`∫_0^1 e^{−λ²b²(1+t²)}/(1+t²) dt + (π/4) erf(λb)²` in `λ`: it is constant. -/
theorem integral_exp_neg_sq_div_one_add_sq (b : ℂ) :
    ∫ t in (0 : ℝ)..1, cexp (-b ^ 2 * t ^ 2) / (t ^ 2 + 1) =
      π / 4 * cexp (b ^ 2) * (1 - erf b ^ 2) := by
  set F : ℝ → ℝ → ℂ := fun l t =>
    cexp (-((l : ℂ) * b) ^ 2 * (1 + (t : ℂ) ^ 2)) / (1 + (t : ℂ) ^ 2) with hF
  set F' : ℝ → ℝ → ℂ := fun l t =>
    -(2 * l * b ^ 2) * cexp (-((l : ℂ) * b) ^ 2 * (1 + (t : ℂ) ^ 2)) with hF'
  have hFd : ∀ l t : ℝ, HasDerivAt (fun l => F l t) (F' l t) l := by
    intro l t
    have h1 : HasDerivAt (fun l : ℝ => -((l : ℂ) * b) ^ 2 * (1 + (t : ℂ) ^ 2))
        (-(2 * l * b ^ 2) * (1 + (t : ℂ) ^ 2)) l := by
      have := ((((hasDerivAt_id l).ofReal_comp).mul_const b).pow 2).neg.mul_const
        (1 + (t : ℂ) ^ 2)
      refine this.congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      simp only [id, ofReal_one, one_mul, Nat.cast_ofNat]
      ring
    have := h1.cexp.div_const (1 + (t : ℂ) ^ 2)
    convert this using 1
    have := one_add_sq_ofReal_ne_zero t
    simp only [hF']
    field_simp
  have hF'c : Continuous fun p : ℝ × ℝ => F' p.1 p.2 := by
    simp only [hF']; fun_prop
  have hφd : ∀ l₀ : ℝ, HasDerivAt (fun l => ∫ t in (0 : ℝ)..1, F l t)
      (∫ t in (0 : ℝ)..1, F' l₀ t) l₀ := by
    intro l₀
    obtain ⟨C, hC⟩ := ((isCompact_closedBall l₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => F' p.1 p.2) (s := Metric.closedBall l₀ 1 ×ˢ Icc (0 : ℝ) 1)
      hF'c.continuousOn
    have hFc : ∀ l, Continuous fun t : ℝ => F l t := by
      intro l
      simp only [hF]
      exact Continuous.div (by fun_prop) (by fun_prop) one_add_sq_ofReal_ne_zero
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => C) (Metric.ball_mem_nhds l₀ one_pos)
      (Eventually.of_forall fun l => (hFc l).aestronglyMeasurable)
      ((hFc l₀).intervalIntegrable _ _)
      ((hF'c.comp (Continuous.prodMk_right l₀)).aestronglyMeasurable)
      (ae_of_all _ fun t ht l hl => ?_) intervalIntegrable_const
      (ae_of_all _ fun t _ l _ => hFd l t)).2
    rw [uIoc_of_le zero_le_one] at ht
    exact hC (l, t) ⟨Metric.ball_subset_closedBall hl, Ioc_subset_Icc_self ht⟩
  have hF'int : ∀ l : ℝ, ∫ t in (0 : ℝ)..1, F' l t =
      -(2 * b * cexp (-((l : ℂ) * b) ^ 2)) * erfPrim (l * b) := by
    intro l
    have hpt : ∀ t : ℝ, F' l t = -(2 * b * cexp (-((l : ℂ) * b) ^ 2)) *
        (cexp (-((l : ℂ) * b * t) ^ 2) * ((l : ℂ) * b)) := by
      intro t
      have he : cexp (-((l : ℂ) * b) ^ 2 * (1 + (t : ℂ) ^ 2)) =
          cexp (-((l : ℂ) * b) ^ 2) * cexp (-((l : ℂ) * b * t) ^ 2) := by
        rw [← Complex.exp_add]; ring_nf
      simp only [hF', he]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, erfPrim]
  set Φ : ℝ → ℂ := fun l => (∫ t in (0 : ℝ)..1, F l t) + π / 4 * erf ((l : ℂ) * b) ^ 2
  have hΦd : ∀ l : ℝ, HasDerivAt Φ 0 l := by
    intro l
    have hin : HasDerivAt (fun l : ℝ => (l : ℂ) * b) b l := by
      simpa using ((hasDerivAt_id l).ofReal_comp).mul_const b
    have h2 := (((hasDerivAt_erf _).comp l hin).pow 2).const_mul ((π : ℂ) / 4)
    refine ((hφd l).add h2).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_ofNat]
    rw [hF'int, erf_eq, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
    rw [← sqrt_pi_sq_complex]
    field_simp
    ring
  have h01 : Φ 1 = Φ 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun l _ => hΦd l)
      (intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_const, smul_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hΦ0 : Φ 0 = π / 4 := by
    simp only [Φ, hF, ofReal_zero, zero_mul, erf_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, Complex.exp_zero, mul_zero, add_zero]
    have h := integral_one_div_one_add_sq (a := 0) (b := 1)
    rw [Real.arctan_one, Real.arctan_zero, sub_zero] at h
    have : ∫ t in (0 : ℝ)..1, (1 : ℂ) / (1 + (t : ℂ) ^ 2) =
        ((∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      congr 1; funext t; push_cast; rfl
    rw [this, h]
    push_cast
    ring
  have hΦ1 : Φ 1 = (∫ t in (0 : ℝ)..1, F 1 t) + π / 4 * erf b ^ 2 := by
    simp [Φ]
  have hlhs : ∫ t in (0 : ℝ)..1, cexp (-b ^ 2 * t ^ 2) / (t ^ 2 + 1) =
      cexp (b ^ 2) * ∫ t in (0 : ℝ)..1, F 1 t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t
    simp only [hF, ofReal_one, one_mul]
    have := one_add_sq_ofReal_ne_zero t
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 1
    · ring_nf
    · ring
  rw [hlhs]
  have : (∫ t in (0 : ℝ)..1, F 1 t) = π / 4 - π / 4 * erf b ^ 2 := by
    rw [h01, hΦ0] at hΦ1; linear_combination -hΦ1
  rw [this]
  ring

/-- **7.7.5**: `∫_0^1 e^{−at²}/(t²+1) dt = (π/4) e^a (1 − (erf √a)²)`. DLMF states it for
`ℜa > 0`; it holds for every complex `a` with the principal square root (in fact with either
square root). -/
theorem dlmf_7_7_5 (a : ℂ) :
    ∫ t in (0 : ℝ)..1, cexp (-a * t ^ 2) / (t ^ 2 + 1) =
      π / 4 * cexp a * (1 - erf (a ^ (1 / 2 : ℂ)) ^ 2) := by
  have := integral_exp_neg_sq_div_one_add_sq (a ^ (1 / 2 : ℂ))
  rwa [sq_cpow_one_half] at this

/-! ### 7.7.1 -/

theorem re_neg_sq_mul_ofReal_sq (w : ℂ) (t : ℝ) :
    (-w ^ 2 * (t : ℂ) ^ 2).re = -((w ^ 2).re * t ^ 2) := by
  rw [show -w ^ 2 * (t : ℂ) ^ 2 = -(((t ^ 2 : ℝ) : ℂ) * w ^ 2) by push_cast; ring, neg_re,
    Complex.re_ofReal_mul]
  ring

theorem norm_cexp_neg_sq_mul_le {w : ℂ} (hw : 0 ≤ (w ^ 2).re) (t : ℝ) :
    ‖cexp (-w ^ 2 * (t : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, re_neg_sq_mul_ofReal_sq]
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])

theorem sq_ofReal_add_one_ne_zero (t : ℝ) : ((t : ℂ) ^ 2 + 1) ≠ 0 := by
  rw [add_comm]; exact one_add_sq_ofReal_ne_zero t

theorem norm_sq_ofReal_add_one (t : ℝ) : ‖(t : ℂ) ^ 2 + 1‖ = t ^ 2 + 1 := by
  rw [show (t : ℂ) ^ 2 + 1 = ((t ^ 2 + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- `‖e^{−w²t²}/(t²+1)‖ ≤ (1 + t²)⁻¹` when `ℜw² ≥ 0`. -/
theorem norm_gauss_div_le {w : ℂ} (hw : 0 ≤ (w ^ 2).re) (t : ℝ) :
    ‖cexp (-w ^ 2 * (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1)‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [norm_div, norm_sq_ofReal_add_one, add_comm, ← one_div]
  exact div_le_div_of_nonneg_right (norm_cexp_neg_sq_mul_le hw t) (by positivity)

theorem continuous_gauss_div (w : ℂ) :
    Continuous fun t : ℝ => cexp (-w ^ 2 * (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1) :=
  Continuous.div (by fun_prop) (by fun_prop) sq_ofReal_add_one_ne_zero

/-- `∫_0^∞ e^{−w²t²} dt = √π/(2w)` for `|ℑw| < ℜw`. -/
theorem integral_gauss_rot {w : ℂ} (hw : |w.im| < w.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-w ^ 2 * (t : ℂ) ^ 2) = ((√π : ℝ) : ℂ) / (2 * w) := by
  have hre : 0 < w.re := lt_of_le_of_lt (abs_nonneg _) hw
  have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hre
  have h := integral_exp_neg_add_mul_sq hw 0
  rw [dlmf_7_2_2, erf_zero, sub_zero, mul_one, integral_mul_const] at h
  have hpt : (fun t : ℝ => cexp (-w ^ 2 * (t : ℂ) ^ 2)) = fun t : ℝ => cexp (-(0 + w * t) ^ 2) := by
    funext t; congr 1; ring
  rw [hpt, eq_div_iff (mul_ne_zero two_ne_zero hw0)]
  push_cast at h
  linear_combination 2 * h

theorem re_sq_of_abs_im_lt {z : ℂ} (hz : |z.im| < z.re) : 0 < (z ^ 2).re := by
  rw [sq, Complex.mul_re]
  nlinarith [sq_lt_sq' (neg_lt_of_abs_lt hz) (lt_of_abs_lt hz)]

theorem abs_im_lt_re_ofReal_mul {z : ℂ} (hz : |z.im| < z.re) {l : ℝ} (hl : 0 < l) :
    |((l : ℂ) * z).im| < ((l : ℂ) * z).re := by
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hl]
  exact mul_lt_mul_of_pos_left hz hl

/-- 7.7.1 in the open sector `|ℑz| < ℜz`, in the form `e^{−z²} ∫ = (π/2) erfc z`. -/
theorem dlmf_7_7_1_of_lt {z : ℂ} (hz : |z.im| < z.re) :
    cexp (-z ^ 2) * ∫ t in Ioi (0 : ℝ), cexp (-z ^ 2 * t ^ 2) / (t ^ 2 + 1) = π / 2 * erfc z := by
  have hre : 0 < z.re := lt_of_le_of_lt (abs_nonneg _) hz
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hre
  have hz2 := re_sq_of_abs_im_lt hz
  have hlz2re : ∀ l : ℝ, (((l : ℂ) * z) ^ 2).re = l ^ 2 * (z ^ 2).re := by
    intro l
    rw [mul_pow, ← ofReal_pow, Complex.re_ofReal_mul]
  have hlz2 : ∀ l : ℝ, 0 ≤ (((l : ℂ) * z) ^ 2).re := fun l => by
    rw [hlz2re]; positivity
  have hGint : ∀ l : ℝ, IntegrableOn
      (fun t : ℝ => cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) / (t ^ 2 + 1)) (Ioi 0) := fun l =>
    integrable_inv_one_add_sq.integrableOn.mono' (continuous_gauss_div _).aestronglyMeasurable
      (ae_of_all _ fun t => norm_gauss_div_le (hlz2 l) t)
  set J : ℝ → ℂ := fun l => ∫ t in Ioi (0 : ℝ), cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) / (t ^ 2 + 1)
    with hJ
  have hJc : Continuous J :=
    continuous_of_dominated (fun l => (continuous_gauss_div _).aestronglyMeasurable)
      (fun l => ae_of_all _ fun t => norm_gauss_div_le (hlz2 l) t)
      integrable_inv_one_add_sq.integrableOn (ae_of_all _ fun t => by fun_prop)
  set F' : ℝ → ℝ → ℂ := fun l t =>
    -(2 * l * z ^ 2) * (cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) -
      cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) / (t ^ 2 + 1)) with hF'
  have hfac : ∀ (l t : ℝ), cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) -
      cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) / (t ^ 2 + 1) =
        cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) * ((t ^ 2 / (t ^ 2 + 1) : ℝ) : ℂ) := by
    intro l t
    have := sq_ofReal_add_one_ne_zero t
    push_cast
    field_simp
    ring
  have hJd : ∀ l₀ : ℝ, 0 < l₀ → HasDerivAt J (∫ t in Ioi (0 : ℝ), F' l₀ t) l₀ := by
    intro l₀ hl₀
    set c := (l₀ / 2) ^ 2 * (z ^ 2).re
    have hc : 0 < c := by positivity
    have hF'c : ∀ l, Continuous (F' l) := fun l => by
      simp only [hF']
      exact Continuous.mul continuous_const (Continuous.sub (by fun_prop) (continuous_gauss_div _))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (x₀ := l₀) (F := fun (l : ℝ) (t : ℝ) => cexp (-((l : ℂ) * z) ^ 2 * t ^ 2) / (t ^ 2 + 1))
      (F' := F')
      (bound := fun t : ℝ => 2 * (2 * l₀) * ‖z‖ ^ 2 * Real.exp (-c * t ^ 2))
      (Metric.ball_mem_nhds l₀ (half_pos hl₀))
      (Eventually.of_forall fun l => (continuous_gauss_div _).aestronglyMeasurable)
      (hGint l₀) ((hF'c l₀).aestronglyMeasurable)
      (ae_of_all _ fun t l hl => ?_)
      (((integrable_exp_neg_mul_sq hc).const_mul _).integrableOn)
      (ae_of_all _ fun t l _ => ?_)).2
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
      have hl1 : l₀ / 2 < l := by linarith [hl.1]
      have hl2 : l < 2 * l₀ := by linarith [hl.2]
      have hlpos : 0 < l := by linarith
      simp only [hF']
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / (t ^ 2 + 1))]
      have h1 : ‖-(2 * (l : ℂ) * z ^ 2)‖ ≤ 2 * (2 * l₀) * ‖z‖ ^ 2 := by
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlpos, norm_pow, Complex.norm_two]
        gcongr
      have h2 : ‖cexp (-((l : ℂ) * z) ^ 2 * t ^ 2)‖ ≤ Real.exp (-c * t ^ 2) := by
        rw [Complex.norm_exp, re_neg_sq_mul_ofReal_sq, hlz2re]
        refine Real.exp_le_exp.2 ?_
        have h4 : (l₀ / 2) ^ 2 ≤ l ^ 2 := by nlinarith
        have h5 : c ≤ l ^ 2 * (z ^ 2).re := mul_le_mul_of_nonneg_right h4 hz2.le
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg t)
        linarith
      have h3 : t ^ 2 / (t ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc ‖-(2 * (l : ℂ) * z ^ 2)‖ * (‖cexp (-((l : ℂ) * z) ^ 2 * t ^ 2)‖ *
            (t ^ 2 / (t ^ 2 + 1)))
          ≤ (2 * (2 * l₀) * ‖z‖ ^ 2) * (Real.exp (-c * t ^ 2) * 1) := by
            gcongr
        _ = _ := by ring
    · have h1 : HasDerivAt (fun l : ℝ => -((l : ℂ) * z) ^ 2 * (t : ℂ) ^ 2)
          (-(2 * l * z ^ 2) * (t : ℂ) ^ 2) l := by
        have := ((((hasDerivAt_id l).ofReal_comp).mul_const z).pow 2).neg.mul_const
          ((t : ℂ) ^ 2)
        refine this.congr_deriv ?_
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        simp only [id, ofReal_one, one_mul, Nat.cast_ofNat]
        ring
      refine (h1.cexp.div_const ((t : ℂ) ^ 2 + 1)).congr_deriv ?_
      have := sq_ofReal_add_one_ne_zero t
      simp only [hF']
      field_simp
      ring
  have hF'int : ∀ l₀ : ℝ, 0 < l₀ → ∫ t in Ioi (0 : ℝ), F' l₀ t =
      -(2 * l₀ * z ^ 2) * (((√π : ℝ) : ℂ) / (2 * (l₀ * z)) - J l₀) := by
    intro l₀ hl₀
    have hw := abs_im_lt_re_ofReal_mul hz hl₀
    simp only [hF']
    rw [integral_const_mul, integral_sub (integrable_exp_neg_sq_mul_sq hw).integrableOn
      (hGint l₀), integral_gauss_rot hw]
  set Φ : ℝ → ℂ := fun l => cexp (-((l : ℂ) * z) ^ 2) * J l + √π * erfPrim (l * z) with hΦ
  have hin : ∀ l : ℝ, HasDerivAt (fun l : ℝ => (l : ℂ) * z) z l := fun l => by
    simpa using ((hasDerivAt_id l).ofReal_comp).mul_const z
  have hΦd : ∀ l : ℝ, 0 < l → HasDerivAt Φ 0 l := by
    intro l hl
    have hE : HasDerivAt (fun l : ℝ => cexp (-((l : ℂ) * z) ^ 2))
        (cexp (-((l : ℂ) * z) ^ 2) * (-(2 * l * z ^ 2))) l := by
      have := ((hin l).pow 2).neg.cexp
      refine this.congr_deriv ?_
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      simp only [Nat.cast_ofNat, Pi.neg_apply, Pi.pow_apply]
      ring
    have h := (hE.mul (hJd l hl)).add (((hasDerivAt_erfPrim _).comp l (hin l)).const_mul
      ((√π : ℝ) : ℂ))
    refine h.congr_deriv ?_
    rw [hF'int l hl]
    have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    field_simp
    ring
  have hΦc : Continuous Φ := by
    simp only [hΦ]
    exact (by fun_prop : Continuous fun l : ℝ => cexp (-((l : ℂ) * z) ^ 2)).mul hJc |>.add
      (continuous_const.mul ((Differentiable.continuous fun w =>
        (hasDerivAt_erfPrim w).differentiableAt).comp (by fun_prop)))
  have h01 : Φ 1 = Φ 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦc.continuousOn
      (fun l hl => hΦd l hl.1) (intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_const, smul_zero] at this
    exact sub_eq_zero.1 this.symm
  have hΦ0 : Φ 0 = π / 2 := by
    simp only [hΦ, hJ, ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Complex.exp_zero, one_mul, erfPrim_zero, mul_zero, add_zero]
    have h := integral_Ioi_inv_one_add_sq (i := 0)
    rw [Real.arctan_zero, sub_zero] at h
    have : ∫ t in Ioi (0 : ℝ), (1 : ℂ) / ((t : ℂ) ^ 2 + 1) =
        ((∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; funext t; push_cast; ring
    rw [this, h]
    push_cast
    ring
  have hΦ1 : Φ 1 = cexp (-z ^ 2) * (∫ t in Ioi (0 : ℝ), cexp (-z ^ 2 * t ^ 2) / (t ^ 2 + 1)) +
      √π * erfPrim z := by
    simp [hΦ, hJ]
  rw [h01, hΦ0] at hΦ1
  rw [dlmf_7_2_2, erf_eq]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hq : (π : ℂ) / 2 * (2 / ((√π : ℝ) : ℂ)) = ((√π : ℝ) : ℂ) := by
    rw [← sqrt_pi_sq_complex]; field_simp
  linear_combination (-1 : ℂ) * hΦ1 + erfPrim z * hq

/-- **7.7.1**: `erfc z = (2/π) e^{−z²} ∫_0^∞ e^{−z²t²}/(t²+1) dt`, `|ph z| ≤ π/4`. -/
theorem dlmf_7_7_1 {z : ℂ} (hz : |arg z| ≤ π / 4) :
    erfc z = 2 / π * cexp (-z ^ 2) * ∫ t in Ioi (0 : ℝ), cexp (-z ^ 2 * t ^ 2) / (t ^ 2 + 1) := by
  have hle := abs_im_le_re_of_abs_arg_le hz
  set I : ℂ → ℂ := fun w => ∫ t in Ioi (0 : ℝ), cexp (-w ^ 2 * t ^ 2) / (t ^ 2 + 1) with hI
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsq : ∀ ε : ℝ, 0 < ε → 0 ≤ ((z + ε) ^ 2).re := by
    intro ε hε
    have : ((z + ε) ^ 2).re = (z.re + ε) ^ 2 - z.im ^ 2 := by
      rw [sq, Complex.mul_re]; simp; ring
    rw [this]
    nlinarith [abs_nonneg z.im, sq_abs z.im, abs_le.1 hle]
  have hz' : Tendsto (fun ε : ℝ => z + ε) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun ε : ℝ => z + ε) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ))) :=
      (by fun_prop : Continuous fun ε : ℝ => z + ε).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hIlim : Tendsto (fun ε : ℝ => I (z + ε)) (𝓝[>] 0) (𝓝 (I z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => (1 + t ^ 2)⁻¹)
      (Eventually.of_forall fun ε => (continuous_gauss_div _).aestronglyMeasurable) ?_
      integrable_inv_one_add_sq.integrableOn (ae_of_all _ fun t => ?_)
    · filter_upwards [hpos] with ε hε
      exact ae_of_all _ fun t => norm_gauss_div_le (hsq ε hε) t
    · exact ((by fun_prop : Continuous fun w : ℂ =>
        cexp (-w ^ 2 * (t : ℂ) ^ 2) / ((t : ℂ) ^ 2 + 1)).tendsto z).comp hz'
  have hR : Tendsto (fun ε : ℝ => 2 / π * cexp (-(z + ε) ^ 2) * I (z + ε)) (𝓝[>] 0)
      (𝓝 (2 / π * cexp (-z ^ 2) * I z)) :=
    ((((by fun_prop : Continuous fun w : ℂ => 2 / π * cexp (-w ^ 2)).tendsto z).comp hz').mul
      hIlim)
  have hL : Tendsto (fun ε : ℝ => erfc (z + ε)) (𝓝[>] 0) (𝓝 (erfc z)) :=
    (dlmf_7_2_i_erfc_entire.continuous.tendsto z).comp hz'
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [hpos] with ε hε
  have hlt : |(z + ε).im| < (z + ε).re := by
    simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re]
    linarith
  have h := dlmf_7_7_1_of_lt hlt
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [hI]
  rw [mul_assoc, h]
  field_simp

end Azurite.DLMF
