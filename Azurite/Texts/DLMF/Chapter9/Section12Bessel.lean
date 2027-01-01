/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8Bessel
public import Azurite.Texts.DLMF.Chapter9.Section10StieltjesBi
public import Azurite.Texts.DLMF.Chapter9.Section11Square
public import Azurite.Texts.DLMF.Chapter9.Section12
public import Azurite.Texts.DLMF.Chapter10.Section21Cross
public import Azurite.Texts.DLMF.Chapter5.Section12

@[expose] public section

/-!
# DLMF 9.12.22–9.12.23: Scorer functions as integrals of `K_{1/3}`

By 9.6.15 with `t = ⅔(xv)^{3/2}`, the right side of 9.12.22 at `z = x > 0` is `(3/π)∫₀^∞ Ai(xv)/(1 + v³) dv`
(`integral_third_eq`). `W(x) = 3∫₀^∞ Ai(xv)/(1 + v³) dv` satisfies `W″ + xW = 3x∫₀^∞ Ai(xv) dv = 1` and has
`W(0+) = 2πBi(0)/3`, `W′(0+) = −2πBi′(0)/3`, as has `πHi(−x)`; the difference is a solution of `w″ = −xw` with zero data
at `0`, hence `0` (`three_mul_scU`). Both sides of **9.12.22** are analytic in `|ph z| < ⅓π`
(`dlmf_9_12_22`).

For **9.12.23** let `ph z → ⅓π` with `|z| = x`: `ζ² → −ξ²`, and the Sokhotski–Plemelj limit (`plemelj_tendsto`)
gives `Hi(xe^{−2πi/3})`; `Gi(x) = e^{πi/3}Hi(xe^{−2πi/3}) − iAi(x)` (9.12.13), and the real part is the principal value.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Constants -/

theorem integral_rpow_div_one_add {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∫ w in Ioi (0 : ℝ), w ^ (a - 1) / (1 + w) = π / Real.sin (π * a) := by
  have h := dlmf_5_12_3 (a := (a : ℂ)) (b := ((1 - a : ℝ) : ℂ)) (by simpa using h0)
    (by simpa using h1)
  rw [dlmfBeta] at h
  have hab : (a : ℂ) + ((1 - a : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; ring
  have hc : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) / (1 + (t : ℂ)) ^ ((a : ℂ) + ((1 - a : ℝ) : ℂ)) =
      ((∫ w in Ioi (0 : ℝ), w ^ (a - 1) / (1 + w) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have e1 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]; push_cast; ring_nf
    rw [e1, hab, ofReal_one, cpow_one]; push_cast; ring
  rw [hc, hab, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one] at h
  have h' : ∫ w in Ioi (0 : ℝ), w ^ (a - 1) / (1 + w) = Real.Gamma a * Real.Gamma (1 - a) / 1 := by
    exact_mod_cast h
  rw [h', div_one, Real.Gamma_mul_Gamma_one_sub]

/-- `∫₀^∞ dv/(1 + v³) = ∫₀^∞ v dv/(1 + v³) = 2π/(3√3)`. -/
theorem integral_one_div_one_add_cube :
    ∫ v in Ioi (0 : ℝ), 1 / (1 + v ^ 3) = 2 * π / (3 * √3) ∧
      ∫ v in Ioi (0 : ℝ), v / (1 + v ^ 3) = 2 * π / (3 * √3) := by
  have h3 : ∀ v : ℝ, v ^ (3 : ℝ) = v ^ 3 := fun v => by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ∀ v : ℝ, v ^ (3 - 1 : ℝ) = v ^ 2 := fun v => by
    rw [show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have key : ∀ (a : ℝ) (j : ℕ), a = (j + 1 : ℝ) / 3 → 0 < a → a < 1 →
      ∫ v in Ioi (0 : ℝ), v ^ j / (1 + v ^ 3) = 1 / 3 * (π / Real.sin (π * a)) := fun a j ha h0 h1 => by
    rw [← integral_rpow_div_one_add h0 h1, ← integral_const_mul,
      ← integral_comp_rpow_Ioi_of_pos (g := fun w => 1 / 3 * (w ^ (a - 1) / (1 + w))) (p := 3) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : (0 : ℝ) < v := hv
    have e : v ^ 2 * (v ^ (3 : ℝ)) ^ (a - 1) = v ^ j := by
      rw [← Real.rpow_mul hv0.le, ← Real.rpow_natCast, ← Real.rpow_add hv0, ← Real.rpow_natCast, ha]
      congr 1; push_cast; ring
    simp only [smul_eq_mul]
    rw [h2, ← e, h3]; ring
  have s1 : Real.sin (π * (1 / 3)) = √3 / 2 := by
    rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three]
  have s2 : Real.sin (π * (2 / 3)) = √3 / 2 := by
    rw [show π * (2 / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  constructor
  · have h := key (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_zero] at h
    rw [h, s1]; field_simp
  · have h := key (2 / 3) 1 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_one] at h
    rw [h, s2]; field_simp

theorem integrableOn_one_div_one_add_cube :
    IntegrableOn (fun v : ℝ => 1 / (1 + v ^ 3)) (Ioi 0) ∧
      IntegrableOn (fun v : ℝ => v / (1 + v ^ 3)) (Ioi 0) := by
  obtain ⟨h1, h2⟩ := integral_one_div_one_add_cube
  have h : 2 * π / (3 * √3) ≠ 0 := by have := Real.pi_pos; positivity
  exact ⟨Integrable.of_integral_ne_zero (by rw [h1]; exact h),
    Integrable.of_integral_ne_zero (by rw [h2]; exact h)⟩

/-! ### The function `∫₀^∞ Ai(xv)/(1 + v³) dv` -/

/-- `∫₀^∞ Ai(xv)/(1 + v³) dv`. -/
noncomputable def scU (x : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), Airy.Ai (x * v) / (1 + v ^ 3)

/-- `∫₀^∞ v Ai′(xv)/(1 + v³) dv`. -/
noncomputable def scU1 (x : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), v * Airy.AiD (x * v) / (1 + v ^ 3)

theorem one_add_cube_pos {v : ℝ} (hv : 0 < v) : 0 < 1 + v ^ 3 := by positivity

/-- Domination: `|p(v)φ(uv)/(1 + v³)| ≤ Me^{−xv/4}` for `u > x/2`, `0 ≤ p ≤ 1 + v³`, `φ` exponentially decaying. -/
theorem scU_bound {φ : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u : ℝ, 0 ≤ u → |φ u| ≤ M * Real.exp (-u / 2))
    {x u v p : ℝ} (hx : 0 < x) (hu : x / 2 < u) (hv : 0 < v) (hp0 : 0 ≤ p) (hp : p ≤ 1 + v ^ 3) :
    ‖p * φ (u * v) / (1 + v ^ 3)‖ ≤ M * Real.exp (-(x / 4) * v) := by
  have hc := one_add_cube_pos hv
  have hu0 : 0 < u := by linarith
  have h1 := hM (u * v) (by positivity)
  have h2 : Real.exp (-(u * v) / 2) ≤ Real.exp (-(x / 4) * v) := Real.exp_le_exp.2 (by nlinarith)
  rw [norm_div, norm_mul, Real.norm_of_nonneg hp0, Real.norm_of_nonneg hc.le, Real.norm_eq_abs, div_le_iff₀ hc]
  calc p * |φ (u * v)| ≤ (1 + v ^ 3) * (M * Real.exp (-(x / 4) * v)) := by
        refine mul_le_mul hp (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) (abs_nonneg _) hc.le
    _ = _ := by ring

theorem integrableOn_scU_bound (M : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v => M * Real.exp (-(x / 4) * v)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < x / 4)).const_mul M

theorem le_one_add_cube {v : ℝ} (hv : 0 < v) : v ≤ 1 + v ^ 3 ∧ v ^ 2 ≤ 1 + v ^ 3 := by
  constructor <;> nlinarith [sq_nonneg (v - 1), sq_nonneg v, mul_pos hv hv, mul_nonneg hv.le (sq_nonneg (v - 1))]

theorem hasDerivAt_scU {x : ℝ} (hx : 0 < x) :
    HasDerivAt scU (scU1 x) x ∧ HasDerivAt scU1 (1 / 3 - x * scU x) x := by
  obtain ⟨A, hA0, hA⟩ := expDecay_airyAi.bound 0
  obtain ⟨B, hB0, hB⟩ := expDecay_airyAiD.bound 0
  obtain ⟨C, hC0, hC⟩ := expDecay_mul_airyAi.bound 0
  rw [neg_zero] at hA hB hC
  have cA : Continuous Airy.Ai := expDecay_airyAi.1
  have cB : Continuous Airy.AiD := expDecay_airyAiD.1
  have hden : ∀ v ∈ Ioi (0 : ℝ), (1 + v ^ 3 : ℝ) ≠ 0 := fun v hv => (one_add_cube_pos hv).ne'
  have mA : ∀ u : ℝ, AEStronglyMeasurable (fun v => Airy.Ai (u * v) / (1 + v ^ 3)) (volume.restrict (Ioi 0)) :=
    fun u => (ContinuousOn.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable measurableSet_Ioi
  have mB : ∀ u : ℝ, AEStronglyMeasurable (fun v => v * Airy.AiD (u * v) / (1 + v ^ 3))
      (volume.restrict (Ioi 0)) :=
    fun u => (ContinuousOn.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable measurableSet_Ioi
  have mC : ∀ u : ℝ, AEStronglyMeasurable (fun v => v ^ 2 * (u * v * Airy.Ai (u * v)) / (1 + v ^ 3))
      (volume.restrict (Ioi 0)) :=
    fun u => (ContinuousOn.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable measurableSet_Ioi
  have hhalf : x / 2 < x := by linarith
  have bA : ∀ u : ℝ, x / 2 < u → ∀ v : ℝ, 0 < v → ‖Airy.Ai (u * v) / (1 + v ^ 3)‖ ≤
      A * Real.exp (-(x / 4) * v) := fun u hu v hv => by
    have := scU_bound hA0 hA hx hu hv zero_le_one (by linarith [pow_pos hv 3])
    rwa [one_mul] at this
  have bB : ∀ u : ℝ, x / 2 < u → ∀ v : ℝ, 0 < v → ‖v * Airy.AiD (u * v) / (1 + v ^ 3)‖ ≤
      B * Real.exp (-(x / 4) * v) := fun u hu v hv => scU_bound hB0 hB hx hu hv hv.le (le_one_add_cube hv).1
  have bC : ∀ u : ℝ, x / 2 < u → ∀ v : ℝ, 0 < v → ‖v ^ 2 * (u * v * Airy.Ai (u * v)) / (1 + v ^ 3)‖ ≤
      C * Real.exp (-(x / 4) * v) := fun u hu v hv =>
    scU_bound (φ := fun u => u * Airy.Ai u) hC0 hC hx hu hv (by positivity) (le_one_add_cube hv).2
  have iA : IntegrableOn (fun v => Airy.Ai (x * v) / (1 + v ^ 3)) (Ioi 0) :=
    (integrableOn_scU_bound A hx).mono' (mA x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => bA x hhalf v hv)
  have iB : IntegrableOn (fun v => v * Airy.AiD (x * v) / (1 + v ^ 3)) (Ioi 0) :=
    (integrableOn_scU_bound B hx).mono' (mB x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => bB x hhalf v hv)
  have iC : IntegrableOn (fun v => v ^ 2 * (x * v * Airy.Ai (x * v)) / (1 + v ^ 3)) (Ioi 0) :=
    (integrableOn_scU_bound C hx).mono' (mC x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => bC x hhalf v hv)
  have hlin : ∀ u v : ℝ, HasDerivAt (fun u => u * v) v u := fun u v => by
    simpa using (hasDerivAt_id u).mul_const v
  constructor
  · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun x v => Airy.Ai (x * v) / (1 + v ^ 3)) (F' := fun x v => v * Airy.AiD (x * v) / (1 + v ^ 3))
      (s := Ioi (x / 2)) (Ioi_mem_nhds hhalf) (Eventually.of_forall mA) iA (mB x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv u hu => bB u hu v hv)
      (integrableOn_scU_bound B hx) (Eventually.of_forall fun v u _ => ?_)).2
    exact (((Airy.hasDerivAt_Ai (u * v)).comp u (hlin u v)).div_const (1 + v ^ 3)).congr_deriv (by ring)
  · have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun x v => v * Airy.AiD (x * v) / (1 + v ^ 3))
      (F' := fun x v => v ^ 2 * (x * v * Airy.Ai (x * v)) / (1 + v ^ 3))
      (s := Ioi (x / 2)) (Ioi_mem_nhds hhalf) (Eventually.of_forall mB) iB (mC x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv u hu => bC u hu v hv)
      (integrableOn_scU_bound C hx) (Eventually.of_forall fun v u _ => ?_)).2
    · refine h.congr_deriv ?_
      have e1 : ∫ v in Ioi (0 : ℝ), Airy.Ai (x * v) = x⁻¹ * (1 / 3) := by
        have := integral_comp_mul_left_Ioi (fun u => Airy.Ai u) 0 hx
        rwa [mul_zero, dlmf_9_10_11_pos, smul_eq_mul] at this
      rw [eq_sub_iff_add_eq, scU, ← integral_const_mul, ← integral_add iC (iA.const_mul x)]
      have e2 : ∀ v ∈ Ioi (0 : ℝ), v ^ 2 * (x * v * Airy.Ai (x * v)) / (1 + v ^ 3) +
          x * (Airy.Ai (x * v) / (1 + v ^ 3)) = x * Airy.Ai (x * v) := fun v hv => by
        have := hden v hv
        field_simp; ring
      rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul, e1]
      field_simp
    · exact ((((Airy.hasDerivAt_AiD (u * v)).comp u (hlin u v)).const_mul v).div_const (1 + v ^ 3)).congr_deriv (by ring)

theorem tendsto_scU_zero :
    Tendsto scU (𝓝[>] 0) (𝓝 (Airy.Ai 0 * (2 * π / (3 * √3)))) ∧
      Tendsto scU1 (𝓝[>] 0) (𝓝 (Airy.AiD 0 * (2 * π / (3 * √3)))) := by
  obtain ⟨A, hA0, hA⟩ := expDecay_airyAi.bound 0
  obtain ⟨B, hB0, hB⟩ := expDecay_airyAiD.bound 0
  rw [neg_zero] at hA hB
  have cA : Continuous Airy.Ai := expDecay_airyAi.1
  have cB : Continuous Airy.AiD := expDecay_airyAiD.1
  obtain ⟨i0, i1⟩ := integrableOn_one_div_one_add_cube
  obtain ⟨c0, c1⟩ := integral_one_div_one_add_cube
  have hden : ∀ v ∈ Ioi (0 : ℝ), (1 + v ^ 3 : ℝ) ≠ 0 := fun v hv => (one_add_cube_pos hv).ne'
  have hle : ∀ {φ : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ u : ℝ, 0 ≤ u → |φ u| ≤ M * Real.exp (-u / 2)) →
      ∀ u : ℝ, 0 ≤ u → |φ u| ≤ M := fun hM h u hu =>
    (h u hu).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.2 (by linarith)))
  constructor
  · rw [← c0, ← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun v => A * (1 / (1 + v ^ 3)))
      (Eventually.of_forall fun x => (ContinuousOn.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable
        measurableSet_Ioi) ?_ (i0.const_mul A) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hx0 : (0 : ℝ) < x := hx
      have hv0 : (0 : ℝ) < v := hv
      have hc := one_add_cube_pos hv0
      rw [norm_div, Real.norm_of_nonneg hc.le, Real.norm_eq_abs, mul_one_div]
      exact div_le_div_of_nonneg_right (hle hA0 hA _ (by positivity)) hc.le
    · refine Eventually.of_forall fun v => ?_
      have := ((by fun_prop : Continuous fun x : ℝ => Airy.Ai (x * v) / (1 + v ^ 3)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa only [zero_mul, mul_one_div] using this
  · rw [← c1, ← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun v => B * (v / (1 + v ^ 3)))
      (Eventually.of_forall fun x => (ContinuousOn.div (by fun_prop) (by fun_prop) hden).aestronglyMeasurable
        measurableSet_Ioi) ?_ (i1.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hx0 : (0 : ℝ) < x := hx
      have hv0 : (0 : ℝ) < v := hv
      have hc := one_add_cube_pos hv0
      rw [norm_div, norm_mul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hv0.le, Real.norm_eq_abs,
        ← mul_div_assoc, mul_comm B]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hle hB0 hB _ (by positivity)) hv0.le) hc.le
    · refine Eventually.of_forall fun v => ?_
      have := ((by fun_prop : Continuous fun x : ℝ => v * Airy.AiD (x * v) / (1 + v ^ 3)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_mul] at this
      rwa [show v * Airy.AiD 0 / (1 + v ^ 3) = Airy.AiD 0 * (v / (1 + v ^ 3)) by ring] at this

theorem airyBi_BiD_zero_real : Airy.Bi 0 = √3 * Airy.Ai 0 ∧ Airy.BiD 0 = -(√3 * Airy.AiD 0) := by
  constructor
  · simp [Airy.Bi, Airy.Ai]
  · simp [Airy.BiD, Airy.AiD]

/-- `3∫₀^∞ Ai(xv)/(1 + v³) dv = πHi(−x)`, `x > 0`. -/
theorem three_mul_scU {x : ℝ} (hx : 0 < x) : ((3 * scU x : ℝ) : ℂ) = π * scorerHi (-x) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set D : ℝ → ℂ := fun x => ((3 * scU x : ℝ) : ℂ) - π * scorerHi (-x) with hD
  set E : ℝ → ℂ := fun x => ((3 * scU1 x : ℝ) : ℂ) + π * scorerHiD (-x) with hE
  have hneg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (-x : ℂ)) (-1) x := fun x => by
    simpa using ((hasDerivAt_id (x : ℂ)).neg).comp_ofReal
  have dD : ∀ x : ℝ, 0 < x → HasDerivAt D (E x) x := fun x hx => by
    refine ((((hasDerivAt_scU hx).1.const_mul 3).ofReal_comp).sub
      (((hasDerivAt_scorerHi (-x)).comp x (hneg x)).const_mul (π : ℂ))).congr_deriv ?_
    simp only [hE]; ring
  have dE : ∀ x : ℝ, 0 < x → HasDerivAt E (-(x * D x)) x := fun x hx => by
    refine ((((hasDerivAt_scU hx).2.const_mul 3).ofReal_comp).add
      (((hasDerivAt_scorerHiD (-x)).comp x (hneg x)).const_mul (π : ℂ))).congr_deriv ?_
    simp only [hD]; push_cast; field_simp; ring
  have s3 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have s32 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := ofReal_sqrt3_sq
  obtain ⟨b0, b1⟩ := airyBi_BiD_zero_real
  have cn : Tendsto (fun x : ℝ => (-x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun x : ℝ => (-x : ℂ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have a0 : ∀ {f g : ℂ → ℂ}, HasDerivAt f (g 0) 0 → Tendsto (fun x : ℝ => f (-x)) (𝓝[>] 0) (𝓝 (f 0)) :=
    fun h => h.continuousAt.tendsto.comp cn
  have lD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((continuous_ofReal.tendsto _).comp (tendsto_scU_zero.1.const_mul 3)).sub
      ((a0 (hasDerivAt_scorerHi 0)).const_mul (π : ℂ))
    refine h1.mono_right (le_of_eq (congrArg 𝓝 ?_))
    · have hB : airyBi 0 = ((√3 * Airy.Ai 0 : ℝ) : ℂ) := by rw [← b0, ← airyBi_ofReal]; simp
      rw [scorerHi_zero, hB]; push_cast; field_simp
      linear_combination (-(2 * Airy.Ai 0 * π) : ℂ) * s32
  have lE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((continuous_ofReal.tendsto _).comp (tendsto_scU_zero.2.const_mul 3)).add
      ((a0 (hasDerivAt_scorerHiD 0) (g := fun z => z * scorerHi z + 1 / π)).const_mul (π : ℂ))
    refine h1.mono_right (le_of_eq (congrArg 𝓝 ?_))
    · have hB : airyBiD 0 = ((-(√3 * Airy.AiD 0) : ℝ) : ℂ) := by rw [← b1, ← airyBiD_ofReal]; simp
      rw [scorerHiD_zero, hB]; push_cast; field_simp
      linear_combination (-(2 * Airy.AiD 0 * π) : ℂ) * s32
  -- Wronskians with solutions `y(−x)` of the homogeneous equation
  have hw : ∀ {f g : ℂ → ℂ}, (∀ z, HasDerivAt f (g z) z) → (∀ z, HasDerivAt g (z * f z) z) →
      ∀ x : ℝ, 0 < x → D x * g (-x) + E x * f (-x) = 0 := fun {f g} hf hg x hx => by
    refine eq_of_deriv_zero_Ioi (g := fun x : ℝ => D x * g (-x) + E x * f (-x)) (fun y hy => ?_) ?_ hx
    · refine (((dD y hy).mul ((hg (-y)).comp y (hneg y))).add
        ((dE y hy).mul ((hf (-y)).comp y (hneg y)))).congr_deriv ?_
      simp only [Function.comp]; ring
    · have := (lD.mul ((hg 0).continuousAt.tendsto.comp cn)).add (lE.mul ((hf 0).continuousAt.tendsto.comp cn))
      simpa only [zero_mul, add_zero, Function.comp_apply] using this
  have w1 := hw hasDerivAt_airyAi hasDerivAt_airyAiD x hx
  have w2 := hw hasDerivAt_airyBi hasDerivAt_airyBiD x hx
  have hW := dlmf_9_2_7 (-x : ℂ)
  have h0 : D x * (1 / π) = 0 := by
    rw [← hW]; linear_combination airyAi (-x) * w2 - airyBi (-x) * w1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (one_div_ne_zero hπ))

/-! ### 9.12.22 -/

/-- 9.6.15 on the positive axis: `K_{1/3}(⅔u^{3/2}) = π(3/u)^{1/2}Ai(u)`. -/
theorem besselKr_airyXi {u : ℝ} (hu : 0 < u) :
    besselKr (1 / 3) (airyXi u) = π * (3 / u) ^ (1 / 2 : ℝ) * Airy.Ai u := by
  have h := (dlmf_9_6_15 (ofReal_ne_zero.2 (airyXi_pos hu).ne')).1
  rw [airyZOf_airyXi hu, airyAi_ofReal, show (3 / (u : ℂ)) = ((3 / u : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity)] at h
  rw [besselKr, show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by push_cast; rfl, h, ← ofReal_mul, ← ofReal_mul, ofReal_re]

theorem airyXi_sq {u : ℝ} (hu : 0 < u) : airyXi u ^ 2 = 4 / 9 * u ^ 3 := by
  have hs : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by rw [← Real.rpow_add hu]; norm_num
  rw [airyXi_eq_mul hu]; linear_combination (4 / 9 * u ^ 2) * hs

theorem airyXi_image {x : ℝ} (hx : 0 < x) : (fun v => airyXi (x * v)) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩; exact airyXi_pos (mul_pos hx hv)
  · intro ht
    have ht0 : (0 : ℝ) < t := ht
    refine ⟨x⁻¹ * (3 / 2 * t) ^ (2 / 3 : ℝ), mem_Ioi.2 (by positivity), ?_⟩
    simp only
    rw [mul_inv_cancel_left₀ hx.ne', airyXi, ← Real.rpow_mul (by positivity)]; norm_num; ring

/-- `4x²/(3^{3/2}π²)·∫₀^∞ K_{1/3}(t)/(ζ² + t²) dt = (3/π)∫₀^∞ Ai(xv)/(1 + v³) dv`, `x > 0`, `ζ = ⅔x^{3/2}`. -/
theorem integral_third_eq {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), besselKr (1 / 3) t / (4 / 9 * x ^ 3 + t ^ 2) = 9 * √3 * π / (4 * x ^ 2) * scU x := by
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v => airyXi (x * v)) ((x * v) ^ (1 / 2 : ℝ) * x) (Ioi 0) v :=
    fun v hv => ((hasDerivAt_airyXi (mul_pos hx hv)).comp v
      (by simpa using (hasDerivAt_id v).const_mul x)).hasDerivWithinAt
  have hinj : InjOn (fun v => airyXi (x * v)) (Ioi 0) := by
    have hm : StrictMonoOn (fun v => airyXi (x * v)) (Ioi 0) := fun a ha b _ hab => by
      have ha0 : (0 : ℝ) < a := ha
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) (mul_lt_mul_of_pos_left hab hx)
        (by norm_num)) (by norm_num)
    exact hm.injOn
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj
    (fun t => besselKr (1 / 3) t / (4 / 9 * x ^ 3 + t ^ 2))
  rw [airyXi_image hx] at h
  rw [h, scU, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  have hu : 0 < x * v := mul_pos hx hv0
  have hc := one_add_cube_pos hv0
  have e : (3 / (x * v)) ^ (1 / 2 : ℝ) = √3 / (x * v) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow (by norm_num) hu.le, ← Real.sqrt_eq_rpow 3]
  have hs := Real.rpow_pos_of_pos hu (1 / 2)
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), besselKr_airyXi hu, airyXi_sq hu, e]
  generalize (x * v) ^ (1 / 2 : ℝ) = s at *
  rw [show 4 / 9 * x ^ 3 + 4 / 9 * (x * v) ^ 3 = 4 / 9 * x ^ 3 * (1 + v ^ 3) by ring]
  field_simp

theorem integrableOn_besselKr_third : IntegrableOn (besselKr (1 / 3)) (Ioi 0) := by
  obtain ⟨C, q, hC, hq0, hq1, h⟩ := exists_norm_besselK_ofReal_le (ν := ((1 / 3 : ℝ) : ℂ))
    (by rw [ofReal_re, abs_of_pos] <;> norm_num)
  have hg := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -q) (p := 1) (b := 1 / 2) (by linarith) one_pos
    (by norm_num)).const_mul C
  refine hg.mono' ((continuousOn_besselKr _).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h1 := h y hy
  rw [← besselKr_eq _ hy, norm_real] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_one]; ring_nf

/-- `G(c) = ∫₀^∞ K_{1/3}(t)/(c + t²) dt`, `c ∉ (−∞, 0]`. -/
noncomputable def thirdG (c : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (besselKr (1 / 3) t : ℂ) / (c + (t : ℂ) ^ 2)

theorem differentiableOn_thirdG : DifferentiableOn ℂ thirdG slitPlane := by
  have hne : ∀ c ∈ slitPlane, ∀ t : ℝ, c + (t : ℂ) ^ 2 ≠ 0 := fun c hc t h => by
    have : c = ((-(t ^ 2) : ℝ) : ℂ) := by push_cast; linear_combination h
    rw [this, Complex.ofReal_mem_slitPlane] at hc
    nlinarith [sq_nonneg t]
  have hKc : ContinuousOn (fun t : ℝ => (besselKr (1 / 3) t : ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn (continuousOn_besselKr _)
  refine differentiableOn_integral_of_holo (F := fun c (t : ℝ) => (besselKr (1 / 3) t : ℂ) / (c + (t : ℂ) ^ 2))
    (F' := fun c (t : ℝ) => -((besselKr (1 / 3) t : ℂ) / (c + (t : ℂ) ^ 2) ^ 2))
    (fun c hc => (hKc.div (by fun_prop) fun t _ => hne c hc t).aestronglyMeasurable measurableSet_Ioi)
    (fun c hc => (hKc.div (by fun_prop) fun t _ => pow_ne_zero 2 (hne c hc t)).neg.aestronglyMeasurable
      measurableSet_Ioi) ?_
  intro c₀ hc₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_slitPlane c₀ hc₀
  have hlow : ∀ t : ℝ, δ ≤ ‖c₀ + (t : ℂ) ^ 2‖ := fun t => by
    by_contra h
    push Not at h
    have hm : ((-(t ^ 2) : ℝ) : ℂ) ∈ Metric.ball c₀ δ := by
      rw [mem_ball_iff_norm']
      rwa [show c₀ - ((-(t ^ 2) : ℝ) : ℂ) = c₀ + (t : ℂ) ^ 2 by push_cast; ring]
    have := hball hm
    rw [Complex.ofReal_mem_slitPlane] at this
    nlinarith [sq_nonneg t]
  have hlow2 : ∀ c ∈ Metric.closedBall c₀ (2 * (δ / 4)), ∀ t : ℝ, δ / 2 ≤ ‖c + (t : ℂ) ^ 2‖ := fun c hc t => by
    have h1 := hlow t
    have h2 : ‖c₀ + (t : ℂ) ^ 2‖ ≤ ‖c + (t : ℂ) ^ 2‖ + ‖c - c₀‖ := by
      have := norm_sub_le (c + (t : ℂ) ^ 2) (c - c₀)
      rwa [show c + (t : ℂ) ^ 2 - (c - c₀) = c₀ + (t : ℂ) ^ 2 by ring] at this
    rw [mem_closedBall_iff_norm] at hc
    linarith
  refine ⟨δ / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball,
    fun t => besselKr (1 / 3) t / (δ / 2), integrableOn_besselKr_third.div_const _, ?_, ?_⟩
  · refine Eventually.of_forall fun t c hc => ?_
    have h0 : c + (t : ℂ) ^ 2 ≠ 0 := fun h => by
      have := hlow2 c hc t; rw [h, norm_zero] at this; linarith
    refine ((hasDerivAt_const c (besselKr (1 / 3) t : ℂ)).div ((hasDerivAt_id c).add_const ((t : ℂ) ^ 2))
      h0).congr_deriv ?_
    simp only [id]; field_simp; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c hc
    have hK := (besselKr_pos (1 / 3) ht).le
    rw [norm_div, norm_real, Real.norm_of_nonneg hK]
    exact div_le_div_of_nonneg_left hK (by positivity) (hlow2 c hc t)

/-- 9.12.22 with `z = eʷ`, `|ℑw| < ⅓π`. -/
theorem scorerHi_neg_eq_thirdG {w : ℂ} (hw : |w.im| < π / 3) :
    scorerHi (-cexp w) = 4 * cexp w ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2) * thirdG (4 / 9 * cexp w ^ 3) := by
  set T : Set ℂ := {w | |w.im| < π / 3} with hT
  have hTo : IsOpen T := isOpen_lt (by fun_prop) continuous_const
  have hTc : Convex ℝ T := by
    have : T = {w | -(π / 3) < w.im} ∩ {w | w.im < π / 3} := by ext w; simp [hT, abs_lt]
    rw [this]; exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hc : ∀ w ∈ T, 4 / 9 * cexp w ^ 3 ∈ slitPlane := fun w hw => by
    have hw' := abs_lt.1 (show |w.im| < π / 3 from hw)
    have e : 4 / 9 * cexp w ^ 3 = ((4 / 9 : ℝ) : ℂ) * cexp (3 * w) := by
      rw [← Complex.exp_natCast_mul]; push_cast; ring
    have h3 : (3 * w).im = 3 * w.im := by simp
    rw [e, Complex.mem_slitPlane_iff_arg, arg_ofReal_mul (by norm_num) _, ← log_im, Complex.log_exp
      (by rw [h3]; linarith) (by rw [h3]; linarith), h3]
    exact ⟨by linarith, mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) (Complex.exp_ne_zero _)⟩
  have hdiff : Differentiable ℂ scorerHi := fun z => (hasDerivAt_scorerHi z).differentiableAt
  have dL : DifferentiableOn ℂ (fun w => scorerHi (-cexp w)) T :=
    (hdiff.comp (by fun_prop : Differentiable ℂ fun w => -cexp w)).differentiableOn
  have dR : DifferentiableOn ℂ (fun w => 4 * cexp w ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2) *
      thirdG (4 / 9 * cexp w ^ 3)) T :=
    (by fun_prop : Differentiable ℂ fun w => 4 * cexp w ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2)).differentiableOn.mul
      (differentiableOn_thirdG.comp (by fun_prop : Differentiable ℂ fun w => 4 / 9 * cexp w ^ 3).differentiableOn hc)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (dL.analyticOnNhd hTo) (dR.analyticOnNhd hTo)
    hTc.isPreconnected (z₀ := ((0 : ℝ) : ℂ)) (by simp [hT, Real.pi_pos]) (frequently_real_near 0 fun u _ => ?_) hw
  have hx := Real.exp_pos u
  have h1 := three_mul_scU hx
  have h2 := integral_third_eq hx
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have s3 := ofReal_sqrt3_ne
  have h3 : thirdG (4 / 9 * cexp u ^ 3) =
      ((9 * √3 * π / (4 * Real.exp u ^ 2) * scU (Real.exp u) : ℝ) : ℂ) := by
    rw [← h2, thirdG, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; push_cast; rfl
  rw [h3]
  have hE : cexp u = ((Real.exp u : ℝ) : ℂ) := by push_cast; rfl
  have hE0 : cexp u ≠ 0 := Complex.exp_ne_zero _
  rw [← hE] at h1
  push_cast at h1 ⊢
  field_simp
  linear_combination (-3 : ℂ) * h1

/-- **DLMF 9.12.22**: `Hi(−z) = 4z²/(3^{3/2}π²)·∫₀^∞ K_{1/3}(t)/(ζ² + t²) dt`, `|ph z| < ⅓π`, `ζ = ⅔z^{3/2}`. -/
theorem dlmf_9_12_22 {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 3) :
    scorerHi (-z) = 4 * z ^ 2 / (3 ^ (3 / 2 : ℂ) * π ^ 2) *
      ∫ t in Ioi (0 : ℝ), besselK (1 / 3) t / (airyZeta z ^ 2 + (t : ℂ) ^ 2) := by
  have h1 := scorerHi_neg_eq_thirdG (w := log z) (by rwa [log_im])
  have h2 : (3 : ℂ) ^ (3 / 2 : ℂ) = 3 * ((√3 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, three_cpow_add_one, ← cexp_half_log_three,
      cpow_def_of_ne_zero (by norm_num), show log (3 : ℂ) = (Real.log 3 : ℂ) by
        rw [ofReal_log (by norm_num)]; norm_num]
    ring_nf
  have h3 : airyZeta z ^ 2 = 4 / 9 * z ^ 3 := by
    have := airyLogZeta_sq (log z); rwa [← airyZeta_eq_cexp hz, Complex.exp_log hz] at this
  rw [Complex.exp_log hz] at h1
  rw [h1, h2, h3, thirdG]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [besselKr_eq _ ht]; push_cast; rfl

/-! ### 9.12.23 -/

/-- **DLMF 9.12.23**: `Gi(x) = 4x²/(3^{3/2}π²)·⨍₀^∞ K_{1/3}(t)/(ξ² − t²) dt`, `x > 0`, `ξ = ⅔x^{3/2}` (Cauchy
principal value at `t = ξ`). -/
theorem dlmf_9_12_23 {x : ℝ} (hx : 0 < x) : ∃ P : ℝ,
    Tendsto (fun ε => (∫ t in (0 : ℝ)..(airyXi x - ε), besselKr (1 / 3) t / (airyXi x ^ 2 - t ^ 2)) +
      ∫ t in Ioi (airyXi x + ε), besselKr (1 / 3) t / (airyXi x ^ 2 - t ^ 2)) (𝓝[>] 0) (𝓝 P) ∧
    scorerGi x = ((4 * x ^ 2 / (3 ^ (3 / 2 : ℝ) * π ^ 2) * P : ℝ) : ℂ) := by
  set ξ := airyXi x with hξdef
  have hξ : 0 < ξ := airyXi_pos hx
  set f := besselKr (1 / 3)
  set k := f ξ / (2 * ξ) with hk
  set a := ξ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hax : a < ξ := by rw [ha]; linarith
  have hsub : ∀ t ∈ Icc (ξ - a) (ξ + a), 0 < t := fun t ht => by linarith [ht.1]
  have hDd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 - ξ ^ 2) (2 * t) t := fun t => by
    simpa using (hasDerivAt_pow 2 t).sub_const (ξ ^ 2)
  have hDmono : StrictMonoOn (fun t : ℝ => t ^ 2 - ξ ^ 2) (Ioi 0) := fun s hs t _ hst => by
    have : (0 : ℝ) < s := hs
    simp only; nlinarith
  have hDm : ∀ t ∈ Icc (ξ - a) (ξ + a), ξ * |t - ξ| ≤ |t ^ 2 - ξ ^ 2| := fun t ht => by
    have := hsub t ht
    rw [show t ^ 2 - ξ ^ 2 = (t + ξ) * (t - ξ) by ring, abs_mul, abs_of_pos (by linarith : 0 < t + ξ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  obtain ⟨L, hg⟩ : ∃ L, ∀ t ∈ Icc (ξ - a) (ξ + a), |f t - k * (2 * t)| ≤ L * |t - ξ| := by
    have hc : ContinuousOn (fun t => besselKrD (1 / 3) t - k * 2) (Icc (ξ - a) (ξ + a)) :=
      ((continuousOn_besselKrD _).mono hsub).sub continuousOn_const
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨L, fun t ht => ?_⟩
    have hmem : ξ ∈ Icc (ξ - a) (ξ + a) := ⟨by linarith, by linarith⟩
    have h := (convex_Icc (ξ - a) (ξ + a)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f t - k * (2 * t)) (f' := fun t => besselKrD (1 / 3) t - k * 2)
      (fun t ht => ((hasDerivAt_besselKr' _ (hsub t ht)).sub
        (((hasDerivAt_id' t).const_mul 2).const_mul k)).hasDerivWithinAt.congr_deriv (by ring)) hL hmem ht
    have h0 : f ξ - k * (2 * ξ) = 0 := by rw [hk]; field_simp; ring
    rwa [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hfi : IntegrableOn f (Ioi 0) := integrableOn_besselKr_third
  have hfc : ContinuousOn f (Ioi 0) := continuousOn_besselKr _
  have hDc : ContinuousOn (fun t : ℝ => t ^ 2 - ξ ^ 2) (Ioi 0) := by fun_prop
  have hD'c : ContinuousOn (fun t : ℝ => 2 * t) (Icc (ξ - a) (ξ + a)) := by fun_prop
  have hDx : ξ ^ 2 - ξ ^ 2 = 0 := sub_self _
  have hPV := plemelj_pv hξ ha0 hax hfi hfc hDc hDmono hDx (fun t _ => hDd t) hD'c hξ hDm hg (by positivity)
  have hPl := plemelj_tendsto hξ ha0 hax hfi hfc hDc hDmono hDx (fun t _ => hDd t) hD'c hξ hDm hg
  set P := plemeljP f (fun t : ℝ => t ^ 2 - ξ ^ 2) (fun t : ℝ => 2 * t) ξ a k
  refine ⟨-P, ?_, ?_⟩
  · refine hPV.neg.congr fun ε => ?_
    have e : ∀ t : ℝ, f t / (ξ ^ 2 - t ^ 2) = -(f t / (t ^ 2 - ξ ^ 2)) := fun t => by
      rw [show ξ ^ 2 - t ^ 2 = -(t ^ 2 - ξ ^ 2) by ring, div_neg]
    simp only [e, intervalIntegral.integral_neg, integral_neg, neg_add]
  · have hπ := Real.pi_pos
    -- `X^{3/2} = ξ²`, to use the cone path `airyStEta X`
    set X := (ξ ^ 2) ^ (2 / 3 : ℝ) with hX
    have hX0 : 0 < X := by positivity
    have hX32 : X ^ (3 / 2 : ℝ) = 4 / 9 * x ^ 3 := by
      rw [hX, ← Real.rpow_mul (by positivity), ← airyXi_sq hx, ← hξdef]; norm_num
    set C : ℝ := 4 * x ^ 2 / (3 * √3 * π ^ 2) with hC
    -- `θ = 2 ph z`
    set w : ℝ → ℂ := fun θ => Real.log x + ((θ / 2 : ℝ) : ℂ) * I with hw
    have hwim : ∀ θ, (w θ).im = θ / 2 := fun θ => by simp [hw]
    have hew : ∀ θ, cexp (w θ) = x * cexp (((θ / 2 : ℝ) : ℂ) * I) := fun θ => by
      rw [hw]; simp only; rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hx]
    have heq : ∀ θ ∈ Ioo (0 : ℝ) (2 * π / 3), scorerHi (-cexp (w θ)) =
        4 * cexp (w θ) ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2) *
          ∫ t in Ioi (0 : ℝ), (f t : ℂ) / (((t ^ 2 - ξ ^ 2 : ℝ) : ℂ) + airyStEta X θ) := fun θ hθ => by
      rw [scorerHi_neg_eq_thirdG (by rw [hwim, abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2]), thirdG]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      congr 1
      have e3 : cexp (((θ / 2 : ℝ) : ℂ) * I) ^ 3 = cexp ((3 / 2 * θ : ℝ) * I) := by
        rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
      rw [airyStEta, hX32, hew, mul_pow, e3, airyXi_sq hx]; push_cast; ring
    have hwc : Continuous w := by simp only [hw]; fun_prop
    have hdiff : Differentiable ℂ scorerHi := fun z => (hasDerivAt_scorerHi z).differentiableAt
    have hF : Tendsto (fun θ => scorerHi (-cexp (w θ))) (𝓝[<] (2 * π / 3)) (𝓝 (scorerHi (-cexp (w (2 * π / 3))))) :=
      ((hdiff.continuous.comp (by fun_prop : Continuous fun θ => -cexp (w θ))).tendsto _).mono_left
        nhdsWithin_le_nhds
    have hA : Tendsto (fun θ => 4 * cexp (w θ) ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2)) (𝓝[<] (2 * π / 3))
        (𝓝 (4 * cexp (w (2 * π / 3)) ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2))) :=
      ((by fun_prop : Continuous fun θ => 4 * cexp (w θ) ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2)).tendsto _).mono_left
        nhdsWithin_le_nhds
    have hlim : scorerHi (-cexp (w (2 * π / 3))) =
        4 * cexp (w (2 * π / 3)) ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2) * ((P : ℂ) - k * π * I) := by
      refine tendsto_nhds_unique hF ((hA.mul (hPl.comp (tendsto_airyStEta hX0))).congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 2 * π / 3 by positivity)] with θ hθ
      exact (heq θ hθ).symm
    have hG := dlmf_9_12_13_lower (x : ℂ)
    have p1 : cexp (w (2 * π / 3)) = x * cexp (π * I / 3) := by
      rw [hew]; congr 2; push_cast; ring
    have p2 : -cexp (w (2 * π / 3)) = x * cexp (-(2 * π * I / 3)) := by
      rw [p1, show (-(2 * π * I / 3) : ℂ) = π * I / 3 + -(π * I) by ring, Complex.exp_add, Complex.exp_neg,
        Complex.exp_pi_mul_I]
      ring
    have p3 : cexp (π * I / 3) * cexp (π * I / 3) ^ 2 = -1 := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
    rw [← p2, hlim, p1, airyAi_ofReal] at hG
    have hG2 : scorerGi x = ((-(C * P) : ℝ) : ℂ) + ((C * (k * π) - Airy.Ai x : ℝ) : ℂ) * I := by
      rw [hG, hC]
      have s3 := ofReal_sqrt3_ne
      have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      linear_combination (4 * x ^ 2 / (3 * ((√3 : ℝ) : ℂ) * π ^ 2) * ((P : ℂ) - k * π * I)) * p3
    have him : C * (k * π) - Airy.Ai x = 0 := by
      have h1 := congrArg Complex.im hG2
      rw [dlmf_9_12_4 x, ofReal_im, add_im, ofReal_im, im_ofReal_mul, I_im] at h1
      linarith
    rw [hG2, him, ofReal_zero, zero_mul, add_zero]
    have h32 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h32, hC]; congr 1; ring

end Azurite.DLMF
