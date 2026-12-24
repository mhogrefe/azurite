/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Hankel

@[expose] public section

/-!
# DLMF §10.22(v): 10.22.79

With `d(t) = c + t^{2ν}e^{−iνπ}`, the kernel of 10.22.79 is that of the Hankel transform of order
`−ν` minus `Re(ci sin(νπ)e^{iνπ}(xt)^{1/2}H^{(1)}_ν(xt)(yt)^{1/2}H^{(1)}_ν(yt)/d(t))`; on the quarter
circle `|t| = R` the latter contributes `O(R^{−2ν})`. `inversion_of_perturb` is the common last step
of 10.22.78 and 10.22.79.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- Inversion for a kernel that differs from the Hankel kernel by a vanishing error. -/
theorem inversion_of_perturb {ν : ℝ} (hν : -1 < ν) {l x δ : ℝ} (hl : 0 ≤ l) (hδ : 0 < δ)
    (hδx : l < x - δ) {Φ : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry Φ) (Ioi l ×ˢ Ioi 0))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y ∈ Ioi l, ∀ t ∈ Ioi (0 : ℝ), |Φ y t| ≤ C * htWeight ν (y * t))
    {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi l)) (hw : IntegrableOn (fun y => htWeight ν y * ‖f y‖) (Ioi l))
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) {P : ℝ → ℝ → ℝ}
    (hP : ∀ R : ℝ, 0 < R → ∀ y ∈ Ioi l, ∫ t in (0 : ℝ)..R, Φ x t * Φ y t = htK ν R x y - P R y)
    (hP0 : (∀ R : ℝ, 0 < R → IntegrableOn (fun y => f y * (P R y : ℂ)) (Ioi l)) →
      Tendsto (fun R : ℝ => ∫ y in Ioi l, f y * (P R y : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (Φ x t : ℂ) * ∫ y in Ioi l, (Φ y t : ℂ) * f y) atTop
      (𝓝 ((Lp + Lm) / 2)) := by
  have hlx : l < x := by linarith
  have hx : 0 < x := hl.trans_lt hlx
  have hb : ∀ R, IntegrableOn (fun t => C * C * htWeight ν x * (htWeight ν t * htWeight ν t))
      (Ioc 0 R) := fun R => (integrableOn_htWeight_sq hν R).const_mul _
  have hbd : ∀ y ∈ Ioi l, ∀ t ∈ Ioi (0 : ℝ), |Φ x t * Φ y t| ≤
      C * C * htWeight ν x * (htWeight ν t * htWeight ν t) * htWeight ν y := fun y hy t ht => by
    have hy0 : 0 < y := hl.trans_lt hy
    have ht0 : (0 : ℝ) < t := ht
    have a1 := one_le_htWeight ν ht0
    have a2 := one_le_htWeight ν hy0
    have a3 := one_le_htWeight ν (mul_pos hx ht0)
    have a4 := one_le_htWeight ν (mul_pos hy0 ht0)
    have a5 := one_le_htWeight ν hx
    rw [abs_mul]
    calc _ ≤ C * htWeight ν (x * t) * (C * htWeight ν (y * t)) := by
          gcongr
          · exact hC x hlx t ht
          · exact hC y hy t ht
      _ ≤ C * (htWeight ν t * htWeight ν x) * (C * (htWeight ν t * htWeight ν y)) := by
          gcongr
          · exact htWeight_mul_le ν hx ht0
          · exact htWeight_mul_le ν hy0 ht0
      _ = _ := by ring
  have hPi : ∀ R : ℝ, 0 < R → IntegrableOn (fun y => f y * (P R y : ℂ)) (Ioi l) := fun R hR => by
    refine ((integrableOn_hankK hν hl hlx hf hw hR.le).sub
      (transform_fubini hlx hc hb hbd hf hw hR.le).1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [Pi.sub_apply]
    rw [hP R hR y hy]; push_cast; ring
  refine transform_inversion hδ hδx hc hb hbd hf hw hbv hp hm ?_
  have h1 := (tendsto_hankel_error hν hl hδ hδx hf hw).sub (hP0 hPi)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hdir : IntegrableOn (fun y : ℝ => f y *
      ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) (Ioi l) :=
    (tendsto_dirichlet hδ hδx hf hbv hp hm).1 R
  have hE : IntegrableOn (fun y : ℝ => f y * ((htK ν R x y -
      1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) (Ioi l) :=
    ((integrableOn_hankK hν hl hlx hf hw hR.le).sub hdir).congr
      (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; push_cast; ring)
  rw [← integral_sub hE (hPi R hR)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  beta_reduce
  rw [hP R hR y hy]; push_cast; ring

/-! ### The denominator -/

noncomputable def extD (c ν : ℝ) (z : ℂ) : ℂ := c + z ^ (2 * ν : ℂ) * cexp (-(I * (ν * π)))

theorem extD_normSq_ge {c ν : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) {z : ℂ} (hz : z ∈ quadI) :
    (1 - |Real.cos (ν * π)|) * (c ^ 2 + (‖z‖ ^ (2 * ν)) ^ 2) ≤ ‖extD c ν z‖ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨a1, a2⟩ := quad_arg hz
  set ρ := ‖z‖ ^ (2 * ν) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (norm_nonneg _) _
  set α := 2 * ν * z.arg - ν * π with hα
  have e : z ^ (2 * ν : ℂ) * cexp (-(I * (ν * π))) = (ρ : ℂ) * cexp (α * I) := by
    rw [cpow_def_of_ne_zero hz.2.2, hρ, Real.rpow_def_of_pos (norm_pos_iff.2 hz.2.2), ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add, log]
    congr 1; rw [hα]; push_cast; ring
  have hcos : Real.cos (ν * π) ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith) ?_
    rw [abs_le, hα]
    constructor <;> nlinarith
  have hre : (extD c ν z).re = c + ρ * Real.cos α := by
    rw [extD, e, add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  have him : (extD c ν z).im = ρ * Real.sin α := by
    rw [extD, e, add_im, ofReal_im, im_ofReal_mul, exp_ofReal_mul_I_im, zero_add]
  rw [← normSq_eq_norm_sq, normSq_apply, hre, him]
  have h2 := Real.sin_sq_add_cos_sq α
  have h3 := neg_abs_le (Real.cos (ν * π))
  have h4 : 0 ≤ |Real.cos (ν * π)| := abs_nonneg _
  have h5 : -(|Real.cos (ν * π)| * (c * ρ)) ≤ Real.cos α * (c * ρ) := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (h3.trans hcos) (by positivity)
  have h6 : |Real.cos (ν * π)| * (2 * (c * ρ)) ≤ |Real.cos (ν * π)| * (c ^ 2 + ρ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c - ρ)]) h4
  have h7 : (c + ρ * Real.cos α) * (c + ρ * Real.cos α) + ρ * Real.sin α * (ρ * Real.sin α) =
      c ^ 2 + ρ ^ 2 + 2 * (Real.cos α * (c * ρ)) := by linear_combination ρ ^ 2 * h2
  rw [h7]; nlinarith

theorem one_sub_abs_cos_pos {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : 0 < 1 - |Real.cos (ν * π)| := by
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_mem_Ioo (x := ν * π) ⟨by positivity, by nlinarith⟩
  have h2 := Real.sin_sq_add_cos_sq (ν * π)
  have h3 : |Real.cos (ν * π)| ^ 2 < 1 := by rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg (Real.cos (ν * π))]

/-- `‖d(z)‖ ≥ k max(c, ‖z‖^{2ν})`. -/
theorem exists_extD_ge {c ν : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) : ∃ k : ℝ, 0 < k ∧
    ∀ z ∈ quadI, k * c ≤ ‖extD c ν z‖ ∧ k * ‖z‖ ^ (2 * ν) ≤ ‖extD c ν z‖ := by
  have hσ := one_sub_abs_cos_pos h0 h1
  refine ⟨√(1 - |Real.cos (ν * π)|), Real.sqrt_pos.2 hσ, fun z hz => ?_⟩
  have h := extD_normSq_ge hc h0 h1 hz
  have hρ0 : 0 ≤ ‖z‖ ^ (2 * ν) := Real.rpow_nonneg (norm_nonneg _) _
  have hs := Real.sq_sqrt hσ.le
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, hs]; nlinarith [mul_nonneg hσ.le (sq_nonneg (‖z‖ ^ (2 * ν)))]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, hs]; nlinarith [mul_nonneg hσ.le (sq_nonneg c)]

/-! ### `H^{(1)}_ν`, `0 < ν < 1` -/

theorem not_int_of_mem {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : ∀ n : ℤ, (ν : ℂ) ≠ n := fun n e => by
  have h2 : ν = n := by exact_mod_cast e
  have h3 : (0 : ℝ) < n := h2 ▸ h0
  have h4 : (n : ℝ) < 1 := h2 ▸ h1
  have h5 : 0 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

theorem sH_eq {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (z : ℂ) :
    sH ν z = I * (Complex.sin (ν * π))⁻¹ * (cexp (-(ν * π * I)) * sJ ν z - sJ ((-ν : ℝ) : ℂ) z) := by
  rw [sH, sJ, sJ, dlmf_10_4_7_J (not_int_of_mem h0 h1)]; push_cast; ring

/-- `‖z^{1/2}H^{(1)}_ν(z)‖ ≤ Ce^{−ℑz}(1 + ‖z‖^{min(½−ν,0)})`, `0 < ν < 1`. -/
theorem exists_sH_bound {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ quadI,
    ‖sH ν z‖ ≤ C * Real.exp (-z.im) * (1 + ‖z‖ ^ min (-ν + 1 / 2) 0) := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  obtain ⟨A, hA0, hA⟩ := exists_sJ_bound ν
  obtain ⟨B, hB0, hB⟩ := exists_sJ_bound (-ν)
  set S := ‖I * (Complex.sin (ν * π))⁻¹‖
  set E := ‖cexp (-(ν * π * I))‖
  refine ⟨S * (E * (2 * A) + B) * Real.exp (2 * r) + (1 + C), by positivity, fun z hz => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  have hp : 0 < ‖z‖ ^ min (-ν + 1 / 2) 0 := Real.rpow_pos_of_pos hn _
  set P := ‖z‖ ^ min (-ν + 1 / 2) 0
  have hE0 := Real.exp_pos (-z.im)
  have hsplit : ∀ u v : ℝ, (u + v) * Real.exp (-z.im) * (1 + P) =
      u * Real.exp (-z.im) * (1 + P) + v * Real.exp (-z.im) * (1 + P) := fun u v => by ring
  rw [hsplit]
  rcases le_total r ‖z‖ with h2 | h2
  · have h3 := (h z hz h2).2.2.1
    have h4 : 0 ≤ S * (E * (2 * A) + B) * Real.exp (2 * r) * Real.exp (-z.im) * (1 + P) := by
      positivity
    have h5 : (1 + C) * Real.exp (-z.im) ≤ (1 + C) * Real.exp (-z.im) * (1 + P) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · have him : z.im ≤ r := (im_le_norm z).trans h2
    have a1 := hA z hz
    have b1 := hB z hz
    rw [min_eq_right (by linarith : (0 : ℝ) ≤ ν + 1 / 2), Real.rpow_zero] at a1
    have h6 : Real.exp z.im ≤ Real.exp (2 * r) * Real.exp (-z.im) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h5 : 0 ≤ (1 + C) * Real.exp (-z.im) * (1 + P) := by positivity
    rw [sH_eq h0 h1, norm_mul]
    have h7 : ‖cexp (-(ν * π * I)) * sJ ν z - sJ ((-ν : ℝ) : ℂ) z‖ ≤
        (E * (2 * A) + B) * Real.exp z.im * (1 + P) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      calc _ ≤ E * (A * Real.exp z.im * (1 + 1)) + B * Real.exp z.im * (1 + P) := by gcongr
        _ ≤ E * (2 * A) * Real.exp z.im * (1 + P) + B * Real.exp z.im * (1 + P) := by
            have : 0 ≤ E * (2 * A) * Real.exp z.im * P := by positivity
            nlinarith
        _ = _ := by ring
    calc _ ≤ S * ((E * (2 * A) + B) * (Real.exp (2 * r) * Real.exp (-z.im)) * (1 + P)) := by
          gcongr
          exact h7.trans (by gcongr)
      _ = S * (E * (2 * A) + B) * Real.exp (2 * r) * Real.exp (-z.im) * (1 + P) := by ring
      _ ≤ _ := by linarith

/-! ### The perturbation -/

noncomputable def extK0 (c ν : ℝ) : ℂ := c * (I * Complex.sin (ν * π)) * cexp (I * (ν * π))

noncomputable def extG (c ν x y : ℝ) (z : ℂ) : ℂ :=
  extK0 c ν * (sH ν (x * z) * sH ν (y * z)) / extD c ν z

theorem ext_axis_aux (c S q s k1 k2 D : ℝ) (E e : ℂ) (h : E * (e * e) = 1) :
    I * (c * (I * (S : ℂ)) * E * ((q : ℂ) * (I * s) * (e * (-I * k1) * (e * (-I * k2)))) / (D : ℂ)) =
      ((c * S * q * s * k1 * k2 / D : ℝ) : ℂ) * I := by
  push_cast
  linear_combination ((c : ℂ) * S * q * s * k1 * k2 / D * I ^ 5) * h +
    ((c : ℂ) * S * q * s * k1 * k2 / D * (I ^ 3 - I)) * I_sq

theorem exists_ext_arc {c ν : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) {x : ℝ} (hx : 0 < x) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ 1 ≤ R₀ ∧ ∀ y R : ℝ, 0 < y → R₀ ≤ R →
      IntervalIntegrable (fun t : ℝ => extG c ν x y t) volume 0 R ∧
      |(∫ t in (0 : ℝ)..R, extG c ν x y t).re| ≤ C * htWeight (-ν) y * R ^ (-(2 * ν)) := by
  obtain ⟨k, hk0, hk⟩ := exists_extD_ge hc h0 h1
  obtain ⟨B, hB0, hB⟩ := exists_sH_bound h0 h1
  obtain ⟨A, r, hA0, hr, hA⟩ := exists_sJ_sH_asymp ν
  set K := ‖extK0 c ν‖
  refine ⟨K * (1 + A) * B / k * (π / (2 * x)), max 1 (r / x), by positivity, le_max_left _ _,
    fun y R hy hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hxR : r ≤ x * R := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hx] at this; linarith
  have hw1 := one_le_htWeight (-ν) hy
  set δ := (1 - ν) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  obtain ⟨a, ha0, ha⟩ := exists_sH_small ν hδ0 hδ1 hx
  obtain ⟨b, hb0, hb⟩ := exists_sH_small ν hδ0 hδ1 hy
  have hDne : ∀ z ∈ quadI, extD c ν z ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((mul_pos hk0 hc).trans_le (hk z hz).1)
  obtain ⟨i1, i2⟩ := re_integral_quarter' (g := extG c ν x y) (C := K * (a * b) / (k * c))
    (η := (1 / 2 - |ν| - δ) + (1 / 2 - |ν| - δ) + 1)
    (fun z hz => by
      refine DifferentiableAt.div (DifferentiableAt.const_mul
        ((scaled_differentiableAt (fun z hz => differentiableAt_sH ν hz) hx hz).mul
        (scaled_differentiableAt (fun z hz => differentiableAt_sH ν hz) hy hz)) _) ?_ (hDne z hz)
      unfold extD
      exact ((differentiableAt_id.cpow_const (quad_slit hz)).mul_const _).const_add _)
    (fun s hs => by
      obtain ⟨k1, -, hk1⟩ := hankelH1_I_mul_real ν (mul_pos hx hs)
      obtain ⟨k2, -, hk2⟩ := hankelH1_I_mul_real ν (mul_pos hy hs)
      have e : ∀ c : ℝ, (c : ℂ) * (I * s) = I * ((c * s : ℝ) : ℂ) := fun c => by push_cast; ring
      have hIs : I * (s : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hs.ne')
      have hd : extD c ν (I * s) = ((c + s ^ (2 * ν) : ℝ) : ℂ) := by
        have e2 : (I * (s : ℂ)) ^ (2 * ν : ℂ) = ((s ^ (2 * ν) : ℝ) : ℂ) * cexp (I * (ν * π)) := by
          rw [mul_comm I, ofReal_pos_mul_cpow hs, I_cpow_eq, ofReal_cpow hs.le]
          push_cast; congr 2; ring
        rw [extD, e2, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        push_cast; rfl
      have hsH : sH ν (x * (I * s)) * sH ν (y * (I * s)) = ((√x * √y : ℝ) : ℂ) * (I * s) *
          (hankelH1 ν (x * (I * s)) * hankelH1 ν (y * (I * s))) := by
        rw [sH, sH, ← half_cpow_mul hx hy hIs]; ring
      have hE : cexp (I * (ν * π)) * (cexp (-(ν * π * I / 2)) * cexp (-(ν * π * I / 2))) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
      have hsin : Complex.sin ((ν : ℂ) * π) = ((Real.sin (ν * π) : ℝ) : ℂ) := by push_cast; rfl
      rw [extG, hsH, e x, e y, hk1, hk2, hd, extK0, hsin]
      rw [ext_axis_aux _ _ _ _ _ _ _ _ _ hE, re_ofReal_mul, I_re, mul_zero])
    (by rw [abs_of_pos h0, hδ]; linarith)
    (fun z hz hz1 => by
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
      rw [extG, norm_div, norm_mul, norm_mul, add_sub_cancel_right, Real.rpow_add hn,
        div_le_iff₀ (norm_pos_iff.2 (hDne z hz))]
      calc _ ≤ K * (a * ‖z‖ ^ (1 / 2 - |ν| - δ) * (b * ‖z‖ ^ (1 / 2 - |ν| - δ))) := by
            gcongr
            · exact ha z hz hz1
            · exact hb z hz hz1
        _ = K * (a * b) / (k * c) * (‖z‖ ^ (1 / 2 - |ν| - δ) * ‖z‖ ^ (1 / 2 - |ν| - δ)) *
              (k * c) := by field_simp
        _ ≤ _ := by gcongr; exact (hk z hz).1) hR0
  refine ⟨i1, ?_⟩
  have hbd : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖I * arcPt R θ * extG c ν x y (arcPt R θ)‖ ≤
      R * (K * (1 + A) * B / k * htWeight (-ν) y * R ^ (-(2 * ν))) *
        Real.exp (-(x * (R * Real.sin θ))) := fun θ hθ => by
    have hz := arcPt_mem hR0 hθ
    have hn := norm_arcPt hR0.le θ
    have n1 : ∀ {c : ℝ}, 0 < c → ‖(c : ℂ) * arcPt R θ‖ = c * R := fun {c} hc => by
      rw [norm_mul, hn, norm_real, Real.norm_of_nonneg hc.le]
    have im1 : ∀ c : ℝ, ((c : ℂ) * arcPt R θ).im = c * (R * Real.sin θ) := fun c => by
      rw [im_ofReal_mul, arcPt_im]
    have hs0 : 0 ≤ R * Real.sin θ := by rw [← arcPt_im]; exact hz.2.1
    have a1 := (hA _ (quad_mul hz hx) (by rw [n1 hx]; exact hxR)).2.2.1
    have b1 := hB _ (quad_mul hz hy)
    rw [im1] at a1
    rw [n1 hy, im1] at b1
    have h2 : (y * R) ^ min (-ν + 1 / 2) 0 ≤ y ^ min (-ν + 1 / 2) 0 :=
      Real.rpow_le_rpow_of_nonpos hy (by nlinarith) (min_le_right _ _)
    have b2 : ‖sH ν (y * arcPt R θ)‖ ≤ B * htWeight (-ν) y := by
      refine b1.trans ?_
      have h3 : Real.exp (-(y * (R * Real.sin θ))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ y * (R * Real.sin θ) := by positivity
        linarith)
      calc _ ≤ B * 1 * (1 + y ^ min (-ν + 1 / 2) 0) := by gcongr
        _ = _ := by rw [mul_one]; rfl
    have d1 := (hk _ hz).2
    rw [hn] at d1
    have hRp : 0 < R ^ (2 * ν) := Real.rpow_pos_of_pos hR0 _
    rw [extG, norm_mul, norm_mul, norm_I, one_mul, hn, norm_div, norm_mul, norm_mul, mul_assoc R]
    refine mul_le_mul_of_nonneg_left ?_ hR0.le
    rw [div_le_iff₀ (norm_pos_iff.2 (hDne _ hz))]
    calc _ ≤ K * ((1 + A) * Real.exp (-(x * (R * Real.sin θ))) * (B * htWeight (-ν) y)) := by gcongr
      _ = K * (1 + A) * B / k * htWeight (-ν) y * R ^ (-(2 * ν)) *
          Real.exp (-(x * (R * Real.sin θ))) * (k * R ^ (2 * ν)) := by
          rw [Real.rpow_neg hR0.le]; field_simp
      _ ≤ _ := by gcongr
  have j := (norm_quarter_arc_le hR0 hx.le (by positivity) hbd).2 hx
  rw [i2, abs_neg]
  refine (abs_re_le_norm _).trans (j.trans (le_of_eq ?_))
  field_simp

/-! ### DLMF 10.22.79 -/

/-- `c² + 2c cos(νπ)t^{2ν} + t^{4ν}`. -/
noncomputable def extDen (c ν t : ℝ) : ℝ :=
  c ^ 2 + 2 * c * Real.cos (ν * π) * t ^ (2 * ν) + t ^ (4 * ν)

theorem extDen_eq (c : ℝ) {ν t : ℝ} (ht : 0 < t) : extDen c ν t = ‖extD c ν t‖ ^ 2 := by
  have e1 : (t : ℂ) ^ (2 * ν : ℂ) = ((t ^ (2 * ν) : ℝ) : ℂ) := by
    rw [ofReal_cpow ht.le]; push_cast; rfl
  have e2 : cexp (-(I * (ν * π))) = cexp (((-(ν * π) : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  have e3 : t ^ (4 * ν) = t ^ (2 * ν) * t ^ (2 * ν) := by rw [← Real.rpow_add ht]; congr 1; ring
  have h := Real.sin_sq_add_cos_sq (ν * π)
  rw [extD, e1, e2, ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, ofReal_re, ofReal_im,
    re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg, extDen, e3]
  linear_combination -(t ^ (2 * ν) * t ^ (2 * ν)) * h

theorem extDen_pos {c ν t : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) (ht : 0 < t) :
    0 < extDen c ν t := by
  obtain ⟨k, hk0, hk⟩ := exists_extD_ge hc h0 h1
  rw [extDen_eq c ht]
  exact pow_pos ((mul_pos hk0 hc).trans_le (hk t (ofReal_mem_quad ht)).1) 2

noncomputable def extPhi (c ν y t : ℝ) : ℝ :=
  (c * jr ν (y * t) + t ^ (2 * ν) * jr (-ν) (y * t)) / √(extDen c ν t)

theorem extPhi_mul {c ν x y t : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) : extPhi c ν x t * extPhi c ν y t =
      jr (-ν) (x * t) * jr (-ν) (y * t) - (extG c ν x y t).re := by
  have hD := extDen_pos hc h0 h1 ht
  have hsin0 : Real.sin (ν * π) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩).ne'
  set T := t ^ (2 * ν) with hT
  have e1 : (t : ℂ) ^ (2 * ν : ℂ) = (T : ℂ) := by rw [hT, ofReal_cpow ht.le]; push_cast; rfl
  set S := Real.sin (ν * π) with hS
  set Cc := Real.cos (ν * π) with hCc
  have hsc : S ^ 2 + Cc ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have eS : Complex.sin ((ν : ℂ) * π) = (S : ℂ) := by rw [hS]; push_cast; rfl
  have eE : cexp (I * (ν * π)) = (Cc : ℂ) + S * I := by
    rw [show I * ((ν : ℂ) * π) = ((ν * π : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, hS, hCc]
    push_cast; rfl
  have eE' : cexp (-(I * (ν * π))) = (Cc : ℂ) - S * I := by
    rw [show -(I * ((ν : ℂ) * π)) = ((-(ν * π) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, hS, hCc,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hH : ∀ {u : ℝ}, 0 < u → sH ν ((u : ℂ) * t) =
      I * (S : ℂ)⁻¹ * (((Cc : ℂ) - S * I) * jr ν (u * t) - jr (-ν) (u * t)) := fun {u} hu => by
    have hut := mul_pos hu ht
    have e5 := sJ_ofReal ν hut
    have e6 := sJ_ofReal (-ν) hut
    rw [ofReal_mul] at e5 e6
    rw [sH_eq h0 h1, e5, e6, eS, show -((ν : ℂ) * π * I) = -(I * (ν * π)) by ring, eE']
  have hDc : extD c ν t * ((c + T * Cc : ℝ) + (T * S : ℝ) * I) = ((extDen c ν t : ℝ) : ℂ) := by
    have e3 : t ^ (4 * ν) = T * T := by rw [hT, ← Real.rpow_add ht]; congr 1; ring
    rw [extD, e1, eE', extDen, e3, ← hCc]
    push_cast
    have hsc' : (S : ℂ) ^ 2 + (Cc : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg ofReal hsc
    linear_combination (T : ℂ) ^ 2 * hsc' - ((T : ℂ) ^ 2 * S ^ 2) * I_sq
  have hDn : extD c ν t ≠ 0 := by
    intro h; rw [h, zero_mul] at hDc
    exact hD.ne' (ofReal_eq_zero.1 hDc.symm)
  have hDn' : ((extDen c ν t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.ne'
  have hinv : (extD c ν t)⁻¹ = ((c + T * Cc : ℝ) + (T * S : ℝ) * I) / ((extDen c ν t : ℝ) : ℂ) := by
    rw [← hDc]
    have : ((c + T * Cc : ℝ) : ℂ) + (T * S : ℝ) * I ≠ 0 := by
      intro h; rw [h, mul_zero] at hDc; exact hDn' hDc.symm
    field_simp
  have hSc : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hsin0
  set a := jr ν (x * t)
  set b := jr (-ν) (x * t)
  set a' := jr ν (y * t)
  set b' := jr (-ν) (y * t)
  have hsc' : (S : ℂ) ^ 2 + (Cc : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg ofReal hsc
  have hEE : ((Cc : ℂ) + S * I) * (Cc - S * I) = 1 := by
    linear_combination hsc' - (S : ℂ) ^ 2 * I_sq
  set X : ℝ := c * (b * b' - a * a') - T * (a * b' + b * a') + 2 * T * Cc * (b * b') with hX
  set Y : ℝ := c * (Cc * (a * a' + b * b') - (a * b' + b * a')) +
    T * (a * a' - Cc * (a * b' + b * a') + (Cc ^ 2 - S ^ 2) * (b * b')) with hY
  have hpoly : ((Cc : ℂ) + S * I) * (((Cc : ℂ) - S * I) * a - b) * (((Cc : ℂ) - S * I) * a' - b') *
      ((c + T * Cc : ℝ) + (T * S : ℝ) * I) = Y + S * X * I := by
    rw [hX, hY]; push_cast
    linear_combination ((c : ℂ) * (((Cc : ℂ) - S * I) * (a * a') - (a * b' + b * a')) +
      T * ((a * a') * (((Cc : ℂ) + S * I) * (Cc - S * I) + 1) - (a * b' + b * a') *
        ((Cc : ℂ) + S * I))) * hEE + ((T : ℂ) * (b * b') * S ^ 2) * I_sq
  have hG : extG c ν x y t = ((c / extDen c ν t * X : ℝ) : ℂ) +
      ((-(c / (S * extDen c ν t) * Y) : ℝ) : ℂ) * I := by
    rw [extG, div_eq_mul_inv, hinv, hH hx, hH hy, extK0, eS, eE]
    calc _ = c * I ^ 3 * (S : ℂ)⁻¹ * (S * (S : ℂ)⁻¹) * (((Cc : ℂ) + S * I) *
          (((Cc : ℂ) - S * I) * a - b) * (((Cc : ℂ) - S * I) * a' - b') *
            ((c + T * Cc : ℝ) + (T * S : ℝ) * I)) / ((extDen c ν t : ℝ) : ℂ) := by ring
      _ = _ := by
        rw [hpoly, mul_inv_cancel₀ hSc]
        push_cast
        field_simp
        linear_combination ((c : ℂ) * ((Y : ℂ) * I + S * X * (I ^ 2 - 1))) * I_sq
  have hre : (extG c ν x y t).re = c / extDen c ν t * X := by
    rw [hG, add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero]
  have hD2 : extDen c ν t = c ^ 2 + 2 * c * Cc * T + T * T := by
    have e3 : t ^ (4 * ν) = T * T := by rw [hT, ← Real.rpow_add ht]; congr 1; ring
    rw [extDen, e3]
  rw [hre, extPhi, extPhi, div_mul_div_comm, Real.mul_self_sqrt hD.le, div_eq_iff hD.ne', sub_mul,
    show c / extDen c ν t * X * extDen c ν t = c * X by field_simp, hD2, hX]
  ring

theorem abs_extPhi_le {c ν : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, 0 < y → ∀ t : ℝ, 0 < t → |extPhi c ν y t| ≤ C * htWeight (-ν) (y * t) := by
  obtain ⟨k, hk0, hk⟩ := exists_extD_ge hc h0 h1
  obtain ⟨A, hA0, hA⟩ := exists_jr_bound ν
  obtain ⟨B, hB0, hB⟩ := exists_jr_bound (-ν)
  refine ⟨(2 * A + B) / k, by positivity, fun y hy t ht => ?_⟩
  obtain ⟨d1, d2⟩ := hk t (ofReal_mem_quad ht)
  rw [norm_real, Real.norm_of_nonneg ht.le] at d2
  have hyt := mul_pos hy ht
  have a1 := hA _ hyt
  have b1 := hB _ hyt
  have w1 := one_le_htWeight (-ν) hyt
  have hw : htWeight ν (y * t) = 2 := by
    rw [htWeight, min_eq_right (by linarith : (0 : ℝ) ≤ ν + 1 / 2), Real.rpow_zero]; norm_num
  rw [hw] at a1
  have hT : 0 < t ^ (2 * ν) := Real.rpow_pos_of_pos ht _
  have hsq : √(extDen c ν t) = ‖extD c ν t‖ := by
    rw [extDen_eq c ht, Real.sqrt_sq (norm_nonneg _)]
  have hDp : 0 < ‖extD c ν t‖ := (mul_pos hk0 hc).trans_le d1
  rw [extPhi, hsq, abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
  have h3 : |c * jr ν (y * t) + t ^ (2 * ν) * jr (-ν) (y * t)| ≤
      c * (A * 2) + t ^ (2 * ν) * (B * htWeight (-ν) (y * t)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hT]; gcongr
  have h4 : c * (A * 2) ≤ 2 * A / k * htWeight (-ν) (y * t) * ‖extD c ν t‖ := by
    calc c * (A * 2) = 2 * A / k * 1 * (k * c) := by field_simp
      _ ≤ _ := by gcongr
  have h5 : t ^ (2 * ν) * (B * htWeight (-ν) (y * t)) ≤
      B / k * htWeight (-ν) (y * t) * ‖extD c ν t‖ := by
    calc _ = B / k * htWeight (-ν) (y * t) * (k * t ^ (2 * ν)) := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ _ := h3
    _ ≤ 2 * A / k * htWeight (-ν) (y * t) * ‖extD c ν t‖ +
        B / k * htWeight (-ν) (y * t) * ‖extD c ν t‖ := add_le_add h4 h5
    _ = _ := by ring

theorem intervalIntegrable_jr_mul {ν : ℝ} (hν : -1 < ν) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {R : ℝ}
    (hR : 0 ≤ R) : IntervalIntegrable (fun t => jr ν (x * t) * jr ν (y * t)) volume 0 R := by
  obtain ⟨C, hC0, hC⟩ := hankel_fubini_bound (ν := ν) hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hj : ∀ {u : ℝ}, 0 < u → ContinuousOn (fun t => jr ν (u * t)) (Ioc 0 R) := fun {u} hu =>
    (continuousOn_jr ν).comp (by fun_prop) fun t ht => mul_pos hu ht.1
  refine Integrable.mono' (((integrableOn_htWeight_sq hν R).const_mul C).mul_const (htWeight ν y))
    (((hj hx).mul (hj hy)).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hC y hy t ht.1

/-- **DLMF 10.22.79** (`0 < ν < 1`, `c > 0`): if `∫₀^∞|f| < ∞` (and, for `ν > ½`,
`∫₀^1 x^{½−ν}|f(x)|dx < ∞`) and `f` has bounded variation near `x > 0`, then
`∫₀^∞ (xt)^{1/2}(cJ_ν(xt) + t^{2ν}J_{−ν}(xt))/(c² + 2c cos(νπ)t^{2ν} + t^{4ν})·
∫₀^∞ (yt)^{1/2}(cJ_ν(yt) + t^{2ν}J_{−ν}(yt))f(y)dy dt = ½(f(x+) + f(x−))` (as `lim ∫₀^R`). -/
theorem dlmf_10_22_79 {c ν : ℝ} (hc : 0 < c) (h0 : 0 < ν) (h1 : ν < 1) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0))
    (hf1 : 1 / 2 < ν → IntegrableOn (fun x => x ^ (1 / 2 - ν) * ‖f x‖) (Ioc 0 1)) {x δ : ℝ}
    (hδ : 0 < δ) (hδx : δ < x) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (√(x * t) : ℝ) *
      ((c * besselJ ν (x * t) + ((t ^ (2 * ν) : ℝ) : ℂ) * besselJ (-ν) (x * t)) /
        ((c ^ 2 + 2 * c * Real.cos (ν * π) * t ^ (2 * ν) + t ^ (4 * ν) : ℝ) : ℂ)) *
      ∫ y in Ioi (0 : ℝ), (√(y * t) : ℝ) *
        (c * besselJ ν (y * t) + ((t ^ (2 * ν) : ℝ) : ℂ) * besselJ (-ν) (y * t)) * f y) atTop
      (𝓝 ((Lp + Lm) / 2)) := by
  have hx : 0 < x := hδ.trans hδx
  have hν' : -1 < -ν := by linarith
  have hw := integrableOn_htWeight_mul (ν := -ν) hf fun h => by
    have := hf1 (by linarith)
    rwa [show 1 / 2 - ν = -ν + 1 / 2 by ring] at this
  obtain ⟨C, hC0, hC⟩ := abs_extPhi_le hc h0 h1
  obtain ⟨K, R₀, hK0, hR₀, hK⟩ := exists_ext_arc hc h0 h1 hx
  have hPc : ContinuousOn (Function.uncurry (extPhi c ν)) (Ioi 0 ×ˢ Ioi 0) := by
    have hpw : ∀ e : ℝ, ContinuousOn (fun p : ℝ × ℝ => p.2 ^ e) (Ioi 0 ×ˢ Ioi 0) := fun e p hp =>
      ((Real.continuousAt_rpow_const p.2 e (Or.inl (ne_of_gt hp.2))).comp
        continuousAt_snd).continuousWithinAt
    refine ContinuousOn.div ((continuousOn_const.mul (continuousOn_jr_scaled ν)).add
      ((hpw _).mul (continuousOn_jr_scaled (-ν)))) ?_ fun p hp =>
        (Real.sqrt_pos.2 (extDen_pos hc h0 h1 hp.2)).ne'
    unfold extDen
    exact Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.add
      (continuousOn_const.mul (hpw _))).add (hpw _))
  have hGi : ∀ R : ℝ, 0 < R → ∀ y : ℝ, 0 < y →
      IntervalIntegrable (fun t : ℝ => extG c ν x y t) volume 0 R := fun R hR y hy => by
    refine (hK y (max R R₀) hy (le_max_right _ _)).1.mono_set ?_
    rw [uIcc_of_le hR.le, uIcc_of_le (hR.le.trans (le_max_left _ _))]
    exact Icc_subset_Icc_right (le_max_left _ _)
  have h := inversion_of_perturb (ν := -ν) hν' (l := 0) (x := x) (δ := δ) le_rfl hδ (by linarith) hPc hC0
    (fun y hy t ht => hC y hy t ht) hf hw hbv hp hm
    (P := fun R y => (∫ t in (0 : ℝ)..R, extG c ν x y t).re) (fun R hR y hy => by
      have h2 := Complex.reCLM.intervalIntegral_comp_comm (hGi R hR y hy)
      simp only [reCLM_apply] at h2
      have h3 : IntervalIntegrable (fun t : ℝ => (extG c ν x y t).re) volume 0 R :=
        ⟨(hGi R hR y hy).1.re, (hGi R hR y hy).2.re⟩
      rw [← h2, htK, ← intervalIntegral.integral_sub (intervalIntegrable_jr_mul hν' hx hy hR.le) h3]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hR.le] at ht
      exact extPhi_mul hc h0 h1 hx hy ht.1)
    (fun hPi => by
      refine tendsto_dominated_error (x := x) (C := K) hw ?_ ?_ fun y hy _ => ?_
      · filter_upwards [eventually_gt_atTop 0] with R hR using (hPi R hR).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop R₀] with R hR y hy _
        have hy0 : (0 : ℝ) < y := hy
        have w1 := one_le_htWeight (-ν) hy0
        refine ((hK y R hy0 hR).2).trans (mul_le_of_le_one_right (by positivity) ?_)
        exact Real.rpow_le_one_of_one_le_of_nonpos (hR₀.trans hR) (by linarith)
      · have h4 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ν)).const_mul
          (K * htWeight (-ν) y)
        rw [mul_zero] at h4
        refine squeeze_zero_norm' ?_ h4
        filter_upwards [eventually_ge_atTop R₀] with R hR using (hK y R hy hR).2)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hR] at ht
  have hD := extDen_pos hc h0 h1 ht.1
  have hs : ((√(extDen c ν t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hD).ne'
  have hs2 : ((√(extDen c ν t) : ℝ) : ℂ) * ((√(extDen c ν t) : ℝ) : ℂ) = ((extDen c ν t : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hD.le]
  have e : ∀ u : ℝ, 0 < u → (extPhi c ν u t : ℂ) = (√(u * t) : ℝ) *
      (c * besselJ ν (u * t) + ((t ^ (2 * ν) : ℝ) : ℂ) * besselJ (-ν) (u * t)) /
        ((√(extDen c ν t) : ℝ) : ℂ) := fun u hu => by
    have e2 := jr_mul_ofReal (-ν) hu ht.1
    rw [ofReal_neg] at e2
    rw [extPhi, ofReal_div, ofReal_add, ofReal_mul, ofReal_mul, jr_mul_ofReal ν hu ht.1, e2]
    ring
  have e3 : ∫ y in Ioi (0 : ℝ), (extPhi c ν y t : ℂ) * f y = (((√(extDen c ν t) : ℝ) : ℂ))⁻¹ *
      ∫ y in Ioi (0 : ℝ), (√(y * t) : ℝ) *
        (c * besselJ ν (y * t) + ((t ^ (2 * ν) : ℝ) : ℂ) * besselJ (-ν) (y * t)) * f y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    beta_reduce
    rw [e y hy]; ring
  rw [e3, e x hx, ← extDen, ← hs2]
  field_simp

end Azurite.DLMF
