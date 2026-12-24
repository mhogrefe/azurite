/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22QuarterB
public import Azurite.Texts.DLMF.Chapter10.Section22Inversion

@[expose] public section

/-!
# DLMF §10.22(v): the Hankel transform, 10.22.76 and 10.22.77

`∫₀^R (xt)^{1/2}J_ν(xt)(yt)^{1/2}J_ν(yt)dt = (1/π)sin(R(y−x))/(y−x) + (oscillating) + δ_R(y)`, with
`δ_R(y)` bounded (by the weight `1 + y^μ`, `μ = min(ν+½, 0)`) and tending to `0` for `y ≠ x`
(`hankel_kernel_near`, `hankel_kernel_far`), from the quarter circle.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `(s)^{1/2}J_ν(s)`, `s > 0`, as a real function. -/
noncomputable def jr (ν s : ℝ) : ℝ := (sJ ν s).re

theorem ofReal_cpow_half_sqrt {s : ℝ} (hs : 0 ≤ s) : (s : ℂ) ^ (1 / 2 : ℂ) = ((√s : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hs]; push_cast; rfl

theorem sJ_ofReal (ν : ℝ) {s : ℝ} (hs : 0 < s) : sJ ν s = (jr ν s : ℂ) := by
  rw [jr, sJ, ofReal_cpow_half_sqrt hs.le, besselJ_real_ofReal ν hs, ← ofReal_mul, ofReal_re]

theorem sH_re_ofReal (ν : ℝ) {s : ℝ} (hs : 0 < s) : (sH ν s).re = jr ν s := by
  rw [jr, sJ, sH, ofReal_cpow_half_sqrt hs.le, re_ofReal_mul, re_ofReal_mul, hankelH1_re_ofReal ν hs]

theorem continuousOn_jr (ν : ℝ) : ContinuousOn (jr ν) (Ioi 0) :=
  Complex.continuous_re.comp_continuousOn ((continuousOn_sJ ν).comp
    continuous_ofReal.continuousOn fun _ hs => ofReal_mem_quad hs)

/-- `re_integral_quarter` with one bound near `0`. -/
theorem re_integral_quarter' {g : ℂ → ℂ} (hd : ∀ z ∈ quadI, DifferentiableAt ℂ g z)
    (him : ∀ s : ℝ, 0 < s → (I * g (I * s)).re = 0) {C η : ℝ} (hη : 0 < η)
    (hb : ∀ z ∈ quadI, ‖z‖ ≤ 1 → ‖g z‖ ≤ C * ‖z‖ ^ (η - 1)) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun t : ℝ => g t) volume 0 R ∧
    (∫ t in (0 : ℝ)..R, g t).re =
      -(∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * g (arcPt R θ)).re := by
  have hc : ContinuousOn (fun t : ℝ => g t) (Ioi 0) := fun t ht =>
    (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ)) (g := g)
      (hd _ (ofReal_mem_quad ht)).continuousAt continuous_ofReal.continuousAt).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => g t) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    have i1 : IntegrableOn (fun t : ℝ => g t) (Ioc 0 1) := by
      refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < η - 1))).const_mul C)
        ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht.1.le]
      have := hb t (ofReal_mem_quad ht.1) (by rw [h1]; exact ht.2)
      rwa [h1] at this
    have i2 : IntegrableOn (fun t : ℝ => g t) (Icc 1 R) :=
      (hc.mono fun t (ht : t ∈ Icc 1 R) => one_pos.trans_le ht.1).integrableOn_Icc
    refine (i1.union i2).mono_set fun t ht => ?_
    rcases le_total t 1 with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2⟩
  refine ⟨hi, re_integral_quarter (C := C) hd him hη (fun z hz hz1 => ?_) hR hi⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
  rw [norm_mul]
  calc _ ≤ ‖z‖ * (C * ‖z‖ ^ (η - 1)) := by gcongr; exact hb z hz hz1
    _ = _ := by rw [Real.rpow_sub_one hn.ne']; field_simp

/-- The integrand `z^{1/2}`-normalized: `sJ(mz)sH(Mz)`. -/
noncomputable def htG (ν m M : ℝ) (z : ℂ) : ℂ := sJ ν (m * z) * sH ν (M * z)

theorem scaled_differentiableAt {F : ℂ → ℂ} (hF : ∀ z ∈ slitPlane, DifferentiableAt ℂ F z) {c : ℝ}
    (hc : 0 < c) {z : ℂ} (hz : z ∈ quadI) : DifferentiableAt ℂ (fun z => F (c * z)) z :=
  DifferentiableAt.comp z (hF _ (quad_slit (quad_mul hz hc))) (by fun_prop)

theorem htG_eq (ν : ℝ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {z : ℂ} (hz : z ≠ 0) :
    htG ν m M z = ((√m * √M : ℝ) : ℂ) * z * (besselJ ν (m * z) * hankelH1 ν (M * z)) := by
  rw [htG, sJ, sH, ← half_cpow_mul hm hM hz]; ring

theorem hankel_kernel_eq {ν : ℝ} (hν : -1 < ν) {m M R : ℝ} (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    ∫ t in (0 : ℝ)..R, jr ν (m * t) * jr ν (M * t) =
      -(∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * htG ν m M (arcPt R θ)).re := by
  set δ := min (1 / 2) ((1 + ν) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ (1 + ν) / 2 := min_le_right _ _
  have hδ3 : δ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨A, hA0, hA⟩ := exists_sJ_small ν hm
  obtain ⟨B, hB0, hB⟩ := exists_sH_small ν hδ0 hδ1 hM
  obtain ⟨hi, h⟩ := re_integral_quarter' (g := htG ν m M) (C := A * B)
    (η := (ν + 1 / 2) + (1 / 2 - |ν| - δ) + 1)
    (fun z hz => (scaled_differentiableAt (fun z hz => differentiableAt_sJ ν hz) hm hz).mul
      (scaled_differentiableAt (fun z hz => differentiableAt_sH ν hz) hM hz))
    (fun s hs => by
      obtain ⟨j, hj⟩ := besselJ_I_mul_real ν (mul_pos hm hs)
      obtain ⟨k, -, hk⟩ := hankelH1_I_mul_real ν (mul_pos hM hs)
      have e : ∀ c : ℝ, (c : ℂ) * (I * s) = I * ((c * s : ℝ) : ℂ) := fun c => by push_cast; ring
      rw [htG_eq ν hm hM (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hs.ne')), e m, e M, hj, hk]
      have hE : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have : I * (((√m * √M : ℝ) : ℂ) * (I * s) * (cexp (ν * π * I / 2) * j *
          (cexp (-(ν * π * I / 2)) * (-I * k)))) = ((√m * √M * s * j * k : ℝ) : ℂ) * I := by
        push_cast
        linear_combination (-(√m : ℂ) * √M * s * j * k * I ^ 3) * hE -
          ((√m : ℂ) * √M * s * j * k * I) * I_sq
      rw [this, re_ofReal_mul, I_re, mul_zero])
    (by rcases abs_cases ν with h | h <;> linarith [h.1, h.2])
    (fun z hz hz1 => by
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.2
      rw [htG, norm_mul, add_sub_cancel_right, Real.rpow_add hn]
      calc _ ≤ A * ‖z‖ ^ (ν + 1 / 2) * (B * ‖z‖ ^ (1 / 2 - |ν| - δ)) := by
            gcongr
            · exact hA z hz hz1
            · exact hB z hz hz1
        _ = _ := by ring) hR
  rw [← h]
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hi
  simp only [reCLM_apply] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hR.le] at ht
  rw [htG, ← ofReal_mul, ← ofReal_mul, sJ_ofReal ν (mul_pos hm ht.1), re_ofReal_mul,
    sH_re_ofReal ν (mul_pos hM ht.1)]

/-- The phase `e^{−i(νπ+½π)}`. -/
noncomputable def htPh (ν : ℝ) : ℂ := cexp (-(I * (ν * π + π / 2)))

theorem norm_hankPh (ν : ℝ) : ‖htPh ν‖ = 1 := by
  rw [htPh, show -(I * ((ν : ℂ) * π + π / 2)) = ((-(ν * π + π / 2) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem sJ0_mul_sH0 (ν m M : ℝ) (z : ℂ) : sJ0 ν (m * z) * sH0 ν (M * z) =
    1 / π * cexp (I * (((M - m : ℝ) : ℂ) * z)) +
      htPh ν / π * cexp (I * (((m + M : ℝ) : ℂ) * z)) := by
  have hs : ((√(2 / π) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 2 / π := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have e1 : cexp (I * hankelOmega ν (m * z)) * cexp (I * hankelOmega ν (M * z)) =
      htPh ν * cexp (I * (((m + M : ℝ) : ℂ) * z)) := by
    rw [htPh, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold hankelOmega; push_cast; ring
  have e2 : cexp (-(I * hankelOmega ν (m * z))) * cexp (I * hankelOmega ν (M * z)) =
      cexp (I * (((M - m : ℝ) : ℂ) * z)) := by
    rw [← Complex.exp_add]
    congr 1; unfold hankelOmega; push_cast; ring
  rw [sJ0, sH0, sH0', sH0]
  linear_combination (1 / 2 * (cexp (I * hankelOmega ν (m * z)) * cexp (I * hankelOmega ν (M * z)) +
    cexp (-(I * hankelOmega ν (m * z))) * cexp (I * hankelOmega ν (M * z)))) * hs +
      1 / π * e1 + 1 / π * e2

/-- The oscillating term. -/
noncomputable def htOsc (κ : ℂ) (R lam : ℝ) : ℝ := (κ * cexp (I * (R * lam)) / (I * lam)).re

theorem norm_osc_le {κ : ℂ} (R : ℝ) {lam : ℝ} (hl : 0 < lam) : |htOsc κ R lam| ≤ ‖κ‖ / lam := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, ← ofReal_mul, mul_comm I, norm_exp_ofReal_mul_I,
    mul_one, norm_real, Real.norm_of_nonneg hl.le]

theorem oscT_sin {R lam : ℝ} (hl : lam ≠ 0) : ((1 / π : ℂ) * cexp (I * (R * lam)) / (I * lam) -
    1 / π * cexp (-(R * lam)) / (I * lam)).re = 1 / π * (Real.sin (R * lam) / lam) := by
  have h1 : (1 / π : ℂ) * cexp (I * (R * lam)) / (I * lam) - 1 / π * cexp (-(R * lam)) / (I * lam) =
      ((1 / (π * lam) : ℝ) : ℂ) * (-I * (cexp (((R * lam : ℝ) : ℂ) * I) -
        ((Real.exp (-(R * lam)) : ℝ) : ℂ))) := by
    have hlc : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hI := I_ne_zero
    push_cast
    rw [show I * ((R : ℂ) * lam) = R * lam * I by ring]
    field_simp
    linear_combination (cexp (R * lam * I) - cexp (-(R * lam))) * I_sq
  rw [h1, re_ofReal_mul]
  have : (-I * (cexp (((R * lam : ℝ) : ℂ) * I) - ((Real.exp (-(R * lam)) : ℝ) : ℂ))).re =
      Real.sin (R * lam) := by
    rw [mul_re, sub_im, exp_ofReal_mul_I_im, ofReal_im]; simp
  rw [this]; field_simp

theorem hankel_kernel_near {ν : ℝ} (hν : -1 < ν) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ m M R : ℝ, 0 < m →
    m < M → 0 < R → r ≤ m * R →
    |(∫ t in (0 : ℝ)..R, jr ν (m * t) * jr ν (M * t)) - 1 / π * (Real.sin (R * (M - m)) / (M - m)) -
      htOsc (htPh ν / π) R (m + M)| ≤ Real.exp (-(R * (m + M))) / (m + M) +
        min (C * (1 / m + 1 / M) * (π / 2)) (C * (1 / m + 1 / M) * (π / (2 * ((M - m) * R)))) := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  refine ⟨C * (1 + C), r, by positivity, hr, fun m M R hm hmM hR hmR => ?_⟩
  have hM : 0 < M := hm.trans hmM
  have hl1 : M - m ≠ 0 := (sub_pos.2 hmM).ne'
  have hl2 : m + M ≠ 0 := by positivity
  set E : ℝ → ℂ := fun θ => I * arcPt R θ * (htG ν m M (arcPt R θ) -
    sJ0 ν (m * arcPt R θ) * sH0 ν (M * arcPt R θ)) with hE
  have hEb : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖E θ‖ ≤ C * (1 + C) * (1 / m + 1 / M) *
      Real.exp (-((M - m) * (R * Real.sin θ))) := fun θ hθ => by
    have hz := arcPt_mem hR hθ
    have hn := norm_arcPt hR.le θ
    have n1 : ∀ {c : ℝ}, 0 < c → ‖(c : ℂ) * arcPt R θ‖ = c * R := fun {c} hc => by
      rw [norm_mul, hn, norm_real, Real.norm_of_nonneg hc.le]
    have i1 : ∀ c : ℝ, ((c : ℂ) * arcPt R θ).im = c * (R * Real.sin θ) := fun c => by
      rw [im_ofReal_mul, arcPt_im]
    obtain ⟨-, a2, -, -⟩ := h _ (quad_mul hz hm) (by rw [n1 hm]; exact hmR)
    obtain ⟨b1, -, b3, -⟩ := h _ (quad_mul hz hM) (by rw [n1 hM]; nlinarith)
    have a5 := norm_sJ0_le ν (quad_mul hz hm)
    rw [n1 hm, i1] at a2
    rw [n1 hM, i1] at b1
    rw [i1] at b3 a5
    set y := R * Real.sin θ
    have hex : Real.exp (m * y) * Real.exp (-(M * y)) = Real.exp (-((M - m) * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e : htG ν m M (arcPt R θ) - sJ0 ν (m * arcPt R θ) * sH0 ν (M * arcPt R θ) =
        (sJ ν (m * arcPt R θ) - sJ0 ν (m * arcPt R θ)) * sH ν (M * arcPt R θ) +
          sJ0 ν (m * arcPt R θ) * (sH ν (M * arcPt R θ) - sH0 ν (M * arcPt R θ)) := by
      rw [htG]; ring
    simp only [hE]
    rw [e, norm_mul, norm_mul, norm_I, one_mul, hn]
    calc _ ≤ R * (C / (m * R) * Real.exp (m * y) * ((1 + C) * Real.exp (-(M * y))) +
          Real.exp (m * y) * (C / (M * R) * Real.exp (-(M * y)))) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hR.le
          rw [norm_mul, norm_mul]
          gcongr
      _ = (C * (1 + C) / m + C / M) * (Real.exp (m * y) * Real.exp (-(M * y))) := by
          field_simp; try ring
      _ ≤ _ := by
          rw [hex]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : C / M ≤ C * (1 + C) / M := by gcongr; nlinarith
          calc _ ≤ C * (1 + C) / m + C * (1 + C) / M := by linarith
            _ = _ := by ring
  obtain ⟨j1, j2⟩ := norm_quarter_arc_le hR (sub_pos.2 hmM).le (by positivity) hEb
  have j3 := j2 (sub_pos.2 hmM)
  -- the decomposition
  have hac := continuous_arcPt R
  have hcG : IntervalIntegrable (fun θ => I * arcPt R θ * htG ν m M (arcPt R θ)) volume 0
      (π / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    refine (continuous_const.mul hac).continuousOn.mul (ContinuousOn.mul ?_ ?_)
    · exact (continuousOn_sJ ν).comp (by fun_prop) fun θ hθ => quad_mul (arcPt_mem hR hθ) hm
    · exact (continuousOn_sH ν).comp (by fun_prop) fun θ hθ => quad_mul (arcPt_mem hR hθ) hM
  have hc1 : IntervalIntegrable (fun θ => I * arcPt R θ *
      ((1 / π : ℂ) * cexp (I * (((M - m : ℝ) : ℂ) * arcPt R θ)))) volume 0 (π / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ => I * arcPt R θ *
      ((htPh ν / π) * cexp (I * (((m + M : ℝ) : ℂ) * arcPt R θ)))) volume 0 (π / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hEi : ∫ θ in (0 : ℝ)..π / 2, E θ =
      (∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ * htG ν m M (arcPt R θ)) -
        ((∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ *
          ((1 / π : ℂ) * cexp (I * (((M - m : ℝ) : ℂ) * arcPt R θ)))) +
        ∫ θ in (0 : ℝ)..π / 2, I * arcPt R θ *
          ((htPh ν / π) * cexp (I * (((m + M : ℝ) : ℂ) * arcPt R θ)))) := by
    rw [← intervalIntegral.integral_add hc1 hc2, ← intervalIntegral.integral_sub hcG (hc1.add hc2)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hE]
    rw [sJ0_mul_sH0]; ring
  have k1 := arc_exp (R := R) hl1 (1 / π : ℂ)
  have k2 := arc_exp (R := R) hl2 (htPh ν / π)
  have k3 := oscT_sin (R := R) hl1
  have k4 : |(htPh ν / π * cexp (-(R * ((m + M : ℝ) : ℂ))) / (I * ((m + M : ℝ) : ℂ))).re| ≤
      Real.exp (-(R * (m + M))) / (m + M) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_div, norm_hankPh, norm_mul, norm_I, one_mul,
      show -((R : ℂ) * ((m + M : ℝ) : ℂ)) = ((-(R * (m + M)) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, norm_real, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hfin : (∫ t in (0 : ℝ)..R, jr ν (m * t) * jr ν (M * t)) -
      1 / π * (Real.sin (R * (M - m)) / (M - m)) - htOsc (htPh ν / π) R (m + M) =
      -(htPh ν / π * cexp (-(R * ((m + M : ℝ) : ℂ))) / (I * ((m + M : ℝ) : ℂ))).re -
        (∫ θ in (0 : ℝ)..π / 2, E θ).re := by
    rw [hankel_kernel_eq hν hm hM hR, hEi, ← k3, ← k1, htOsc]
    have k5 := congrArg re k2
    simp only [neg_re, sub_re, add_re] at k5 ⊢
    linarith
  rw [hfin]
  have k6 := (abs_re_le_norm (∫ θ in (0 : ℝ)..π / 2, E θ)).trans (le_min j1 j3)
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  exact add_le_add k4 k6

theorem hankel_kernel_far {ν : ℝ} (hν : -1 < ν) : ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ m M R : ℝ, 0 < m →
    m < M → 1 ≤ R → r ≤ M * R → |∫ t in (0 : ℝ)..R, jr ν (m * t) * jr ν (M * t)| ≤
      C * (1 + m ^ min (ν + 1 / 2) 0) / (M - m) := by
  obtain ⟨C, r, hC0, hr, h⟩ := exists_sJ_sH_asymp ν
  obtain ⟨B, hB0, hB⟩ := exists_sJ_bound ν
  refine ⟨B * (1 + C) * (π / 2), r, by positivity, hr, fun m M R hm hmM hR1 hMR => ?_⟩
  have hR : 0 < R := by linarith
  have hM : 0 < M := hm.trans hmM
  have hmp : 0 < m ^ min (ν + 1 / 2) 0 := Real.rpow_pos_of_pos hm _
  have hb : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖I * arcPt R θ * htG ν m M (arcPt R θ)‖ ≤
      R * (B * (1 + C) * (1 + m ^ min (ν + 1 / 2) 0)) *
        Real.exp (-((M - m) * (R * Real.sin θ))) := fun θ hθ => by
    have hz := arcPt_mem hR hθ
    have hn := norm_arcPt hR.le θ
    have n1 : ∀ {c : ℝ}, 0 < c → ‖(c : ℂ) * arcPt R θ‖ = c * R := fun {c} hc => by
      rw [norm_mul, hn, norm_real, Real.norm_of_nonneg hc.le]
    have i1 : ∀ c : ℝ, ((c : ℂ) * arcPt R θ).im = c * (R * Real.sin θ) := fun c => by
      rw [im_ofReal_mul, arcPt_im]
    have a1 := hB _ (quad_mul hz hm)
    have b3 := (h _ (quad_mul hz hM) (by rw [n1 hM]; exact hMR)).2.2.1
    rw [n1 hm, i1] at a1
    rw [i1] at b3
    have h2 : (m * R) ^ min (ν + 1 / 2) 0 ≤ m ^ min (ν + 1 / 2) 0 :=
      Real.rpow_le_rpow_of_nonpos hm (by nlinarith) (min_le_right _ _)
    set y := R * Real.sin θ
    have hex : Real.exp (m * y) * Real.exp (-(M * y)) = Real.exp (-((M - m) * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [htG, norm_mul, norm_mul, norm_mul, norm_I, one_mul, hn, ← hex]
    calc _ ≤ R * (B * Real.exp (m * y) * (1 + m ^ min (ν + 1 / 2) 0) *
          ((1 + C) * Real.exp (-(M * y)))) := by
          gcongr
          exact a1.trans (by gcongr)
      _ = _ := by ring
  have j := (norm_quarter_arc_le hR (sub_pos.2 hmM).le (by positivity) hb).2 (sub_pos.2 hmM)
  rw [hankel_kernel_eq hν hm hM hR, abs_neg]
  refine (abs_re_le_norm _).trans (j.trans (le_of_eq ?_))
  have : M - m ≠ 0 := (sub_pos.2 hmM).ne'
  field_simp

end Azurite.DLMF
