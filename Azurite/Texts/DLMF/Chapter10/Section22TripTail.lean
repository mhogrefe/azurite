/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSTail

@[expose] public section

/-!
# DLMF §10.22(iv): triple products, regularization

If `u' = (μ/t)u − ζu₁`, `u₁' = ζu − ((μ+1)/t)u₁` (the Bessel recurrences for `u = 𝒞_μ(ζt)`,
`u₁ = 𝒞_{μ+1}(ζt)`), and likewise for `v, w`, an explicit combination `tripPhi` of the products with
an odd number of raised orders satisfies `(t^λ·tripPhi)' = t^λuvw + O(t^{λ−1}·products)`. It exists iff
`tripDen = 2ζ²b² + 2b²c² + 2c²ζ² − ζ⁴ − b⁴ − c⁴` (16 times the squared area of 10.22.73) is nonzero.
So `∫₀^∞ t^λuvw dt` converges for `ℜλ < ½`, with an absolutely convergent expression (`tripVal`) that
is holomorphic in the parameters.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `16A` of 10.22.73. -/
def tripDen (z b c : ℂ) : ℂ :=
  2 * z ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * z ^ 2 - z ^ 4 - b ^ 4 - c ^ 4

theorem tripDen_eq (z b c : ℂ) :
    tripDen z b c = -(((b + c) ^ 2 - z ^ 2) * ((b - c) ^ 2 - z ^ 2)) := by
  unfold tripDen; ring

/-- The antiderivative combination. -/
noncomputable def tripPhi (z b c u u1 v v1 w w1 : ℂ) : ℂ :=
  (z * (b ^ 2 + c ^ 2 - z ^ 2) * (u1 * v * w) + b * (z ^ 2 + c ^ 2 - b ^ 2) * (u * v1 * w) +
    c * (z ^ 2 + b ^ 2 - c ^ 2) * (u * v * w1) + 2 * z * b * c * (u1 * v1 * w1)) / tripDen z b c

/-- The remainder combination. -/
noncomputable def tripPsi (z b c l μ ν u u1 v v1 w w1 : ℂ) : ℂ :=
  (z * (b ^ 2 + c ^ 2 - z ^ 2) * (l - (μ + 1) + 2 * ν) * (u1 * v * w) +
    b * (z ^ 2 + c ^ 2 - b ^ 2) * (l + μ - 1) * (u * v1 * w) +
    c * (z ^ 2 + b ^ 2 - c ^ 2) * (l + μ - 1) * (u * v * w1) +
    2 * z * b * c * (l - (μ + 2 * ν + 3)) * (u1 * v1 * w1)) / tripDen z b c

/-- The pair `(u, u₁)` satisfies the Bessel recurrences of order `μ` in the variable `zt`. -/
def BesselPair (z μ : ℂ) (u u1 : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → HasDerivAt u (μ / t * u t - z * u1 t) t ∧
    HasDerivAt u1 (z * u t - (μ + 1) / t * u1 t) t

theorem BesselPair.continuousOn {z μ : ℂ} {u u1 : ℝ → ℂ} (h : BesselPair z μ u u1) :
    ContinuousOn u (Ioi 0) ∧ ContinuousOn u1 (Ioi 0) :=
  ⟨fun t ht => (h t ht).1.continuousAt.continuousWithinAt,
    fun t ht => (h t ht).2.continuousAt.continuousWithinAt⟩

theorem besselPair_J {a : ℝ} (ha : 0 < a) (μ : ℂ) :
    BesselPair a μ (fun t : ℝ => besselJ μ (a * t)) (fun t : ℝ => besselJ (μ + 1) (a * t)) :=
  fun _ ht => hasDerivAt_besselJ_scaled μ ha ht

theorem hasDerivAt_tripPhi {z b c μ ν : ℂ} (l : ℂ) (hD : tripDen z b c ≠ 0)
    {u u1 v v1 w w1 : ℝ → ℂ} (hu : BesselPair z μ u u1) (hv : BesselPair b ν v v1)
    (hw : BesselPair c ν w w1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ l *
        tripPhi z b c (u t) (u1 t) (v t) (v1 t) (w t) (w1 t))
      ((t : ℂ) ^ l * (u t * v t * w t) + (t : ℂ) ^ (l - 1) *
        tripPsi z b c l μ ν (u t) (u1 t) (v t) (v1 t) (w t) (w1 t)) t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  obtain ⟨du, du1⟩ := hu t ht
  obtain ⟨dv, dv1⟩ := hv t ht
  obtain ⟨dw, dw1⟩ := hw t ht
  have d1 := ((du1.mul dv).mul dw).const_mul (z * (b ^ 2 + c ^ 2 - z ^ 2))
  have d2 := ((du.mul dv1).mul dw).const_mul (b * (z ^ 2 + c ^ 2 - b ^ 2))
  have d3 := ((du.mul dv).mul dw1).const_mul (c * (z ^ 2 + b ^ 2 - c ^ 2))
  have d4 := ((du1.mul dv1).mul dw1).const_mul (2 * z * b * c)
  have dl := hasDerivAt_cpow_ofReal l ht
  refine (dl.mul ((((d1.add d2).add d3).add d4).div_const (tripDen z b c))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  have e : (t : ℂ) ^ l = (t : ℂ) ^ (l - 1) * t := by
    rw [cpow_sub _ _ ht0, cpow_one]; field_simp
  rw [e]
  unfold tripPsi
  field_simp
  unfold tripDen
  ring

/-- Uniform size of the combinations. -/
noncomputable def tripM (z b c : ℂ) : ℝ :=
  (‖z * (b ^ 2 + c ^ 2 - z ^ 2)‖ + ‖b * (z ^ 2 + c ^ 2 - b ^ 2)‖ + ‖c * (z ^ 2 + b ^ 2 - c ^ 2)‖ +
    ‖2 * z * b * c‖) / ‖tripDen z b c‖

theorem tripM_nonneg (z b c : ℂ) : 0 ≤ tripM z b c := by unfold tripM; positivity

theorem norm_mul_three_le {x y z : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) :
    ‖x * y * z‖ ≤ B ^ 3 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hx
  rw [norm_mul, norm_mul]
  calc _ ≤ B * B * B := by gcongr
    _ = _ := by ring

theorem norm_tripPhi_le (z b c : ℂ) {u u1 v v1 w w1 : ℂ} {B : ℝ} (hu : ‖u‖ ≤ B) (hu1 : ‖u1‖ ≤ B)
    (hv : ‖v‖ ≤ B) (hv1 : ‖v1‖ ≤ B) (hw : ‖w‖ ≤ B) (hw1 : ‖w1‖ ≤ B) :
    ‖tripPhi z b c u u1 v v1 w w1‖ ≤ tripM z b c * B ^ 3 := by
  have h1 := norm_mul_three_le hu1 hv hw
  have h2 := norm_mul_three_le hu hv1 hw
  have h3 := norm_mul_three_le hu hv hw1
  have h4 := norm_mul_three_le hu1 hv1 hw1
  rw [tripPhi, tripM, norm_div, div_mul_eq_mul_div]
  gcongr
  refine (norm_add₄_le).trans ?_
  rw [norm_mul _ (u1 * v * w), norm_mul _ (u * v1 * w), norm_mul _ (u * v * w1),
    norm_mul _ (u1 * v1 * w1), add_mul, add_mul, add_mul]
  gcongr

theorem norm_tripPsi_le (z b c l μ ν : ℂ) {u u1 v v1 w w1 : ℂ} {B : ℝ} (hu : ‖u‖ ≤ B)
    (hu1 : ‖u1‖ ≤ B) (hv : ‖v‖ ≤ B) (hv1 : ‖v1‖ ≤ B) (hw : ‖w‖ ≤ B) (hw1 : ‖w1‖ ≤ B) :
    ‖tripPsi z b c l μ ν u u1 v v1 w w1‖ ≤
      tripM z b c * (‖l‖ + ‖μ‖ + 2 * ‖ν‖ + 3) * B ^ 3 := by
  set L := ‖l‖ + ‖μ‖ + 2 * ‖ν‖ + 3 with hL
  have h1 := norm_mul_three_le hu1 hv hw
  have h2 := norm_mul_three_le hu hv1 hw
  have h3 := norm_mul_three_le hu hv hw1
  have h4 := norm_mul_three_le hu1 hv1 hw1
  have n2 : ‖(2 : ℂ) * ν‖ = 2 * ‖ν‖ := by rw [norm_mul]; norm_num
  have n3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have l1 : ‖l - (μ + 1) + 2 * ν‖ ≤ L := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le l (μ + 1)
    have := norm_add_le μ 1
    rw [norm_one] at this
    rw [n2]; linarith
  have l2 : ‖l + μ - 1‖ ≤ L := by
    have h5 := norm_sub_le (l + μ) 1
    have h6 := norm_add_le l μ
    rw [norm_one] at h5
    linarith [norm_nonneg ν]
  have l4 : ‖l - (μ + 2 * ν + 3)‖ ≤ L := by
    have h5 := norm_sub_le l (μ + 2 * ν + 3)
    have h6 := norm_add₃_le (a := μ) (b := 2 * ν) (c := 3)
    rw [n2, n3] at h6
    linarith
  rw [tripPsi, tripM, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  refine (norm_add₄_le).trans ?_
  rw [norm_mul _ (u1 * v * w), norm_mul _ (u * v1 * w), norm_mul _ (u * v * w1),
    norm_mul _ (u1 * v1 * w1), norm_mul _ (l - (μ + 1) + 2 * ν), norm_mul _ (l + μ - 1),
    norm_mul _ (l + μ - 1), norm_mul _ (l - (μ + 2 * ν + 3)), add_mul, add_mul, add_mul, add_mul,
    add_mul, add_mul]
  gcongr

/-! ### The regularized value -/

/-- The regularized `∫₀^∞ t^λuvw dt`. -/
noncomputable def tripVal (z b c l μ ν : ℂ) (u u1 v v1 w w1 : ℝ → ℂ) : ℂ :=
  (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ l * (u t * v t * w t)) -
    tripPhi z b c (u 1) (u1 1) (v 1) (v1 1) (w 1) (w1 1) -
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (l - 1) *
      tripPsi z b c l μ ν (u t) (u1 t) (v t) (v1 t) (w t) (w1 t)

/-- `O(t^{−1/2})` on `[1, ∞)`. -/
def HalfDecay (C : ℝ) (u : ℝ → ℂ) : Prop := ∀ t : ℝ, 1 ≤ t → ‖u t‖ ≤ C * t ^ (-(1 / 2) : ℝ)

theorem half_cube {t : ℝ} (ht : 0 < t) (C : ℝ) :
    (C * t ^ (-(1 / 2) : ℝ)) ^ 3 = C ^ 3 * t ^ (-(3 / 2) : ℝ) := by
  rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2) : ℝ)) 3, ← Real.rpow_mul ht.le]; norm_num

theorem tendsto_tripVal {z b c l μ ν : ℂ} (hD : tripDen z b c ≠ 0) (hl : l.re < 3 / 2)
    {u u1 v v1 w w1 : ℝ → ℂ} (hu : BesselPair z μ u u1) (hv : BesselPair b ν v v1)
    (hw : BesselPair c ν w w1) {C : ℝ} (du : HalfDecay C u) (du1 : HalfDecay C u1)
    (dv : HalfDecay C v) (dv1 : HalfDecay C v1) (dw : HalfDecay C w) (dw1 : HalfDecay C w1)
    (hhead : IntegrableOn (fun t : ℝ => (t : ℂ) ^ l * (u t * v t * w t)) (Ioc 0 1)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ l * (u t * v t * w t)) atTop
      (𝓝 (tripVal z b c l μ ν u u1 v v1 w w1)) := by
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ l * (u t * v t * w t)
  set P : ℝ → ℂ := fun t => (t : ℂ) ^ l * tripPhi z b c (u t) (u1 t) (v t) (v1 t) (w t) (w1 t)
  set r : ℝ → ℂ := fun t => (t : ℂ) ^ (l - 1) *
    tripPsi z b c l μ ν (u t) (u1 t) (v t) (v1 t) (w t) (w1 t)
  have hpow : ∀ e : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ e) (Ioi 0) := fun e t ht =>
    (hasDerivAt_cpow_ofReal e ht).continuousAt.continuousWithinAt
  obtain ⟨cu, cu1⟩ := hu.continuousOn
  obtain ⟨cv, cv1⟩ := hv.continuousOn
  obtain ⟨cw, cw1⟩ := hw.continuousOn
  have hf : ContinuousOn f (Ioi 0) := (hpow l).mul ((cu.mul cv).mul cw)
  have hr : ContinuousOn r (Ioi 0) := by
    refine (hpow _).mul ?_
    unfold tripPsi
    exact (((((continuousOn_const.mul ((cu1.mul cv).mul cw)).add
      (continuousOn_const.mul ((cu.mul cv1).mul cw))).add
      (continuousOn_const.mul ((cu.mul cv).mul cw1))).add
      (continuousOn_const.mul ((cu1.mul cv1).mul cw1)))).div_const _
  have hri : IntegrableOn r (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : l.re - 5 / 2 < -1)
      one_pos).const_mul (tripM z b c * (‖l‖ + ‖μ‖ + 2 * ‖ν‖ + 3) * C ^ 3))
      ((hr.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := one_pos.trans ht1
    have h1 := norm_tripPsi_le z b c l μ ν (du t ht1.le) (du1 t ht1.le) (dv t ht1.le) (dv1 t ht1.le)
      (dw t ht1.le) (dw1 t ht1.le)
    rw [half_cube ht0] at h1
    simp only [r]
    rw [norm_mul, norm_cpow_ofReal_pos ht0]
    calc _ ≤ t ^ (l - 1).re * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
        rw [show l.re - 5 / 2 = (l - 1).re + -(3 / 2) by simp; ring, Real.rpow_add ht0]; ring
  have hPt : Tendsto P atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => tripM z b c * C ^ 3 * t ^ (-(3 / 2 - l.re))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 3 / 2 - l.re)).const_mul
        (tripM z b c * C ^ 3)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 1] with t ht1
    have ht0 : 0 < t := one_pos.trans_le ht1
    have h1 := norm_tripPhi_le z b c (du t ht1) (du1 t ht1) (dv t ht1) (dv1 t ht1)
      (dw t ht1) (dw1 t ht1)
    rw [half_cube ht0] at h1
    simp only [P]
    rw [norm_mul, norm_cpow_ofReal_pos ht0]
    calc _ ≤ t ^ l.re * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by
        rw [show -(3 / 2 - l.re) = l.re + -(3 / 2) by ring, Real.rpow_add ht0]; ring
  have hrt := intervalIntegral_tendsto_integral_Ioi 1 hri tendsto_id
  have hmain : ∀ᶠ R : ℝ in atTop, ∫ t in (0 : ℝ)..R, f t =
      (∫ t in Ioc (0 : ℝ) 1, f t) + (P R - P 1 - ∫ t in (1 : ℝ)..R, r t) := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hsub : uIcc 1 R ⊆ Ioi (0 : ℝ) := by
      rw [uIcc_of_le hR]; exact fun t ht => one_pos.trans_le ht.1
    have hfi : IntervalIntegrable f volume 1 R := (hf.mono hsub).intervalIntegrable
    have hri' : IntervalIntegrable r volume 1 R := (hr.mono hsub).intervalIntegrable
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_tripPhi l hD hu hv hw (hsub ht)) (hfi.add hri')
    have hF2 := intervalIntegral.integral_add hfi hri'
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hhead) hfi,
      intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hF3 : ∫ t in (1 : ℝ)..R, (f t + r t) = P R - P 1 := hF
    rw [hF2] at hF3
    linear_combination hF3
  have hP1 : P 1 = tripPhi z b c (u 1) (u1 1) (v 1) (v1 1) (w 1) (w1 1) := by simp [P]
  have hlim := ((hPt.sub_const (P 1)).sub hrt).const_add (∫ t in Ioc (0 : ℝ) 1, f t)
  rw [show (∫ t in Ioc (0 : ℝ) 1, f t) + (0 - P 1 - ∫ t in Ioi (1 : ℝ), r t) =
    tripVal z b c l μ ν u u1 v v1 w w1 by rw [hP1, tripVal]; ring] at hlim
  exact hlim.congr' (hmain.mono fun R hR => hR.symm)

/-! ### `J_μ(at)J_ν(bt)J_ν(ct)t^{1−μ}` -/

/-- The regularized `∫₀^∞ J_μ(at)J_ν(bt)J_ν(ct)t^{1−μ}dt`. -/
noncomputable def tripJ (a b c : ℝ) (μ ν : ℂ) : ℂ :=
  tripVal a b c (1 - μ) μ ν (fun t : ℝ => besselJ μ (a * t)) (fun t : ℝ => besselJ (μ + 1) (a * t))
    (fun t : ℝ => besselJ ν (b * t)) (fun t : ℝ => besselJ (ν + 1) (b * t))
    (fun t : ℝ => besselJ ν (c * t)) (fun t : ℝ => besselJ (ν + 1) (c * t))

/-- The integrand. -/
noncomputable def tripJf (a b c : ℝ) (μ ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 - μ) * (besselJ μ (a * t) * besselJ ν (b * t) * besselJ ν (c * t))

theorem continuousOn_tripJf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (μ ν : ℂ) :
    ContinuousOn (tripJf a b c μ ν) (Ioi 0) :=
  ContinuousOn.mul (fun _t ht => (hasDerivAt_cpow_ofReal _ ht).continuousAt.continuousWithinAt)
    (((continuousOn_besselJ_scaled μ ha).mul (continuousOn_besselJ_scaled ν hb)).mul
      (continuousOn_besselJ_scaled ν hc))

/-- Uniform domination on `(0, 1]`. -/
theorem exists_tripJf_dom {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (μ₀ : ℂ) {ν₀ : ℂ}
    (hν : -1 < ν₀.re) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 1) ∧
      ∀ μ ν : ℂ, ‖μ - μ₀‖ ≤ δ → ‖ν - ν₀‖ ≤ δ → ∀ t ∈ Ioc (0 : ℝ) 1, ‖tripJf a b c μ ν t‖ ≤ g t := by
  set δ := min 1 ((ν₀.re + 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (ν₀.re + 1) / 2 := min_le_right _ _
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖μ₀‖ + 1) (by positivity)
  obtain ⟨B, hB0, hB⟩ := exists_besselJ_mul_ofReal_bound (z := (b : ℂ)) (ofReal_ne_zero.2 hb.ne')
    (ρ := ‖ν₀‖ + 1) (by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_besselJ_mul_ofReal_bound (z := (c : ℂ)) (ofReal_ne_zero.2 hc.ne')
    (ρ := ‖ν₀‖ + 1) (by positivity)
  refine ⟨δ, hδ0, fun t => A * B * C * t ^ (1 + 2 * (ν₀.re - δ)), ?_, fun μ ν hμ hν' t ht => ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hn : ∀ x x₀ : ℂ, ‖x - x₀‖ ≤ δ → ‖x‖ ≤ ‖x₀‖ + 1 := fun x x₀ h => by
    have := norm_sub_norm_le x x₀; linarith
  have hre : ν₀.re - δ ≤ ν.re := by
    have h1 := (abs_le.1 ((abs_re_le_norm _).trans hν')).1
    rw [sub_re] at h1; linarith
  have h1 := hA μ (hn _ _ hμ) t ht.1 ht.2
  have h2 := hB ν (hn _ _ hν') t ht.1 ht.2
  have h3 := hC ν (hn _ _ hν') t ht.1 ht.2
  have h4 : t ^ ν.re ≤ t ^ (ν₀.re - δ) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hre
  have ht0 := ht.1
  rw [tripJf, norm_mul, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re]
  calc _ ≤ t ^ (1 - μ.re) * (A * t ^ μ.re * (B * t ^ (ν₀.re - δ)) * (C * t ^ (ν₀.re - δ))) := by
        gcongr
        · exact h2.trans (by gcongr)
        · exact h3.trans (by gcongr)
    _ = _ := by
      beta_reduce
      rw [show 1 + 2 * (ν₀.re - δ) = (1 - μ.re) + μ.re + (ν₀.re - δ) + (ν₀.re - δ) by ring,
        Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_add ht0]; ring

theorem tripDen_ne {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) : tripDen a b c ≠ 0 := by
  rw [tripDen_eq, neg_ne_zero]
  refine mul_ne_zero ?_ ?_
  · rw [sub_ne_zero]; norm_cast
    intro h
    exact h1 ((sq_eq_sq₀ ha.le (by positivity)).1 h.symm)
  · rw [sub_ne_zero]; norm_cast
    intro h
    rw [← sq_abs (b - c)] at h
    exact h2 ((sq_eq_sq₀ ha.le (abs_nonneg _)).1 h.symm)

/-- The conditionally convergent integral. -/
theorem tendsto_tripJ {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) {μ ν : ℂ} (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, tripJf a b c μ ν t) atTop (𝓝 (tripJ a b c μ ν)) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_uniform ha (‖μ‖ + 1)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb (‖ν‖ + 1)
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_uniform hc (‖ν‖ + 1)
  have hn : ∀ x : ℂ, ‖x + 1‖ ≤ ‖x‖ + 1 := fun x => (norm_add_le _ _).trans (by rw [norm_one])
  have hw : ∀ {D : ℝ} {f : ℝ → ℂ}, D ≤ A + B + C → (∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ D * t ^ (-(1 / 2) : ℝ)) →
      HalfDecay (A + B + C) f := fun hD h t ht => (h t ht).trans (by gcongr)
  obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_tripJf_dom ha hb hc μ hν
  refine tendsto_tripVal (tripDen_ne ha hb hc h1 h2) (by rw [sub_re, one_re]; linarith) (besselPair_J ha μ)
    (besselPair_J hb ν) (besselPair_J hc ν) (hw (by linarith) (hA μ (by linarith)))
    (hw (by linarith) (hA _ (hn μ))) (hw (by linarith) (hB ν (by linarith)))
    (hw (by linarith) (hB _ (hn ν))) (hw (by linarith) (hC ν (by linarith)))
    (hw (by linarith) (hC _ (hn ν))) ?_
  exact hg.mono' (((continuousOn_tripJf ha hb hc μ ν).mono Ioc_subset_Ioi_self).aestronglyMeasurable
    measurableSet_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      hgb μ ν (by simpa using hδ.le) (by simpa using hδ.le) t ht)

/-- The tail integrand. -/
noncomputable def tripJr (a b c : ℝ) (μ ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 - μ - 1) * tripPsi a b c (1 - μ) μ ν (besselJ μ (a * t)) (besselJ (μ + 1) (a * t))
    (besselJ ν (b * t)) (besselJ (ν + 1) (b * t)) (besselJ ν (c * t)) (besselJ (ν + 1) (c * t))

theorem continuousOn_tripJr {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (μ ν : ℂ) :
    ContinuousOn (tripJr a b c μ ν) (Ioi 0) := by
  refine ContinuousOn.mul (fun t ht =>
    (hasDerivAt_cpow_ofReal _ ht).continuousAt.continuousWithinAt) ?_
  have cu := continuousOn_besselJ_scaled μ ha
  have cu1 := continuousOn_besselJ_scaled (μ + 1) ha
  have cv := continuousOn_besselJ_scaled ν hb
  have cv1 := continuousOn_besselJ_scaled (ν + 1) hb
  have cw := continuousOn_besselJ_scaled ν hc
  have cw1 := continuousOn_besselJ_scaled (ν + 1) hc
  unfold tripPsi
  exact (((((continuousOn_const.mul ((cu1.mul cv).mul cw)).add
    (continuousOn_const.mul ((cu.mul cv1).mul cw))).add
    (continuousOn_const.mul ((cu.mul cv).mul cw1))).add
    (continuousOn_const.mul ((cu1.mul cv1).mul cw1)))).div_const _

theorem exists_tripJr_dom {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {μ₀ : ℂ} (ν₀ : ℂ)
    (hμ : -(1 / 2) < μ₀.re) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 1) ∧
      ∀ μ ν : ℂ, ‖μ - μ₀‖ ≤ δ → ‖ν - ν₀‖ ≤ δ → ∀ t ∈ Ioi (1 : ℝ), ‖tripJr a b c μ ν t‖ ≤ g t := by
  set δ := min 1 ((μ₀.re + 1 / 2) / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (μ₀.re + 1 / 2) / 2 := min_le_right _ _
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_uniform ha (‖μ₀‖ + 2)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb (‖ν₀‖ + 2)
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_uniform hc (‖ν₀‖ + 2)
  set M := tripM a b c * ((1 + (‖μ₀‖ + 1)) + (‖μ₀‖ + 1) + 2 * (‖ν₀‖ + 1) + 3)
  have hM := tripM_nonneg (a : ℂ) b c
  refine ⟨δ, hδ0, fun t => M * (A + B + C) ^ 3 * t ^ (-(μ₀.re - δ) - 3 / 2), ?_,
    fun μ ν hμ' hν' t ht => ?_⟩
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have ht1 : (1 : ℝ) < t := ht
  have ht0 : 0 < t := one_pos.trans ht1
  have hn : ∀ x x₀ : ℂ, ‖x - x₀‖ ≤ δ → ‖x‖ ≤ ‖x₀‖ + 1 := fun x x₀ h => by
    have := norm_sub_norm_le x x₀; linarith
  have hn1 : ∀ x x₀ : ℂ, ‖x - x₀‖ ≤ δ → ‖x + 1‖ ≤ ‖x₀‖ + 2 := fun x x₀ h => by
    have h1 := norm_add_le x 1
    rw [norm_one] at h1
    linarith [hn x x₀ h]
  have hre : μ₀.re - δ ≤ μ.re := by
    have h1 := (abs_le.1 ((abs_re_le_norm _).trans hμ')).1
    rw [sub_re] at h1; linarith
  have hp : 0 < t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hw : ∀ {D : ℝ} {x : ℂ}, D ≤ A + B + C → ‖x‖ ≤ D * t ^ (-(1 / 2) : ℝ) →
      ‖x‖ ≤ (A + B + C) * t ^ (-(1 / 2) : ℝ) := fun hD h => h.trans (by gcongr)
  have h1 := norm_tripPsi_le (a : ℂ) b c (1 - μ) μ ν
    (hw (by linarith) (hA μ (by linarith [hn μ μ₀ hμ']) t ht1.le))
    (hw (by linarith) (hA _ (hn1 μ μ₀ hμ') t ht1.le))
    (hw (by linarith) (hB ν (by linarith [hn ν ν₀ hν']) t ht1.le))
    (hw (by linarith) (hB _ (hn1 ν ν₀ hν') t ht1.le))
    (hw (by linarith) (hC ν (by linarith [hn ν ν₀ hν']) t ht1.le))
    (hw (by linarith) (hC _ (hn1 ν ν₀ hν') t ht1.le))
  rw [half_cube ht0] at h1
  have h2 : ‖1 - μ‖ ≤ 1 + (‖μ₀‖ + 1) := by
    have := norm_sub_le 1 μ
    rw [norm_one] at this; linarith [hn μ μ₀ hμ']
  have h3 : t ^ (1 - μ - 1).re ≤ t ^ (-(μ₀.re - δ)) :=
    Real.rpow_le_rpow_of_exponent_le ht1.le (by simp; linarith)
  have h4 := hn μ μ₀ hμ'
  have h5 := hn ν ν₀ hν'
  rw [tripJr, norm_mul, norm_cpow_ofReal_pos ht0]
  calc _ ≤ t ^ (-(μ₀.re - δ)) * (M * ((A + B + C) ^ 3 * t ^ (-(3 / 2) : ℝ))) := by
        gcongr
        refine h1.trans ?_
        simp only [M]
        gcongr
    _ = _ := by
      beta_reduce
      rw [show -(μ₀.re - δ) - 3 / 2 = -(μ₀.re - δ) + -(3 / 2) by ring, Real.rpow_add ht0]; ring

theorem tripJ_eq (a b c : ℝ) (μ ν : ℂ) : tripJ a b c μ ν =
    (∫ t in Ioc (0 : ℝ) 1, tripJf a b c μ ν t) -
      tripPhi a b c (besselJ μ (a * (1 : ℝ))) (besselJ (μ + 1) (a * (1 : ℝ))) (besselJ ν (b * (1 : ℝ)))
        (besselJ (ν + 1) (b * (1 : ℝ))) (besselJ ν (c * (1 : ℝ))) (besselJ (ν + 1) (c * (1 : ℝ))) -
      ∫ t in Ioi (1 : ℝ), tripJr a b c μ ν t := rfl

theorem differentiable_cpow_exp {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun μ => (t : ℂ) ^ f μ :=
  hf.const_cpow (Or.inl (ofReal_ne_zero.2 ht.ne'))

theorem differentiableOn_tripJ_mu {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {ν : ℂ}
    (hν : -1 < ν.re) : DifferentiableOn ℂ (fun μ => tripJ a b c μ ν) {μ | -(1 / 2) < μ.re} := by
  have hU : IsOpen {μ : ℂ | -(1 / 2) < μ.re} := isOpen_lt continuous_const continuous_re
  have hJ : ∀ (t : ℝ), 0 < t → ∀ k : ℂ, Differentiable ℂ fun μ => besselJ (μ + k) (a * t) :=
    fun t ht k => differentiable_besselJ_scaled_nu ha ht k
  have hJ0 : ∀ (t : ℝ), 0 < t → Differentiable ℂ fun μ => besselJ μ (a * t) := fun t ht => by
    simpa using hJ t ht 0
  simp only [tripJ_eq]
  refine (DifferentiableOn.sub ?_ (Differentiable.differentiableOn ?_)).sub ?_
  · refine differentiableOn_param_integral measurableSet_Ioc hU (fun μ =>
      ((continuousOn_tripJf ha hb hc μ ν).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) (fun t ht => ?_) fun μ₀ _ => ?_
    · exact (differentiable_cpow_exp ht.1 (by fun_prop)).mul (((hJ0 t ht.1).mul_const _).mul_const _)
    · obtain ⟨δ, hδ, g, hg, h⟩ := exists_tripJf_dom ha hb hc μ₀ hν
      exact ⟨δ, hδ, g, hg, fun μ hμ t ht => h μ ν hμ (by simpa using hδ.le) t ht⟩
  · have h0 := hJ0 1 one_pos
    have h1 := hJ 1 one_pos 1
    unfold tripPhi
    fun_prop
  · refine differentiableOn_param_integral measurableSet_Ioi hU (fun μ =>
      ((continuousOn_tripJr ha hb hc μ ν).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) (fun t ht => ?_) fun μ₀ hμ₀ => ?_
    · have ht0 : 0 < t := one_pos.trans ht
      have h0 := hJ0 t ht0
      have h1 := hJ t ht0 1
      refine (differentiable_cpow_exp ht0 (by fun_prop)).mul ?_
      unfold tripPsi
      fun_prop
    · obtain ⟨δ, hδ, g, hg, h⟩ := exists_tripJr_dom ha hb hc ν hμ₀
      exact ⟨δ, hδ, g, hg, fun μ hμ t ht => h μ ν hμ (by simpa using hδ.le) t ht⟩

theorem differentiableOn_tripJ_nu {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {μ : ℂ}
    (hμ : -(1 / 2) < μ.re) : DifferentiableOn ℂ (fun ν => tripJ a b c μ ν) {ν | -1 < ν.re} := by
  have hU : IsOpen {ν : ℂ | -1 < ν.re} := isOpen_lt continuous_const continuous_re
  have hJ : ∀ {b : ℝ}, 0 < b → ∀ (t : ℝ), 0 < t → ∀ k : ℂ,
      Differentiable ℂ fun μ => besselJ (μ + k) (b * t) :=
    fun hb t ht k => differentiable_besselJ_scaled_nu hb ht k
  have hJ0 : ∀ {b : ℝ}, 0 < b → ∀ (t : ℝ), 0 < t → Differentiable ℂ fun μ => besselJ μ (b * t) :=
    fun hb t ht => by simpa using hJ hb t ht 0
  simp only [tripJ_eq]
  refine (DifferentiableOn.sub ?_ (Differentiable.differentiableOn ?_)).sub ?_
  · refine differentiableOn_param_integral measurableSet_Ioc hU (fun ν =>
      ((continuousOn_tripJf ha hb hc μ ν).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) (fun t ht => ?_) fun ν₀ hν₀ => ?_
    · have h2 := hJ0 hb t ht.1
      have h3 := hJ0 hc t ht.1
      unfold tripJf
      fun_prop
    · obtain ⟨δ, hδ, g, hg, h⟩ := exists_tripJf_dom ha hb hc μ hν₀
      exact ⟨δ, hδ, g, hg, fun ν hν t ht => h μ ν (by simpa using hδ.le) hν t ht⟩
  · have h0 := hJ0 hb 1 one_pos
    have h1 := hJ hb 1 one_pos 1
    have h2 := hJ0 hc 1 one_pos
    have h3 := hJ hc 1 one_pos 1
    unfold tripPhi
    fun_prop
  · refine differentiableOn_param_integral measurableSet_Ioi hU (fun ν =>
      ((continuousOn_tripJr ha hb hc μ ν).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) (fun t ht => ?_) fun ν₀ _ => ?_
    · have ht0 : 0 < t := one_pos.trans ht
      have h0 := hJ0 hb t ht0
      have h1 := hJ hb t ht0 1
      have h2 := hJ0 hc t ht0
      have h3 := hJ hc t ht0 1
      unfold tripJr tripPsi
      fun_prop
    · obtain ⟨δ, hδ, g, hg, h⟩ := exists_tripJr_dom ha hb hc ν₀ hμ
      exact ⟨δ, hδ, g, hg, fun ν hν t ht => h μ ν (by simpa using hδ.le) hν t ht⟩

end Azurite.DLMF
