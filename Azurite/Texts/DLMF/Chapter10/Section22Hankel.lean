/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22HankelK

@[expose] public section

/-!
# DLMF §10.22(v): the Hankel transform, 10.22.76 and 10.22.77

`tendsto_hankel_error`: `∫_l^∞ f(y)(K_R(x,y) − (1/π)sin(R(y−x))/(y−x))dy → 0`, for
`K_R(x,y) = ∫₀^R (xt)^{1/2}J_ν(xt)(yt)^{1/2}J_ν(yt)dt`, from `hankel_kernel_near` (`y ≥ ½x`),
`hankel_kernel_far` (`y ≤ ½x`) and Riemann–Lebesgue. Then `transform_inversion`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- The weight `1 + y^{min(ν+½,0)}`. -/
noncomputable def htWeight (ν y : ℝ) : ℝ := 1 + y ^ min (ν + 1 / 2) 0

theorem one_le_htWeight (ν : ℝ) {y : ℝ} (hy : 0 < y) : 1 ≤ htWeight ν y := by
  have := Real.rpow_pos_of_pos hy (min (ν + 1 / 2) 0)
  unfold htWeight; linarith

theorem htWeight_mul_le (ν : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    htWeight ν (y * t) ≤ htWeight ν t * htWeight ν y := by
  have h1 := Real.rpow_pos_of_pos hy (min (ν + 1 / 2) 0)
  have h2 := Real.rpow_pos_of_pos ht (min (ν + 1 / 2) 0)
  unfold htWeight
  rw [Real.mul_rpow hy.le ht.le]; nlinarith

theorem exists_jr_bound (ν : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → |jr ν s| ≤ C * htWeight ν s := by
  obtain ⟨C, hC0, hC⟩ := exists_sJ_bound ν
  refine ⟨C, hC0, fun s hs => ?_⟩
  have h := hC s (ofReal_mem_quad hs)
  rw [ofReal_im, Real.exp_zero, mul_one, norm_real, Real.norm_of_nonneg hs.le] at h
  exact (abs_re_le_norm _).trans h

/-- `w(t)²` is integrable at `0` (`ν > −1`). -/
theorem integrableOn_htWeight_sq {ν : ℝ} (hν : -1 < ν) (R : ℝ) :
    IntegrableOn (fun t => htWeight ν t * htWeight ν t) (Ioc 0 R) := by
  set μ := min (ν + 1 / 2) 0 with hμ
  have hμ1 : -(1 / 2) < μ := lt_min (by linarith) (by norm_num)
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioc_eq_empty (not_lt.2 hR)]; exact integrableOn_empty
  have i1 : IntegrableOn (fun t : ℝ => t ^ (μ + μ)) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have i2 : IntegrableOn (fun t : ℝ => t ^ μ) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have i3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 R) := integrableOn_const (by simp)
  refine ((i3.add (i2.const_mul 2)).add i1).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Pi.add_apply, htWeight, ← hμ]
  rw [Real.rpow_add ht.1]; ring

theorem hankel_fubini_bound {ν : ℝ} {x : ℝ} (hx : 0 < x) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, 0 < y → ∀ t ∈ Ioi (0 : ℝ),
      |jr ν (x * t) * jr ν (y * t)| ≤ C * (htWeight ν t * htWeight ν t) * htWeight ν y := by
  obtain ⟨C, hC0, hC⟩ := exists_jr_bound ν
  have hwx := one_le_htWeight ν hx
  refine ⟨C * C * htWeight ν x, by positivity, fun y hy t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have a1 := one_le_htWeight ν ht0
  have a2 := one_le_htWeight ν hy
  have a3 := one_le_htWeight ν (mul_pos hx ht0)
  have a4 := one_le_htWeight ν (mul_pos hy ht0)
  rw [abs_mul]
  calc _ ≤ C * htWeight ν (x * t) * (C * htWeight ν (y * t)) := by
        gcongr
        · exact hC _ (mul_pos hx ht0)
        · exact hC _ (mul_pos hy ht0)
    _ ≤ C * (htWeight ν t * htWeight ν x) * (C * (htWeight ν t * htWeight ν y)) := by
        gcongr
        · exact htWeight_mul_le ν hx ht0
        · exact htWeight_mul_le ν hy ht0
    _ = _ := by ring

/-- The truncated kernel. -/
noncomputable def htK (ν R x y : ℝ) : ℝ := ∫ t in (0 : ℝ)..R, jr ν (x * t) * jr ν (y * t)

theorem htK_comm (ν R x y : ℝ) : htK ν R x y = htK ν R y x := by
  unfold htK; simp only [mul_comm]

theorem htK_decomp_comm (ν R x y : ℝ) :
    htK ν R x y - 1 / π * (Real.sin (R * (y - x)) / (y - x)) - htOsc (htPh ν / π) R (x + y) =
      htK ν R y x - 1 / π * (Real.sin (R * (x - y)) / (x - y)) - htOsc (htPh ν / π) R (y + x) := by
  rw [htK_comm ν R x y, add_comm x y, show R * (y - x) = -(R * (x - y)) by ring, Real.sin_neg,
    show y - x = -(x - y) by ring, neg_div_neg_eq]

theorem continuousOn_jr_scaled (ν : ℝ) :
    ContinuousOn (Function.uncurry fun y t : ℝ => jr ν (y * t)) (Ioi 0 ×ˢ Ioi 0) :=
  (continuousOn_jr ν).comp (by fun_prop) fun _ hp => mul_pos hp.1 hp.2

theorem integrableOn_hankK {ν : ℝ} (hν : -1 < ν) {l x : ℝ} (hl : 0 ≤ l) (hx : l < x) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi l)) (hw : IntegrableOn (fun y => htWeight ν y * ‖f y‖) (Ioi l)) {R : ℝ}
    (hR : 0 ≤ R) : IntegrableOn (fun y => f y * (htK ν R x y : ℂ)) (Ioi l) := by
  obtain ⟨C, hC0, hC⟩ := hankel_fubini_bound (ν := ν) (hl.trans_lt hx)
  exact (transform_fubini (b := fun t => C * (htWeight ν t * htWeight ν t)) (w := htWeight ν)
    (Φ := fun y t => jr ν (y * t)) hx
    ((continuousOn_jr_scaled ν).mono (prod_mono (Ioi_subset_Ioi hl) le_rfl))
    (fun R => (integrableOn_htWeight_sq hν R).const_mul C)
    (fun y hy t ht => hC y (hl.trans_lt hy) t ht) hf hw hR).1

theorem tendsto_hankel_error {ν : ℝ} (hν : -1 < ν) {l x δ : ℝ} (hl : 0 ≤ l) (hδ : 0 < δ)
    (hδx : l < x - δ) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi l))
    (hw : IntegrableOn (fun y => htWeight ν y * ‖f y‖) (Ioi l)) :
    Tendsto (fun R : ℝ => ∫ y in Ioi l, f y * ((htK ν R x y -
      1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hlx : l < x := by linarith
  have hx : 0 < x := hl.trans_lt hlx
  have hπ := Real.pi_pos
  obtain ⟨C, r, hC0, hr, hC⟩ := hankel_kernel_near hν
  obtain ⟨C', r', hC0', hr', hC'⟩ := hankel_kernel_far hν
  obtain ⟨o1, o2⟩ := tendsto_osc (l := l) (s := x) hx
    (fun y hy => by linarith [hl.trans_lt hy]) hf (htPh ν / π)
  have hosc : ∀ R y : ℝ, ((htPh ν / π * cexp (I * (R * (y + x))) / (I * (y + x))).re : ℝ) =
      htOsc (htPh ν / π) R (x + y) := fun R y => by
    rw [htOsc]; push_cast; rw [add_comm (y : ℂ) x]
  simp only [hosc] at o1 o2
  have hdir : ∀ R : ℝ, IntegrableOn (fun y : ℝ => f y *
      ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)) (Ioi l) := fun R => by
    refine Integrable.mul_bdd (c := 1 / π * |R|) hf ?_ (Eventually.of_forall fun y => ?_)
    · exact (by fun_prop : Measurable fun y : ℝ =>
        ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ)).aestronglyMeasurable
    · rw [norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / π)]
      gcongr
      exact abs_sinc_le R (y - x)
  set d : ℝ → ℝ → ℝ := fun R y => htK ν R x y - 1 / π * (Real.sin (R * (y - x)) / (y - x)) -
    htOsc (htPh ν / π) R (x + y) with hd
  have hdi : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun y => f y * (d R y : ℂ)) (Ioi l) := fun R hR => by
    refine (((integrableOn_hankK hν hl hlx hf hw hR).sub (hdir R)).sub (o1 R)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [hd, Pi.sub_apply]; push_cast; ring
  have hph : ‖htPh ν / π‖ = 1 / π := by
    rw [norm_div, norm_hankPh, norm_real, Real.norm_of_nonneg hπ.le]
  -- the two regions
  have hnear : ∀ R y : ℝ, 0 < R → 0 < y → y ≠ x → r ≤ min x y * R → |d R y| ≤
      Real.exp (-(R * (x + y))) / (x + y) + min (C * (1 / x + 1 / y) * (π / 2))
        (C * (1 / x + 1 / y) * (π / (2 * (|y - x| * R)))) := fun R y hR hy hyx hr => by
    rcases lt_or_gt_of_ne hyx with h | h
    · have h1 := hC y x R hy h hR (by rwa [min_eq_right h.le] at hr)
      simp only [hd]
      rw [htK_decomp_comm, abs_of_neg (sub_neg.2 h), neg_sub, add_comm x y, add_comm (1 / x)]
      exact h1
    · have h1 := hC x y R hx h hR (by rwa [min_eq_left h.le] at hr)
      rw [abs_of_pos (sub_pos.2 h)]
      exact h1
  set K : ℝ := 1 / x + C * (3 / x) * (π / 2) + (2 * C' / x + 3 / x) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmain := tendsto_dominated_error (x := x) (C := K) hw (d := d) (by
      filter_upwards [eventually_ge_atTop 0] with R hR using (hdi R hR).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * r / x),
        eventually_ge_atTop (r' / x)] with R hR1 hR2 hR3 y hy hyx
      have hy0 : 0 < y := hl.trans_lt hy
      have hR0 : 0 < R := by linarith
      have hw1 := one_le_htWeight ν hy0
      rw [div_le_iff₀ hx] at hR2 hR3
      rcases le_or_gt (x / 2) y with h | h
      · have h1 := hnear R y hR0 hy0 hyx (by
          have : x / 2 ≤ min x y := le_min (by linarith) h
          nlinarith)
        have h2 : Real.exp (-(R * (x + y))) / (x + y) ≤ 1 / x := by
          gcongr
          · exact Real.exp_le_one_iff.2 (by nlinarith)
          · linarith
        have h3 : 1 / x + 1 / y ≤ 3 / x := by
          have : 1 / y ≤ 2 / x := by rw [div_le_div_iff₀ hy0 hx]; linarith
          calc _ ≤ 1 / x + 2 / x := by linarith
            _ = _ := by ring
        have h4 : C * (1 / x + 1 / y) * (π / 2) ≤ C * (3 / x) * (π / 2) := by gcongr
        have h5 : 0 ≤ 2 * C' / x + 3 / x := by positivity
        have h6 := min_le_left (C * (1 / x + 1 / y) * (π / 2))
          (C * (1 / x + 1 / y) * (π / (2 * (|y - x| * R))))
        calc _ ≤ K := by rw [hK]; linarith
          _ ≤ _ := le_mul_of_one_le_right hK0 hw1
      · have hyx' : y < x := by linarith
        have hx2 : x / 2 ≤ x - y := by linarith
        have h1 := hC' y x R hy0 hyx' hR1 (by linarith)
        have h2 : |htK ν R x y| ≤ 2 * C' / x * htWeight ν y := by
          rw [htK_comm]
          refine h1.trans ?_
          rw [div_le_iff₀ (by linarith)]
          have h7 : 0 ≤ C' * htWeight ν y := by positivity
          calc C' * htWeight ν y = 2 * C' / x * htWeight ν y * (x / 2) := by field_simp
            _ ≤ _ := by gcongr
        have h3 : |1 / π * (Real.sin (R * (y - x)) / (y - x))| ≤ 2 / x := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π), abs_div, abs_of_neg (sub_neg.2 hyx'),
            neg_sub]
          have h8 : 1 / π ≤ 1 := by rw [div_le_one hπ]; linarith [Real.pi_gt_three]
          calc _ ≤ 1 * (1 / (x / 2)) := by
                gcongr
                exact Real.abs_sin_le_one _
            _ = _ := by field_simp
        have h4 : |htOsc (htPh ν / π) R (x + y)| ≤ 1 / x := by
          refine (norm_osc_le R (by linarith : 0 < x + y)).trans ?_
          rw [hph]
          have h8 : 1 / π ≤ 1 := by rw [div_le_one hπ]; linarith [Real.pi_gt_three]
          gcongr
          linarith
        have h5 : 0 ≤ 1 / x + C * (3 / x) * (π / 2) := by positivity
        have h6 : |d R y| ≤ 2 * C' / x * htWeight ν y + 2 / x + 1 / x := by
          simp only [hd]
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h2 h3)) h4)
        have h7 : 2 / x + 1 / x ≤ 3 / x * htWeight ν y := by
          calc _ = 3 / x := by ring
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hw1
        calc _ ≤ (2 * C' / x + 3 / x) * htWeight ν y := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by linarith))
    (fun y hy hyx => by
      have hy0 : 0 < y := hl.trans_lt hy
      have habs : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hyx)
      have t1 : Tendsto (fun R : ℝ => Real.exp (-(R * (x + y))) / (x + y)) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_mul_const (by linarith : 0 < x + y))).div_const (x + y)
        simpa using this
      have t2 : Tendsto (fun R : ℝ => C * (1 / x + 1 / y) * (π / (2 * (|y - x| * R)))) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => 2 * (|y - x| * R)) atTop atTop :=
          (tendsto_id.const_mul_atTop habs).const_mul_atTop two_pos
        simpa using (h1.const_div_atTop π).const_mul (C * (1 / x + 1 / y))
      have t3 := t1.add t2
      rw [add_zero] at t3
      refine squeeze_zero_norm' ?_ t3
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r / min x y)] with R hR hR2
      rw [div_le_iff₀ (lt_min hx hy0)] at hR2
      refine (hnear R y hR hy0 hyx (by linarith)).trans ?_
      gcongr
      exact min_le_right _ _)
  have hsum := hmain.add o2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← integral_add (hdi R hR) (o1 R)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hd]; push_cast; ring

/-! ### DLMF 10.22.76 and 10.22.77 -/

/-- **DLMF 10.22.76** (definition): the Hankel transform
`g(y) = ∫₀^∞ f(x)J_ν(xy)(xy)^{1/2}dx`. -/
noncomputable def hankelTransform (ν : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), f x * besselJ ν (x * y) * (√(x * y) : ℝ)

theorem jr_mul_ofReal (ν : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (jr ν (x * y) : ℂ) = besselJ ν (x * y) * (√(x * y) : ℝ) := by
  have hxy := mul_pos hx hy
  rw [← sJ_ofReal ν hxy, sJ, ofReal_cpow_half_sqrt hxy.le, ofReal_mul]; ring

/-- DLMF's integrability conditions give the weighted one. -/
theorem integrableOn_htWeight_mul {ν : ℝ} {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hf1 : ν < -(1 / 2) → IntegrableOn (fun x => x ^ (ν + 1 / 2) * ‖f x‖) (Ioc 0 1)) :
    IntegrableOn (fun y => htWeight ν y * ‖f y‖) (Ioi 0) := by
  rcases lt_or_ge ν (-(1 / 2)) with h | h
  · have hμ : min (ν + 1 / 2) 0 = ν + 1 / 2 := min_eq_left (by linarith)
    have i1 := hf1 h
    have i2 : IntegrableOn (fun x => x ^ (ν + 1 / 2) * ‖f x‖) (Ioi 1) := by
      have hf2 := (hf.mono_set (Ioi_subset_Ioi zero_le_one)).norm
      refine Integrable.mono' hf2 ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ hf2.aestronglyMeasurable
        exact (by fun_prop : Measurable fun x : ℝ => x ^ (ν + 1 / 2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : (1 : ℝ) < x := hx
        have hp : 0 ≤ x ^ (ν + 1 / 2) := Real.rpow_nonneg (by linarith) _
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith))
    have i3 := i1.union i2
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at i3
    refine (hf.norm.add i3).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, htWeight, hμ]; ring
  · have hμ : min (ν + 1 / 2) 0 = 0 := min_eq_right (by linarith)
    refine (hf.norm.const_mul 2).congr (Eventually.of_forall fun y => ?_)
    simp only [htWeight, hμ, Real.rpow_zero]; ring

/-- **DLMF 10.22.77** (Hankel's inversion theorem), `ν > −1`: if `∫₀^∞|f| < ∞` (and, for `ν < −½`,
`∫₀^1 x^{ν+½}|f(x)|dx < ∞`) and `f` has bounded variation near `y > 0`, then
`∫₀^∞ g(x)J_ν(xy)(xy)^{1/2}dx = ½(f(y+) + f(y−))` (as `lim_{R→∞}∫₀^R`), `g` the Hankel transform. -/
theorem dlmf_10_22_77 {ν : ℝ} (hν : -1 < ν) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hf1 : ν < -(1 / 2) → IntegrableOn (fun x => x ^ (ν + 1 / 2) * ‖f x‖) (Ioc 0 1)) {y δ : ℝ}
    (hδ : 0 < δ) (hδy : δ < y) (hbv : BoundedVariationOn f (Icc (y - δ) (y + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] y) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] y) (𝓝 Lm)) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
      hankelTransform ν f x * besselJ ν (x * y) * (√(x * y) : ℝ)) atTop (𝓝 ((Lp + Lm) / 2)) := by
  have hy : 0 < y := hδ.trans hδy
  have hw := integrableOn_htWeight_mul hf hf1
  obtain ⟨C, hC0, hC⟩ := hankel_fubini_bound (ν := ν) hy
  have h := transform_inversion (l := 0) (b := fun t => C * (htWeight ν t * htWeight ν t)) (w := htWeight ν)
    (Φ := fun y t => jr ν (y * t)) hδ (by linarith) (continuousOn_jr_scaled ν)
    (fun R => (integrableOn_htWeight_sq hν R).const_mul C) (fun z hz t ht => hC z hz t ht) hf hw hbv hp hm
    (tendsto_hankel_error hν le_rfl hδ (by linarith) hf hw)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hR] at ht
  have e : ∫ z in Ioi (0 : ℝ), (jr ν (z * t) : ℂ) * f z = hankelTransform ν f t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    beta_reduce
    rw [jr_mul_ofReal ν hz ht.1]; ring
  rw [e, jr_mul_ofReal ν hy ht.1, mul_comm y t, mul_comm (y : ℂ) t]; ring

/-- 10.22.77 at a point of continuity: the value is `f(y)`. -/
theorem dlmf_10_22_77_continuousAt {ν : ℝ} (hν : -1 < ν) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hf1 : ν < -(1 / 2) → IntegrableOn (fun x => x ^ (ν + 1 / 2) * ‖f x‖) (Ioc 0 1)) {y δ : ℝ}
    (hδ : 0 < δ) (hδy : δ < y) (hbv : BoundedVariationOn f (Icc (y - δ) (y + δ)))
    (hc : ContinuousAt f y) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
      hankelTransform ν f x * besselJ ν (x * y) * (√(x * y) : ℝ)) atTop (𝓝 (f y)) := by
  have h := dlmf_10_22_77 hν hf hf1 hδ hδy hbv (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h

end Azurite.DLMF
