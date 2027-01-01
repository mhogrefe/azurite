/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter12.Section2Connection

@[expose] public section

/-!
# DLMF §12.5(i): the integral 12.5.1; the recurrence relations 12.8.2, 12.8.3

`pcfJ s z = ∫₀^∞t^{s−1}e^{−½t²−zt}dt`, `ℜs > 0`, is entire in `z`, `J_s′ = −J_{s+1}`, and `J_{s+2} + zJ_{s+1} = sJ_s` (integration by parts). So
`e^{−¼z²}J_{a+½}(z)` solves 12.2.2, and 12.5.1 (`dlmf_12_5_1`) follows from the values at `z = 0`.

`pcfU_lower` and `pcfU_raise` are 12.8.3 and 12.8.2: `½zU(a, z) − U′(a, z) = U(a − 1, z)`, `U′(a, z) + ½zU(a, z) = −(a + ½)U(a + 1, z)`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### The integral -/

/-- `∫₀^∞t^{s−1}e^{−½t²−zt}dt`. -/
noncomputable def pcfJ (s z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))

theorem norm_pcfJ_integrand_le (s : ℂ) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))‖ ≤ Real.exp (r ^ 2) * (t ^ (s.re - 1) * Real.exp (-(1 / 4) * t ^ 2)) := by
  have hre : |z.re| ≤ r := (abs_re_le_norm z).trans hz
  have h1 : (-(1 / 2 * (t : ℂ) ^ 2 + z * t)).re = -(1 / 2 * t ^ 2 + z.re * t) := by
    rw [neg_re, add_re, re_mul_ofReal, show (1 / 2 * (t : ℂ) ^ 2) = ((1 / 2 * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [norm_mul, norm_cpow_ofReal_pos ht, norm_exp, h1, sub_re, one_re, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 := (abs_le.1 hre).1
  nlinarith [sq_nonneg (t / 2 - r), mul_nonneg ht.le (show 0 ≤ z.re + r by linarith)]

theorem integrableOn_pcfJ_bound {σ : ℝ} (hσ : 0 < σ) (C : ℝ) : IntegrableOn (fun t : ℝ => C * (t ^ (σ - 1) * Real.exp (-(1 / 4) * t ^ 2))) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)).const_mul C

theorem aestronglyMeasurable_pcfJ (s z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact ((hasDerivAt_cpow_ofReal (s - 1) ht).continuousAt.mul (by fun_prop)).continuousWithinAt

theorem integrableOn_pcfJ {s : ℂ} (hs : 0 < s.re) (z : ℂ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) (Ioi 0) :=
  Integrable.mono' (integrableOn_pcfJ_bound hs _) (aestronglyMeasurable_pcfJ s z)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ ht => norm_pcfJ_integrand_le s le_rfl ht))

/-- `J_s′ = −J_{s+1}`. -/
theorem hasDerivAt_pcfJ {s : ℂ} (hs : 0 < s.re) (z : ℂ) : HasDerivAt (pcfJ s) (-pcfJ (s + 1) z) z := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := z) (s := Metric.ball z 1)
    (F := fun z t => (t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t)))
    (F' := fun z t => -((t : ℂ) ^ (s + 1 - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))))
    (bound := fun t => Real.exp ((‖z‖ + 1) ^ 2) * (t ^ ((s + 1).re - 1) * Real.exp (-(1 / 4) * t ^ 2)))
    (Metric.ball_mem_nhds z one_pos) (Eventually.of_forall fun w => aestronglyMeasurable_pcfJ s w) (integrableOn_pcfJ hs z)
    (aestronglyMeasurable_pcfJ (s + 1) z).neg
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht w hw => by
      rw [norm_neg]
      refine norm_pcfJ_integrand_le (s + 1) ?_ ht
      have h1 : ‖w - z‖ < 1 := by rwa [← dist_eq_norm]
      have h2 := norm_sub_norm_le w z
      linarith))
    (integrableOn_pcfJ_bound hs1 _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht w _ => by
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
      have h1 : HasDerivAt (fun w : ℂ => -(1 / 2 * (t : ℂ) ^ 2 + w * (t : ℂ))) (-(t : ℂ)) w := by
        exact ((((hasDerivAt_id w).mul_const (t : ℂ)).const_add (1 / 2 * (t : ℂ) ^ 2)).neg).congr_deriv (by simp)
      refine (h1.cexp.const_mul ((t : ℂ) ^ (s - 1))).congr_deriv ?_
      rw [show s + 1 - 1 = (s - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]; ring))
  refine h.2.congr_deriv ?_
  rw [integral_neg]; rfl

/-- Integration by parts: `J_{s+2} + zJ_{s+1} = sJ_s`. -/
theorem pcfJ_rec {s : ℂ} (hs : 0 < s.re) (z : ℂ) : pcfJ (s + 2) z + z * pcfJ (s + 1) z = s * pcfJ s z := by
  have hs1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hs2 : 0 < (s + 2).re := by simp; linarith
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ s * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t)) with hf
  set f' : ℝ → ℂ := fun t => s * ((t : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) -
    ((t : ℂ) ^ (s + 2 - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t)) + z * ((t : ℂ) ^ (s + 1 - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t)))) with hf'
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h1 : HasDerivAt (fun w : ℂ => -(1 / 2 * w ^ 2 + z * w)) (-((t : ℂ) + z)) (t : ℂ) := by
      refine ((((hasDerivAt_pow 2 (t : ℂ)).const_mul (1 / 2)).add ((hasDerivAt_id (t : ℂ)).const_mul z)).neg).congr_deriv ?_
      push_cast; ring
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := hasDerivAt_cpow_ofReal s ht
    refine (h2.mul h1.cexp.comp_ofReal).congr_deriv ?_
    simp only [hf']
    have hts : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * t := by
      have := cpow_add (s - 1) 1 ht0
      rwa [sub_add_cancel, cpow_one] at this
    rw [show s + 2 - 1 = s + 1 by ring, show s + 1 - 1 = s by ring, cpow_add _ _ ht0, cpow_one, hts]; ring
  have i0 := integrableOn_pcfJ hs z
  have i1 := integrableOn_pcfJ hs1 z
  have i2 := integrableOn_pcfJ hs2 z
  have hi' : IntegrableOn f' (Ioi 0) := (i0.const_mul s).sub (i2.add (i1.const_mul z))
  have hi : IntegrableOn f (Ioi 0) := by simpa only [hf, add_sub_cancel_right] using i1
  have hc : ContinuousAt f 0 := (continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).mul (by fun_prop)
  have h00 : f 0 = 0 := by simp only [hf, ofReal_zero, zero_cpow hs0, zero_mul]
  have hinf : Tendsto f atTop (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi' hi
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi' hinf
  rw [h00, sub_zero] at h
  simp only [hf'] at h
  have e1 := integral_sub (i0.const_mul s) (i2.add (i1.const_mul z))
  have e2 := integral_add i2 (i1.const_mul z)
  simp only [Pi.add_apply] at e1
  rw [e1, e2, integral_const_mul, integral_const_mul] at h
  unfold pcfJ; linear_combination -h

theorem pcfJ_zero {s : ℂ} (hs : 0 < s.re) : pcfJ s 0 = 1 / 2 * Gamma (s / 2) * 2 ^ (s / 2) := by
  have h := integral_cpow_mul_cexp_neg_sq hs (q := 1 / 2) (by norm_num)
  have e : (1 / 2 : ℂ) ^ (-(s / 2)) = 2 ^ (s / 2) := by
    rw [one_div, inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg, inv_inv]
  rw [e] at h
  rw [← h, pcfJ]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp)

/-- `e^{−¼z²}J_{a+½}(z)` solves 12.2.2. -/
theorem isPCFOn_pcfJ {a : ℂ} (ha : -1 / 2 < a.re) : IsPCFOn univ a (fun z => cexp (-(1 / 4 * z ^ 2)) * pcfJ (a + 1 / 2) z)
    (fun z => cexp (-(1 / 4 * z ^ 2)) * (-(z / 2) * pcfJ (a + 1 / 2) z - pcfJ (a + 1 / 2 + 1) z)) := fun z _ => by
  have hs : 0 < (a + 1 / 2).re := by rw [add_re]; norm_num; linarith
  have hs1 : 0 < (a + 1 / 2 + 1).re := by rw [add_re, one_re]; linarith
  have h0 := hasDerivAt_pcfJ hs z
  have h1 := hasDerivAt_pcfJ hs1 z
  have hE := hasDerivAt_exp_quarter z
  have hr := pcfJ_rec hs z
  rw [show a + 1 / 2 + 2 = a + 1 / 2 + 1 + 1 by ring] at hr
  refine ⟨(hE.mul h0).congr_deriv (by ring), (hE.mul ((((hasDerivAt_id z).div_const 2).neg.mul h0).sub h1)).congr_deriv ?_⟩
  simp only [id, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  linear_combination cexp (-(1 / 4 * z ^ 2)) * hr

/-- **DLMF 12.5.1**: `U(a, z) = (e^{−¼z²}/Γ(½ + a))∫₀^∞t^{a−½}e^{−½t²−zt}dt`, `ℜa > −½`. -/
theorem dlmf_12_5_1 {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) : pcfU a z =
    cexp (-(1 / 4 * z ^ 2)) / Gamma (1 / 2 + a) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t)) := by
  have hs : 0 < (a + 1 / 2).re := by rw [add_re]; norm_num; linarith
  have hs1 : 0 < (a + 1 / 2 + 1).re := by rw [add_re, one_re]; linarith
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rwa [add_comm])
  have hq : 0 < (1 / 4 + a / 2).re := by
    rw [show 1 / 4 + a / 2 = (a + 1 / 2) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]; positivity
  have hGq : Gamma (1 / 4 + a / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hq
  have hGp : Gamma (3 / 4 + a / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [show 3 / 4 + a / 2 = 1 / 4 + a / 2 + ((1 / 2 : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]; linarith)
  have hdup := Complex.Gamma_mul_Gamma_add_half (1 / 4 + a / 2)
  rw [show 1 / 4 + a / 2 + 1 / 2 = 3 / 4 + a / 2 by ring, show 2 * (1 / 4 + a / 2) = 1 / 2 + a by ring, show 1 - (1 / 2 + a) = 1 / 2 - a by ring] at hdup
  have p1 : (2 : ℂ) ^ (1 / 2 - a) * 2 ^ (a / 2 + 1 / 4) * 2 ^ (a / 2 + 1 / 4) = 2 := by
    rw [← cpow_add _ _ h2, ← cpow_add _ _ h2, show 1 / 2 - a + (a / 2 + 1 / 4) + (a / 2 + 1 / 4) = 1 by ring, cpow_one]
  have p2 : (2 : ℂ) ^ (1 / 2 - a) * 2 ^ (a / 2 + 3 / 4) * 2 ^ (a / 2 - 1 / 4) = 2 := by
    rw [← cpow_add _ _ h2, ← cpow_add _ _ h2, show 1 / 2 - a + (a / 2 + 3 / 4) + (a / 2 - 1 / 4) = 1 by ring, cpow_one]
  have n1 : (2 : ℂ) ^ (a / 2 + 1 / 4) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
  have n2 : (2 : ℂ) ^ (a / 2 - 1 / 4) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
  have key : ∀ z, Gamma (1 / 2 + a) * pcfU a z = 1 * (cexp (-(1 / 4 * z ^ 2)) * pcfJ (a + 1 / 2) z) + 0 * pcfU a z := by
    refine pcf_comb_eq (isPCFOn_pcfU a) (isPCFOn_pcfJ ha) (isPCFOn_pcfU a) ?_ ?_
    · rw [(pcf_values a).1.1, pcfJ_zero hs, pcfU0, show (a + 1 / 2) / 2 = 1 / 4 + a / 2 by ring, show (1 / 4 + a / 2 : ℂ) = a / 2 + 1 / 4 by ring]
      rw [show (1 / 4 + a / 2 : ℂ) = a / 2 + 1 / 4 by ring] at hdup
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.exp_zero, one_mul, zero_mul, add_zero]
      rw [← mul_div_assoc, div_eq_iff (mul_ne_zero n1 hGp)]
      linear_combination (-(1 / 2) * 2 ^ (a / 2 + 1 / 4) * 2 ^ (a / 2 + 1 / 4)) * hdup - (Gamma (1 / 2 + a) * √π / 2) * p1
    · rw [(pcf_values a).1.2, pcfJ_zero hs1, pcfU1, show (a + 1 / 2 + 1) / 2 = 3 / 4 + a / 2 by ring, show (3 / 4 + a / 2 : ℂ) = a / 2 + 3 / 4 by ring]
      rw [show (3 / 4 + a / 2 : ℂ) = a / 2 + 3 / 4 by ring] at hdup
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.exp_zero, one_mul, zero_mul, add_zero, zero_div, zero_sub]
      rw [mul_neg, neg_inj, ← mul_div_assoc, div_eq_iff (mul_ne_zero n2 hGq)]
      linear_combination (-(1 / 2) * 2 ^ (a / 2 + 3 / 4) * 2 ^ (a / 2 - 1 / 4)) * hdup - (Gamma (1 / 2 + a) * √π / 2) * p2
  have hk := key z
  rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) = pcfJ (a + 1 / 2) z by
    rw [pcfJ, show a + 1 / 2 - 1 = a - 1 / 2 by ring], div_mul_eq_mul_div, eq_div_iff hG]
  linear_combination hk

/-! ### Raising and lowering -/

/-- **DLMF 12.8.3**: `U′(a, z) − ½zU(a, z) + U(a − 1, z) = 0`. -/
theorem pcfU_lower (a z : ℂ) : pcfU (a - 1) z = z / 2 * pcfU a z - pcfUD a z := by
  have h : IsPCFOn univ (a - 1) (fun z => z / 2 * pcfU a z - pcfUD a z) (fun z => 1 / 2 * pcfU a z + z / 2 * pcfUD a z - (1 / 4 * z ^ 2 + a) * pcfU a z) := fun z _ => by
    obtain ⟨h1, h2⟩ := isPCFOn_pcfU a z (mem_univ z)
    have hz : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    have hq : HasDerivAt (fun z : ℂ => 1 / 4 * z ^ 2 + a) (z / 2) z := ((hasDerivAt_quarter_sq z).add_const a).congr_deriv (by ring)
    exact ⟨((hz.mul h1).sub h2).congr_deriv (by ring), (((h1.const_mul (1 / 2)).add (hz.mul h2)).sub (hq.mul h1)).congr_deriv (by ring)⟩
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values a
  obtain ⟨⟨v0, v1⟩, -⟩ := pcf_values (a - 1)
  refine (isPCFOn_pcfU (a - 1)).ext h ?_ ?_ z
  · rw [v0, u0, u1, pcfU0, pcfU1, show (a - 1) / 2 + 1 / 4 = a / 2 - 1 / 4 by ring, show 3 / 4 + (a - 1) / 2 = 1 / 4 + a / 2 by ring]; ring
  · have hG := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 4 + (a - 1) / 2)
    rw [show 1 / 4 + (a - 1) / 2 + 1 = 3 / 4 + a / 2 by ring] at hG
    have hp : (2 : ℂ) ^ (a / 2 + 1 / 4) = 2 * 2 ^ ((a - 1) / 2 - 1 / 4) := by
      rw [show a / 2 + 1 / 4 = (a - 1) / 2 - 1 / 4 + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one, mul_comm]
    rw [v1, u0, u1, pcfU1, pcfU0, div_eq_mul_inv _ (_ * Gamma (1 / 4 + (a - 1) / 2)), mul_inv, hG, hp, div_eq_mul_inv _ (_ * Gamma (3 / 4 + a / 2)), mul_inv, mul_inv]
    ring

/-- **DLMF 12.8.2**: `U′(a, z) + ½zU(a, z) + (a + ½)U(a + 1, z) = 0`. -/
theorem pcfU_raise (a z : ℂ) : pcfUD a z + z / 2 * pcfU a z = -(a + 1 / 2) * pcfU (a + 1) z := by
  have h : IsPCFOn univ (a + 1) (fun z => pcfUD a z + z / 2 * pcfU a z) (fun z => (1 / 4 * z ^ 2 + a) * pcfU a z + (1 / 2 * pcfU a z + z / 2 * pcfUD a z)) := fun z _ => by
    obtain ⟨h1, h2⟩ := isPCFOn_pcfU a z (mem_univ z)
    have hz : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    have hq : HasDerivAt (fun z : ℂ => 1 / 4 * z ^ 2 + a) (z / 2) z := ((hasDerivAt_quarter_sq z).add_const a).congr_deriv (by ring)
    exact ⟨(h2.add (hz.mul h1)).congr_deriv (by ring), ((hq.mul h1).add ((h1.const_mul (1 / 2)).add (hz.mul h2))).congr_deriv (by ring)⟩
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values a
  obtain ⟨⟨v0, v1⟩, -⟩ := pcf_values (a + 1)
  have e := pcf_comb_eq h (isPCFOn_pcfU (a + 1)) (isPCFOn_pcfU (a + 1)) (A := 1) (B := -(a + 1 / 2)) (C := 0) ?_ ?_ z
  · linear_combination e
  · have hG := inv_Gamma_eq_mul_inv_Gamma_add_one (1 / 4 + a / 2)
    rw [show 1 / 4 + a / 2 + 1 = 3 / 4 + (a + 1) / 2 by ring] at hG
    have hp : (2 : ℂ) ^ ((a + 1) / 2 + 1 / 4) = 2 * 2 ^ (a / 2 - 1 / 4) := by
      rw [show (a + 1) / 2 + 1 / 4 = a / 2 - 1 / 4 + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one, mul_comm]
    rw [u0, u1, v0, pcfU1, pcfU0, pcfU0, div_eq_mul_inv _ (_ * Gamma (1 / 4 + a / 2)), mul_inv, hG, hp, div_eq_mul_inv _ (_ * Gamma (3 / 4 + (a + 1) / 2)), mul_inv, mul_inv]
    ring
  · rw [u0, u1, v1, pcfU1, pcfU0, pcfU1, show (a + 1) / 2 - 1 / 4 = a / 2 + 1 / 4 by ring, show 1 / 4 + (a + 1) / 2 = 3 / 4 + a / 2 by ring]; ring

end Azurite.DLMF
