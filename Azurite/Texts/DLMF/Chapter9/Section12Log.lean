/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12Asym
public import Azurite.Texts.DLMF.Chapter5.Section9Psi

@[expose] public section

/-!
# DLMF §9.12(viii): integrals of the Scorer functions (9.12.30, 9.12.31)

The constant `(2γ + ln 3)/3`: `∫_0^∞ (e^{−u³} − e^{−u})/u du = 2γ/3`
(`integral_exp_cube_sub_exp_div`), as the `s → 0+` limit of
`∫_0^∞ u^{s−1}(e^{−u³} − e^{−u}) du = Γ(s/3)/3 − Γ(s) = (Γ(1 + s/3) − Γ(1 + s))/s → −Γ′(1)·2/3`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `|e^{−u³} − e^{−u}| ≤ e^{1−u}`, and `≤ u` for `u ≤ 1`. -/
theorem abs_exp_cube_sub_exp_le {u : ℝ} (hu : 0 < u) :
    |Real.exp (-u ^ 3) - Real.exp (-u)| ≤ Real.exp (1 - u) ∧
      (u ≤ 1 → |Real.exp (-u ^ 3) - Real.exp (-u)| ≤ u) := by
  rcases le_or_gt u 1 with h | h
  · have hc : u ^ 3 ≤ u := by nlinarith [sq_nonneg u, mul_pos hu hu]
    have hle : Real.exp (-u) ≤ Real.exp (-u ^ 3) := Real.exp_le_exp.2 (by linarith)
    -- `e^b − e^a ≤ (b − a)e^b` for `a ≤ b`
    have hcv : Real.exp (-u ^ 3) - Real.exp (-u) ≤ (u - u ^ 3) * Real.exp (-u ^ 3) := by
      have := Real.add_one_le_exp (-u + u ^ 3)
      have he : Real.exp (-u) = Real.exp (-u + u ^ 3) * Real.exp (-u ^ 3) := by
        rw [← Real.exp_add]; ring_nf
      rw [he]; nlinarith [Real.exp_pos (-u ^ 3)]
    have h1 : Real.exp (-u ^ 3) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pow_pos hu 3])
    have hD : |Real.exp (-u ^ 3) - Real.exp (-u)| ≤ u := by
      rw [abs_of_nonneg (by linarith)]
      nlinarith [pow_pos hu 3]
    refine ⟨hD.trans (h.trans ?_), fun _ => hD⟩
    exact Real.one_le_exp_iff.2 (by linarith) |>.trans_eq' rfl |>.trans (le_of_eq rfl)
  · have hc : u ≤ u ^ 3 := by nlinarith [sq_nonneg u]
    have hle : Real.exp (-u ^ 3) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    refine ⟨?_, fun h' => absurd h' (not_le.2 h)⟩
    rw [abs_of_nonpos (by linarith)]
    have : Real.exp (-u) ≤ Real.exp (1 - u) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-u ^ 3)]

/-- `u^{s−1}|e^{−u³} − e^{−u}| ≤ 2e^{1−u}` for `0 ≤ s < 1`. -/
theorem rpow_mul_exp_cube_sub_exp_le {u s : ℝ} (hu : 0 < u) (hs : s ∈ Ico (0 : ℝ) 1) :
    ‖u ^ (s - 1) * (Real.exp (-u ^ 3) - Real.exp (-u))‖ ≤ 2 * Real.exp (1 - u) := by
  obtain ⟨h1, h2⟩ := abs_exp_cube_sub_exp_le hu
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]
  have he : 0 < Real.exp (1 - u) := Real.exp_pos _
  rcases le_or_gt u 1 with h | h
  · have hr : u ^ (s - 1) ≤ u⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hu h (by linarith [hs.1])
    have h3 := h2 h
    have : u ^ (s - 1) * |Real.exp (-u ^ 3) - Real.exp (-u)| ≤ u⁻¹ * u :=
      mul_le_mul hr h3 (abs_nonneg _) (by positivity)
    rw [inv_mul_cancel₀ hu.ne'] at this
    have : 1 ≤ Real.exp (1 - u) := Real.one_le_exp_iff.2 (by linarith)
    linarith
  · have hr : u ^ (s - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith [hs.2])
    have : u ^ (s - 1) * |Real.exp (-u ^ 3) - Real.exp (-u)| ≤ 1 * Real.exp (1 - u) :=
      mul_le_mul hr h1 (abs_nonneg _) zero_le_one
    linarith

/-- `∫_0^∞ u^{s−1}(e^{−u³} − e^{−u}) du = Γ(s/3)/3 − Γ(s)` for `s > 0`. -/
theorem integral_rpow_mul_exp_cube_sub_exp {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * (Real.exp (-u ^ 3) - Real.exp (-u)) =
      Real.Gamma (s / 3) / 3 - Real.Gamma s := by
  have hq : -1 < s - 1 := by linarith
  have i1 : IntegrableOn (fun u : ℝ => u ^ (s - 1) * Real.exp (-u ^ 3)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_rpow hq (by norm_num : (0 : ℝ) < 3)).congr_fun
      (fun u _ => ?_) measurableSet_Ioi
    simp only
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have i2 : IntegrableOn (fun u : ℝ => u ^ (s - 1) * Real.exp (-u)) (Ioi 0) :=
    (Real.GammaIntegral_convergent hs).congr_fun (fun u _ => by simp only; ring) measurableSet_Ioi
  simp_rw [mul_sub]
  rw [integral_sub i1 i2]
  have e1 : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-u ^ 3) = Real.Gamma (s / 3) / 3 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := s - 1) (b := 1) (by norm_num) hq
      (by norm_num)
    rw [Real.one_rpow, one_mul, show s - 1 + 1 = s by ring] at h
    rw [show Real.Gamma (s / 3) / 3 = 1 / 3 * Real.Gamma (s / 3) by ring, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring_nf
  have e2 : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-u) = Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring
  rw [e1, e2]

/-- `∫_0^∞ (e^{−u³} − e^{−u})/u du = 2γ/3`. -/
theorem integral_exp_cube_sub_exp_div :
    IntegrableOn (fun u : ℝ => (Real.exp (-u ^ 3) - Real.exp (-u)) / u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u ^ 3) - Real.exp (-u)) / u =
        2 / 3 * Real.eulerMascheroniConstant := by
  set F : ℝ → ℝ → ℝ := fun s u => u ^ (s - 1) * (Real.exp (-u ^ 3) - Real.exp (-u)) with hF
  have hf : ∀ u : ℝ, 0 < u → F 0 u = (Real.exp (-u ^ 3) - Real.exp (-u)) / u := by
    intro u hu
    simp only [hF, zero_sub, Real.rpow_neg_one]
    ring
  have hbi : IntegrableOn (fun u : ℝ => 2 * Real.exp (1 - u)) (Ioi 0) := by
    have hb0 : IntegrableOn (fun u : ℝ => 2 * Real.exp 1 * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    refine hb0.congr_fun (fun u _ => ?_) measurableSet_Ioi
    rw [sub_eq_add_neg, Real.exp_add]; ring
  have hmeas : ∀ s, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    intro s
    refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const u (s - 1) (Or.inl hu.ne')).mul
      (by fun_prop)).continuousWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) 1, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖F s u‖ ≤ 2 * Real.exp (1 - u) := fun s hs =>
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu =>
      rpow_mul_exp_cube_sub_exp_le hu hs)
  have hint0 : IntegrableOn (F 0) (Ioi 0) :=
    hbi.mono' (hmeas 0) (hbd 0 ⟨le_rfl, one_pos⟩)
  have hint : IntegrableOn (fun u : ℝ => (Real.exp (-u ^ 3) - Real.exp (-u)) / u) (Ioi 0) :=
    hint0.congr_fun (fun u hu => hf u hu) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  -- the left limit
  have hL : Tendsto (fun s => ∫ u in Ioi (0 : ℝ), F s u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), F 0 u)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas) ?_ hbi ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact hbd s ⟨hs.1.le, hs.2⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) => ?_)
      refine Tendsto.mul_const _ ?_
      have hc := (Real.continuousAt_const_rpow (a := u) (b := 0 - 1) hu.ne').tendsto
      exact (hc.comp ((continuous_sub_right (1 : ℝ)).tendsto 0)).mono_left nhdsWithin_le_nhds
  -- the right limit
  have hG : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 := by
    have hd := (Real.differentiableAt_Gamma (s := 1) fun m => by
      have := m.cast_nonneg (α := ℝ); linarith).hasDerivAt
    rwa [show deriv Real.Gamma 1 = -Real.eulerMascheroniConstant by
      rw [Real.eulerMascheroniConstant_eq_neg_deriv, neg_neg] ] at hd
  have hg1 : HasDerivAt (fun s : ℝ => Real.Gamma (1 + s / 3)) (-Real.eulerMascheroniConstant / 3) 0 := by
    have hG' : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) (1 + (0 : ℝ) / 3) := by
      simpa using hG
    have := hG'.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).div_const 3).const_add 1)
    exact this.congr_deriv (by simp; ring)
  have hg2 : HasDerivAt (fun s : ℝ => Real.Gamma (1 + s)) (-Real.eulerMascheroniConstant) 0 := by
    have hG' : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) (1 + (0 : ℝ)) := by
      simpa using hG
    have := hG'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)
    exact this.congr_deriv (by simp)
  have hR : Tendsto (fun s : ℝ => Real.Gamma (s / 3) / 3 - Real.Gamma s) (𝓝[>] 0)
      (𝓝 (2 / 3 * Real.eulerMascheroniConstant)) := by
    have h := hg1.tendsto_slope_zero_right.sub hg2.tendsto_slope_zero_right
    rw [show -Real.eulerMascheroniConstant / 3 - -Real.eulerMascheroniConstant =
      2 / 3 * Real.eulerMascheroniConstant by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [zero_add, zero_div, add_zero, smul_eq_mul]
    rw [add_comm 1 (s / 3), add_comm 1 s, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hs.ne']
    field_simp
    ring
  have hEq : (fun s => ∫ u in Ioi (0 : ℝ), F s u) =ᶠ[𝓝[>] 0]
      fun s : ℝ => Real.Gamma (s / 3) / 3 - Real.Gamma s := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact integral_rpow_mul_exp_cube_sub_exp hs
  have := tendsto_nhds_unique (hL.congr' hEq) hR
  rw [← this]
  exact (setIntegral_congr_fun measurableSet_Ioi fun u hu => hf u hu).symm

/-! ### `∫_0^z Hi(−t) dt` as an integral over `(0, ∞)` -/

/-- `∫_0^z Hi(−t) dt`, along the segment `[0, z]`. -/
noncomputable def scorerHiNegInt (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * scorerHi (-(z * t))

/-- `(1 − e^{−c})/c = ∫_0^1 e^{−ct} dt`. -/
theorem one_sub_exp_neg_div_eq {c : ℂ} (hc : c ≠ 0) :
    (1 - cexp (-c)) / c = ∫ t in (0 : ℝ)..1, cexp (-c * t) := by
  rw [integral_exp_mul_complex (neg_ne_zero.2 hc)]
  simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- `|(1 − e^{−zs})/s| ≤ |z| e^{|z||s|}`. -/
theorem norm_one_sub_exp_neg_div_le (z s : ℂ) :
    ‖(1 - cexp (-(z * s))) / s‖ ≤ ‖z‖ * Real.exp (‖z‖ * ‖s‖) := by
  rcases eq_or_ne s 0 with hs | hs
  · simp [hs]
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz]
  have hc : z * s ≠ 0 := mul_ne_zero hz hs
  have he : (1 - cexp (-(z * s))) / s = z * ((1 - cexp (-(z * s))) / (z * s)) := by
    field_simp
  rw [he, norm_mul, one_sub_exp_neg_div_eq hc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ => cexp (-(z * s) * t)) (C := Real.exp (‖z‖ * ‖s‖)) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Complex.norm_exp, Real.exp_le_exp]
      have h1 : (-(z * s) * t).re ≤ ‖-(z * s) * t‖ := re_le_norm _
      rw [norm_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at h1
      nlinarith [norm_nonneg z, norm_nonneg s, mul_nonneg (norm_nonneg z) (norm_nonneg s), ht.2])
  simpa using h

/-- **Fubini**: `π ∫_0^z Hi(−t) dt = ∫_0^∞ e^{−s³/3}(1 − e^{−zs})/s ds`. -/
theorem pi_mul_scorerHiNegInt (z : ℂ) :
    π * scorerHiNegInt z =
      ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 3 / 3) * ((1 - cexp (-(z * s))) / s) := by
  set g : ℝ → ℝ → ℂ := fun t s => z * cexp (-(s : ℂ) ^ 3 / 3 + -(z * t) * s) with hg
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : π * scorerHiNegInt z = ∫ t in Ioc (0 : ℝ) 1, ∫ s in Ioi (0 : ℝ), g t s := by
    rw [scorerHiNegInt, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [hg]
    rw [dlmf_9_12_20, integral_const_mul]
    field_simp
  -- integrability on the product
  set B := ‖z‖ with hB
  have hbound : IntegrableOn (fun s : ℝ => ‖z‖ * Real.exp (B * s - s ^ 3 / 3)) (Ioi 0) := by
    have : IntegrableOn (fun s : ℝ => ‖z‖ * (s ^ 0 * Real.exp (B * s - s ^ 3 / 3))) (Ioi 0) :=
      (integrableOn_pow_exp_cube 0 B).const_mul _
    refine this.congr_fun (fun s _ => by simp) measurableSet_Ioi
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hprod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (‖z‖ * Real.exp (B * p.2 - p.2 ^ 3 / 3)))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (integrable_const (1 : ℝ)).mul_prod hbound
    refine hprod.mono' (Continuous.aestronglyMeasurable (by rw [hg]; fun_prop)) ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)]
    refine Eventually.of_forall fun p hp => ?_
    obtain ⟨⟨ht0, ht1⟩, (hs : 0 < p.2)⟩ := hp
    simp only [Function.uncurry, hg, one_mul]
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have hre : (-(z * p.1) * p.2 : ℂ).re ≤ B * p.2 := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht0, abs_of_pos hs, hB]
      nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) hs.le]
    have hc : (-(p.2 : ℂ) ^ 3 / 3).re = -p.2 ^ 3 / 3 := by
      rw [show -(p.2 : ℂ) ^ 3 / 3 = ((-p.2 ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    rw [add_re, hc]; linarith
  rw [h1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  simp only [hg]
  have he : ∀ t : ℝ, z * cexp (-(s : ℂ) ^ 3 / 3 + -(z * t) * s) =
      cexp (-(s : ℂ) ^ 3 / 3) * (z * cexp (-(z * s) * t)) := fun t => by
    rw [show -(z * t) * (s : ℂ) = -(z * s) * t by ring, Complex.exp_add]; ring
  simp_rw [he]
  rw [integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz]
  have hc : z * s ≠ 0 := mul_ne_zero hz (ofReal_ne_zero.2 hs.ne')
  rw [← one_sub_exp_neg_div_eq hc]
  field_simp

/-! ### The Frullani part -/

/-- `∫_0^∞ (e^{−au³} − e^{−u³})/u du = −(ln a)/3` for `ℜa > 0`. -/
theorem frullani_cube {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun u : ℝ => (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(u : ℂ) ^ 3)) / u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(u : ℂ) ^ 3)) / u =
        -(1 / 3) * Complex.log a := by
  obtain ⟨hF1, hF2⟩ := log_eq_integral_frullani ha
  set g : ℝ → ℂ := fun t => (cexp (-t) - cexp (-(a * t))) / t with hg
  have hsub := integral_comp_rpow_Ioi g (p := 3) (by norm_num)
  have hint := (integrableOn_Ioi_comp_rpow_iff g (p := 3) (by norm_num)).2 hF1
  have hpt : ∀ u ∈ Ioi (0 : ℝ), (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(u : ℂ) ^ 3)) / u =
      -(1 / 3) * ((|(3 : ℝ)| * u ^ ((3 : ℝ) - 1)) • g (u ^ (3 : ℝ))) := by
    intro u (hu : 0 < u)
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, hg]
    simp only [Complex.real_smul]
    push_cast
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    field_simp
    push_cast
    ring
  have hint' : IntegrableOn (fun x : ℝ => (-(1 / 3) : ℂ) *
      ((|(3 : ℝ)| * x ^ ((3 : ℝ) - 1)) • g (x ^ (3 : ℝ)))) (Ioi 0) := hint.const_mul _
  refine ⟨hint'.congr_fun (fun u hu => (hpt u hu).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hsub, ← hF2]

/-- **The constant of 9.12.31**: for `ℜa > 0`, `ℜb > 0`,
`∫_0^∞ (e^{−au³} − e^{−bu})/u du = ln b − (ln a)/3 + 2γ/3`. -/
theorem frullani_cube_lin {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun u : ℝ => (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(b * u))) / u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(b * u))) / u =
        Complex.log b - 1 / 3 * Complex.log a + 2 / 3 * Real.eulerMascheroniConstant := by
  obtain ⟨i1, e1⟩ := frullani_cube ha
  obtain ⟨i2r, e2r⟩ := integral_exp_cube_sub_exp_div
  obtain ⟨i3, e3⟩ := log_eq_integral_frullani hb
  have i2 : IntegrableOn (fun u : ℝ => (cexp (-(u : ℂ) ^ 3) - cexp (-(u : ℂ))) / u) (Ioi 0) := by
    refine i2r.ofReal.congr_fun (fun u _ => ?_) measurableSet_Ioi
    change (((Real.exp (-u ^ 3) - Real.exp (-u)) / u : ℝ) : ℂ) = _
    push_cast; rfl
  have e2 : ∫ u in Ioi (0 : ℝ), (cexp (-(u : ℂ) ^ 3) - cexp (-(u : ℂ))) / u =
      2 / 3 * Real.eulerMascheroniConstant := by
    have := congrArg (fun r : ℝ => (r : ℂ)) e2r
    rw [← integral_complex_ofReal] at this
    push_cast at this
    exact this
  have hpt : ∀ u : ℝ, (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(b * u))) / u =
      (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(u : ℂ) ^ 3)) / u +
        (cexp (-(u : ℂ) ^ 3) - cexp (-(u : ℂ))) / u + (cexp (-(u : ℂ)) - cexp (-(b * u))) / u := by
    intro u; ring
  simp_rw [hpt]
  have h12 : IntegrableOn (fun u : ℝ => (cexp (-(a * (u : ℂ) ^ 3)) - cexp (-(u : ℂ) ^ 3)) / u +
      (cexp (-(u : ℂ) ^ 3) - cexp (-(u : ℂ))) / u) (Ioi 0) := i1.add i2
  refine ⟨h12.add i3, ?_⟩
  rw [integral_add h12 i3, integral_add i1 i2, e1, e2, ← e3]
  ring

/-! ### Rotation and the Watson part -/

/-- `J(z) = ∫_0^∞ e^{−s³/3}(1 − e^{−zs})/s ds` on the ray `arg s = θ`. -/
theorem logInt_rotate (z : ℂ) {θ σ : ℝ} (hσ : 0 < σ)
    (hcos : ∀ ψ ∈ [[(0 : ℝ), θ]], σ ≤ Real.cos (3 * ψ)) :
    ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 3 / 3) * ((1 - cexp (-(z * s))) / s) =
      ∫ u in Ioi (0 : ℝ), cexp (-(cexp (θ * I) ^ 3 / 3 * (u : ℂ) ^ 3)) *
        ((1 - cexp (-((z * cexp (θ * I)) * u))) / u) := by
  set F : ℂ → ℂ := fun s => cexp (-s ^ 3 / 3) * ((1 - cexp (-(z * s))) / s) with hF
  set B := ‖z‖ + 1 with hBdef
  have hB : 0 ≤ B := by positivity
  have hb : ∀ r ψ : ℝ, 0 < r → ψ ∈ [[(0 : ℝ), θ]] →
      ‖F (r * cexp (ψ * I))‖ ≤ ‖z‖ * Real.exp (B * (1 + 3 * B / σ)) *
        ((1 + r ^ 0) * Real.exp (-(1 * r))) := by
    intro r ψ hr hψ
    have hu : ‖cexp (ψ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
    have hcube : ((r : ℂ) * cexp (ψ * I)) ^ 3 = ((r ^ 3 : ℝ) : ℂ) * cexp (((3 * ψ : ℝ)) * I) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
    have h1 : (-((r : ℂ) * cexp (ψ * I)) ^ 3 / 3).re = -(r ^ 3 * Real.cos (3 * ψ)) / 3 := by
      rw [neg_div, neg_re, hcube, div_ofNat_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      ring
    have hs := norm_one_sub_exp_neg_div_le z ((r : ℂ) * cexp (ψ * I))
    rw [norm_mul, hu, norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_one] at hs
    have hc := hcos ψ hψ
    have hcr : σ * r ^ 3 ≤ r ^ 3 * Real.cos (3 * ψ) := by nlinarith [pow_pos hr 3]
    rw [hF]; simp only
    rw [norm_mul, Complex.norm_exp, h1]
    calc Real.exp (-(r ^ 3 * Real.cos (3 * ψ)) / 3) * ‖(1 - cexp (-(z * (r * cexp (ψ * I))))) /
          (r * cexp (ψ * I))‖
        ≤ Real.exp (-(σ * r ^ 3) / 3) * (‖z‖ * Real.exp (‖z‖ * r)) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) hs (norm_nonneg _) (Real.exp_pos _).le
      _ = ‖z‖ * Real.exp (-(σ * r ^ 3) / 3 + B * r - r) := by
          rw [mul_left_comm, ← Real.exp_add, hBdef]; ring_nf
      _ ≤ ‖z‖ * Real.exp (B * (1 + 3 * B / σ) - r) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
          have := neg_cube_add_le hσ hB hr.le
          linarith
      _ ≤ _ := by
          rw [sub_eq_add_neg, Real.exp_add, pow_zero, one_mul]
          have := Real.exp_pos (-r)
          have := Real.exp_pos (B * (1 + 3 * B / σ))
          nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) this.le]
  have hd : ∀ r ψ : ℝ, 0 < r → ψ ∈ [[(0 : ℝ), θ]] → DifferentiableAt ℂ F (r * cexp (ψ * I)) := by
    intro r ψ hr _
    have hs0 : (r : ℂ) * cexp (ψ * I) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    exact (by fun_prop : Differentiable ℂ fun s : ℂ => cexp (-s ^ 3 / 3)).differentiableAt.mul
      (((by fun_prop : Differentiable ℂ fun s : ℂ => 1 - cexp (-(z * s))).differentiableAt).div
        differentiableAt_id hs0)
  have h := integral_rotRay_eq hd one_pos hb
  simp only [rotRay, ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] at h
  rw [show (∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 3 / 3) * ((1 - cexp (-(z * s))) / s)) =
    ∫ s in Ioi (0 : ℝ), F s from rfl, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  have hc0 : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [hF]; simp only
  rw [show -((u : ℂ) * cexp (θ * I)) ^ 3 / 3 = -(cexp (θ * I) ^ 3 / 3 * (u : ℂ) ^ 3) by ring,
    show z * ((u : ℂ) * cexp (θ * I)) = z * cexp (θ * I) * u by ring]
  field_simp

/-- **Watson's lemma for the logarithmic part**: for `ℜw ≥ ρ > 0` and `‖u₀‖ = 1`, `ℜ u₀³ ≥ 0`,
`|∫_0^∞ e^{−wu}(1 − e^{−u³u₀³/3})/u du − ∑_{k<m} (−1)^k (3k+2)! u₀^{3k+3}/(3^{k+1}(k+1)! w^{3k+3})|
  ≤ (3m+2)!/(3^{m+1}(m+1)! ρ^{3m+3})`. -/
theorem logWatson (m : ℕ) {w u₀ : ℂ} (hu₀ : ‖u₀‖ = 1) (hu3 : 0 ≤ (u₀ ^ 3).re) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ρ ≤ w.re) :
    IntegrableOn (fun u : ℝ => cexp (-(w * u)) * ((1 - cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3))) / u))
        (Ioi 0) ∧
      ‖(∫ u in Ioi (0 : ℝ), cexp (-(w * u)) * ((1 - cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3))) / u)) -
        ∑ k ∈ Finset.range m, (-1) ^ k * ((3 * k + 2)! : ℂ) * u₀ ^ (3 * k + 3) /
          (3 ^ (k + 1) * ((k + 1)! : ℂ) * w ^ (3 * k + 3))‖ ≤
        (3 * m + 2)! / (3 ^ (m + 1) * (m + 1)! * ρ ^ (3 * m + 3)) := by
  have hwpos : 0 < w.re := hρ.trans_le hw
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwpos; simp at hwpos
  set H : ℝ → ℂ := fun u => cexp (-(w * u)) * ((1 - cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3))) / u)
    with hH
  set G : ℕ → ℝ → ℂ := fun k u => (u : ℂ) ^ (3 * k + 2) * cexp (-(w * u)) *
    ((-1) ^ k * u₀ ^ (3 * k + 3) / (3 ^ (k + 1) * ((k + 1)! : ℂ))) with hG
  set Rr : ℝ → ℂ := fun u => -(cexp (-(w * u)) * expNegRem (m + 1) (u₀ ^ 3 / 3 * (u : ℂ) ^ 3) / u)
    with hRr
  have hGi : ∀ k, IntegrableOn (G k) (Ioi 0) := fun k =>
    (integrableOn_Ioi_pow_mul_cexp_neg hwpos (3 * k + 2)).mul_const _
  have hGint : ∀ k, ∫ u in Ioi (0 : ℝ), G k u =
      (3 * k + 2)! / w ^ (3 * k + 2 + 1) * ((-1) ^ k * u₀ ^ (3 * k + 3) /
        (3 ^ (k + 1) * ((k + 1)! : ℂ))) := by
    intro k
    rw [integral_mul_const, integral_Ioi_pow_mul_cexp_neg hwpos]
  have hx : ∀ u : ℝ, 0 < u → 0 ≤ (u₀ ^ 3 / 3 * (u : ℂ) ^ 3).re := by
    intro u hu
    rw [show u₀ ^ 3 / 3 * (u : ℂ) ^ 3 = ((u ^ 3 / 3 : ℝ) : ℂ) * u₀ ^ 3 by push_cast; ring,
      re_ofReal_mul]
    positivity
  have hxn : ∀ u : ℝ, 0 < u → ‖u₀ ^ 3 / 3 * (u : ℂ) ^ 3‖ = u ^ 3 / 3 := by
    intro u hu
    rw [norm_mul, norm_div, norm_pow, hu₀, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hu]
    norm_num
    ring
  -- the remainder bound
  obtain ⟨hbi, hbint⟩ := integral_pow_mul_rexp_neg hρ (3 * m + 2)
  have hRb : ∀ u : ℝ, 0 < u → ‖Rr u‖ ≤
      u ^ (3 * m + 2) * Real.exp (-(ρ * u)) / (3 ^ (m + 1) * (m + 1)!) := by
    intro u hu
    have hR := norm_expNegRem_le (m + 1) (hx u hu)
    rw [hxn u hu] at hR
    have he : ‖cexp (-(w * u))‖ ≤ Real.exp (-(ρ * u)) := by
      rw [Complex.norm_exp, Real.exp_le_exp, neg_re, re_mul_ofReal]
      nlinarith
    rw [hRr]; simp only
    rw [norm_neg, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hu]
    calc ‖cexp (-(w * u))‖ * ‖expNegRem (m + 1) (u₀ ^ 3 / 3 * (u : ℂ) ^ 3)‖ / u
        ≤ Real.exp (-(ρ * u)) * ((u ^ 3 / 3) ^ (m + 1) / (m + 1)!) / u := by gcongr
      _ = u ^ (3 * m + 2) * Real.exp (-(ρ * u)) / (3 ^ (m + 1) * (m + 1)!) := by
          rw [div_pow, ← pow_mul, show 3 * (m + 1) = 3 * m + 2 + 1 by ring, pow_succ]
          field_simp
  have hRi : IntegrableOn Rr (Ioi 0) := by
    refine (hbi.div_const _).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u hu => hRb u hu))
    refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    have : ContinuousAt Rr u := by
      rw [hRr]
      exact (((by fun_prop : Continuous fun u : ℝ => cexp (-(w * u))).continuousAt.mul
        ((continuous_expNegRem (m + 1)).comp (by fun_prop :
          Continuous fun u : ℝ => u₀ ^ 3 / 3 * (u : ℂ) ^ 3)).continuousAt).div
        (by fun_prop : Continuous fun u : ℝ => (u : ℂ)).continuousAt
        (ofReal_ne_zero.2 hu.ne')).neg
    exact this.continuousWithinAt
  have hpt : ∀ u : ℝ, 0 < u → H u = ∑ k ∈ Finset.range m, G k u + Rr u := by
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    have hexp : cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3)) =
        1 + ∑ k ∈ Finset.range m, (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3)) ^ (k + 1) / ((k + 1)! : ℂ) +
          expNegRem (m + 1) (u₀ ^ 3 / 3 * (u : ℂ) ^ 3) := by
      rw [expNegRem, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      ring
    have hS : ∑ k ∈ Finset.range m, G k u = -(cexp (-(w * u)) *
        (∑ k ∈ Finset.range m, (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3)) ^ (k + 1) / ((k + 1)! : ℂ)) / u) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hG]
      rw [neg_pow (u₀ ^ 3 / 3 * (u : ℂ) ^ 3), mul_pow, div_pow, ← pow_mul, ← pow_mul,
        pow_succ (-1 : ℂ) k]
      field_simp
      ring
    simp only [hH, hRr]
    rw [hS, hexp]
    ring
  have hHi : IntegrableOn H (Ioi 0) := by
    have : IntegrableOn (fun u => ∑ k ∈ Finset.range m, G k u + Rr u) (Ioi 0) :=
      (integrable_finsetSum _ fun k _ => hGi k).add hRi
    exact this.congr_fun (fun u hu => (hpt u hu).symm) measurableSet_Ioi
  refine ⟨hHi, ?_⟩
  have hsplit : ∫ u in Ioi (0 : ℝ), H u =
      ∑ k ∈ Finset.range m, (∫ u in Ioi (0 : ℝ), G k u) + ∫ u in Ioi (0 : ℝ), Rr u := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add
      (integrable_finsetSum _ fun k _ => hGi k) hRi, integral_finsetSum _ fun k _ => hGi k]
  have hmain : ∀ k ∈ Finset.range m, ∫ u in Ioi (0 : ℝ), G k u =
      (-1) ^ k * ((3 * k + 2)! : ℂ) * u₀ ^ (3 * k + 3) /
        (3 ^ (k + 1) * ((k + 1)! : ℂ) * w ^ (3 * k + 3)) := by
    intro k _
    rw [hGint, show 3 * k + 2 + 1 = 3 * k + 3 by ring]
    field_simp
  rw [show (∫ u in Ioi (0 : ℝ), cexp (-(w * u)) * ((1 - cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3))) / u)) =
    ∫ u in Ioi (0 : ℝ), H u from rfl, hsplit, Finset.sum_congr rfl hmain, add_sub_cancel_left]
  refine (norm_integral_le_of_norm_le (hbi.div_const _) ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun u hu => hRb u hu))).trans (le_of_eq ?_)
  rw [integral_div, hbint, show 3 * m + 2 + 1 = 3 * m + 3 by ring]
  field_simp

/-! ### 9.12.31 -/

/-- The partial sum `∑_{k<m} (−1)^k (3k+2)!/((k+1)!(3z³)^{k+1})` of 9.12.30, 9.12.31
(`k ↦ k + 1` in DLMF's `∑_{k ≥ 1}`). -/
noncomputable def scorerLogSum (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m, (-1) ^ k * ((3 * k + 2)! : ℂ) / (((k + 1)! : ℂ) * (3 * z ^ 3) ^ (k + 1))

/-- **DLMF 9.12.31**: for `|ph z| ≤ 2π/3 − δ`,
`∫_0^z Hi(−t) dt = π⁻¹ ln z + (2γ + ln 3)/(3π) + π⁻¹ ∑_{k=1}^{m} (−1)^{k−1}(3k−1)!/(k!(3z³)^k) + R`,
`|R| ≤ (3m+2)!/(π 3^{m+1}(m+1)! (|z| sin(3δ/4))^{3m+3})`. -/
theorem dlmf_9_12_31 (m : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ 2 * π / 3 - δ) :
    ‖scorerHiNegInt z - (1 / π * Complex.log z +
        (2 * Real.eulerMascheroniConstant + Real.log 3) / (3 * π)) - 1 / π * scorerLogSum m z‖ ≤
      (3 * m + 2)! / (π * (3 ^ (m + 1) * (m + 1)! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * m + 3))) := by
  set σ := Real.sin (3 * δ / 4) with hσdef
  have hδ2 : 3 * δ / 4 ≤ π / 2 := by linarith [abs_nonneg (arg z)]
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcosσ : ∀ α : ℝ, |α| ≤ π / 2 - 3 * δ / 4 → σ ≤ Real.cos α := by
    intro α hα
    rw [hσdef, ← Real.cos_pi_div_two_sub]
    exact cos_le_cos_of_abs_le hα (by linarith [Real.pi_pos])
  set θ := -arg z / 4 with hθ
  have hθabs : |θ| = |arg z| / 4 := by rw [hθ, neg_div, abs_neg, abs_div]; norm_num
  have hcos : ∀ ψ ∈ [[(0 : ℝ), θ]], σ ≤ Real.cos (3 * ψ) := by
    intro ψ hψ
    have h := Set.abs_sub_left_of_mem_uIcc hψ
    rw [sub_zero, sub_zero] at h
    refine hcosσ _ ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  set u₀ := cexp (θ * I) with hu₀
  have hun : ‖u₀‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu₀0 : u₀ ≠ 0 := Complex.exp_ne_zero _
  have hu3e : u₀ ^ 3 = cexp (((3 * θ : ℝ)) * I) := by
    rw [hu₀, ← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hu3 : 0 ≤ (u₀ ^ 3).re := by
    rw [hu3e, Complex.exp_ofReal_mul_I_re]; exact hσ.le.trans (hcos θ right_mem_uIcc)
  set w := z * u₀ with hw
  have hwe : w = ‖z‖ * cexp (((3 * arg z / 4 : ℝ)) * I) := by
    rw [hw, hu₀]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add, hθ]; push_cast; ring_nf
  have hwre : ‖z‖ * σ ≤ w.re := by
    rw [hwe, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    refine mul_le_mul_of_nonneg_left (hcosσ _ ?_) (norm_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hρ : 0 < ‖z‖ * σ := mul_pos (norm_pos_iff.2 hz) hσ
  have hwpos : 0 < w.re := hρ.trans_le hwre
  have hare : 0 < (u₀ ^ 3 / 3).re := by
    rw [div_ofNat_re, hu3e, Complex.exp_ofReal_mul_I_re]
    have := hσ.trans_le (hcos θ right_mem_uIcc); positivity
  -- the logarithms
  obtain ⟨ha1, ha2⟩ := abs_le.1 harg
  have hlogw : Complex.log w = Complex.log z + θ * I :=
    log_rot hz (by rw [hθ]; linarith [Real.pi_pos]) (by rw [hθ]; linarith [Real.pi_pos])
  have hloga : Complex.log (u₀ ^ 3 / 3) = -Real.log 3 + 3 * θ * I := by
    have h3 : ((1 / 3 : ℝ) : ℂ) ≠ 0 := by norm_num
    have harg3 : arg ((1 / 3 : ℝ) : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
    obtain ⟨t1, t2⟩ := abs_le.1 (show |θ| ≤ π / 6 by rw [hθabs]; linarith)
    have := log_rot h3 (θ := 3 * θ) (by rw [harg3]; linarith [Real.pi_pos])
      (by rw [harg3]; linarith [Real.pi_pos])
    rw [show u₀ ^ 3 / 3 = ((1 / 3 : ℝ) : ℂ) * cexp (((3 * θ : ℝ)) * I) by rw [hu3e]; push_cast; ring,
      this, ← ofReal_log (by norm_num), Real.log_div one_ne_zero (by norm_num), Real.log_one]
    push_cast; ring
  -- the pieces
  obtain ⟨iA, eA⟩ := frullani_cube_lin hare hwpos
  obtain ⟨iB, eB⟩ := logWatson m hun hu3 hρ hwre
  have hJ : π * scorerHiNegInt z = (∫ u in Ioi (0 : ℝ),
      (cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3)) - cexp (-(w * u))) / u) +
      ∫ u in Ioi (0 : ℝ), cexp (-(w * u)) * ((1 - cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3))) / u) := by
    rw [pi_mul_scorerHiNegInt, logInt_rotate z hσ hcos, ← integral_add iA iB]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [← hu₀, ← hw]; ring
  have hsum : ∑ k ∈ Finset.range m, (-1) ^ k * ((3 * k + 2)! : ℂ) * u₀ ^ (3 * k + 3) /
      (3 ^ (k + 1) * ((k + 1)! : ℂ) * w ^ (3 * k + 3)) = scorerLogSum m z := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hw, mul_pow, mul_pow, ← pow_mul, show 3 * (k + 1) = 3 * k + 3 by ring]
    field_simp
  rw [hsum] at eB
  set Bi := ∫ u in Ioi (0 : ℝ), cexp (-(w * u)) * ((1 - cexp (-(u₀ ^ 3 / 3 * (u : ℂ) ^ 3))) / u)
    with hBi
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hdiff : scorerHiNegInt z - (1 / π * Complex.log z +
      (2 * Real.eulerMascheroniConstant + Real.log 3) / (3 * π)) - 1 / π * scorerLogSum m z =
      1 / π * (Bi - scorerLogSum m z) := by
    have h := hJ
    rw [eA, hlogw, hloga] at h
    rw [show scorerHiNegInt z = (π * scorerHiNegInt z) / π by field_simp, h]
    field_simp
    ring
  rw [hdiff, norm_mul, norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc 1 / π * ‖_‖ ≤ 1 / π * ((3 * m + 2)! / (3 ^ (m + 1) * (m + 1)! * (‖z‖ * σ) ^ (3 * m + 3))) :=
        mul_le_mul_of_nonneg_left eB (by positivity)
    _ = _ := by field_simp

/-! ### 9.12.30 -/

/-- `∫_0^z Gi(t) dt`, along the segment `[0, z]`. -/
noncomputable def scorerGiInt (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * scorerGi (z * t)

/-- The partial sum `∑_{k<m} (3k+2)!/((k+1)!(3z³)^{k+1})` of 9.12.30. -/
noncomputable def scorerGiLogSum (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m, ((3 * k + 2)! : ℂ) / (((k + 1)! : ℂ) * (3 * z ^ 3) ^ (k + 1))

theorem scorerLogSum_rot {c : ℂ} (hc : c ^ 3 = -1) (m : ℕ) (z : ℂ) :
    scorerLogSum m (c * z) = -scorerGiLogSum m z := by
  rw [scorerLogSum, scorerGiLogSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow c z 3, hc, show 3 * (-1 * z ^ 3) = -(3 * z ^ 3) by ring, neg_pow (3 * z ^ 3),
    pow_succ (-1 : ℂ) k]
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz]
  field_simp

theorem scorerGiInt_eq (z : ℂ) :
    scorerGiInt z = 1 / 2 * scorerHiNegInt (zeta12 ^ 2 * z) +
      1 / 2 * scorerHiNegInt (zeta12 ^ 10 * z) := by
  have hc : Continuous scorerHi := scorer_differentiable.2.continuous
  have i1 : IntervalIntegrable (fun t : ℝ => 1 / 2 * (zeta12 ^ 2 * z * scorerHi
      (-(zeta12 ^ 2 * z * t)))) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => 1 / 2 * (zeta12 ^ 2 * z * scorerHi
      (-(zeta12 ^ 2 * z * t)))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => 1 / 2 * (zeta12 ^ 10 * z * scorerHi
      (-(zeta12 ^ 10 * z * t)))) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => 1 / 2 * (zeta12 ^ 10 * z * scorerHi
      (-(zeta12 ^ 10 * z * t)))).intervalIntegrable _ _
  rw [scorerGiInt, scorerHiNegInt, scorerHiNegInt, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [scorerGi_eq_zeta, show -(zeta12 ^ 2 * z * t) = zeta12 ^ 8 * (z * t) by
      rw [zeta12_eight_eq]; ring,
    show -(zeta12 ^ 10 * z * t) = zeta12 ^ 4 * (z * t) by rw [zeta12_ten_eq]; ring]
  ring

/-- **DLMF 9.12.30**: for `|ph z| ≤ π/3 − δ`,
`∫_0^z Gi(t) dt = π⁻¹ ln z + (2γ + ln 3)/(3π) − π⁻¹ ∑_{k=1}^{m} (3k−1)!/(k!(3z³)^k) + R` with the bound
of 9.12.31. -/
theorem dlmf_9_12_30 (m : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| ≤ π / 3 - δ) :
    ‖scorerGiInt z - (1 / π * Complex.log z +
        (2 * Real.eulerMascheroniConstant + Real.log 3) / (3 * π)) + 1 / π * scorerGiLogSum m z‖ ≤
      (3 * m + 2)! / (π * (3 ^ (m + 1) * (m + 1)! * (‖z‖ * Real.sin (3 * δ / 4)) ^ (3 * m + 3))) := by
  obtain ⟨-, e2, -, -, e10, -⟩ := cexp_eq_zeta12_pow
  obtain ⟨ha1, ha2⟩ := abs_le.1 harg
  have hz2 : zeta12 ^ 2 * z = z * cexp (((π / 3 : ℝ) : ℂ) * I) := by
    rw [← e2, mul_comm]; push_cast; ring_nf
  have hz10 : zeta12 ^ 10 * z = z * cexp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [← e10, mul_comm]; push_cast; ring_nf
  have harg2 : arg (zeta12 ^ 2 * z) = arg z + π / 3 := by
    rw [hz2]; exact airy_arg_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harg10 : arg (zeta12 ^ 10 * z) = arg z + -(π / 3) := by
    rw [hz10]; exact airy_arg_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlog2 : Complex.log (zeta12 ^ 2 * z) = Complex.log z + (π / 3 : ℝ) * I := by
    rw [hz2]; exact log_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlog10 : Complex.log (zeta12 ^ 10 * z) = Complex.log z + (-(π / 3) : ℝ) * I := by
    rw [hz10]; exact log_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hn2 : ‖zeta12 ^ 2 * z‖ = ‖z‖ := by rw [norm_mul, norm_zeta12_pow, one_mul]
  have hn10 : ‖zeta12 ^ 10 * z‖ = ‖z‖ := by rw [norm_mul, norm_zeta12_pow, one_mul]
  have h0 : ∀ c : ℂ, c ≠ 0 → c * z ≠ 0 := fun c hc => mul_ne_zero hc hz
  have hζ : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have b2 := dlmf_9_12_31 m hδ (h0 _ (pow_ne_zero _ hζ)) (by
    rw [harg2, abs_le]; constructor <;> linarith)
  have b10 := dlmf_9_12_31 m hδ (h0 _ (pow_ne_zero _ hζ)) (by
    rw [harg10, abs_le]; constructor <;> linarith)
  have hc2 : (zeta12 ^ 2) ^ 3 = -1 := by rw [← pow_mul]; exact zeta12_six
  have hc10 : (zeta12 ^ 10) ^ 3 = -1 := by
    rw [← pow_mul, show 10 * 3 = 6 * 5 by norm_num, pow_mul, zeta12_six]; norm_num
  rw [hn2, hlog2, scorerLogSum_rot hc2] at b2
  rw [hn10, hlog10, scorerLogSum_rot hc10] at b10
  have he : scorerGiInt z - (1 / π * Complex.log z +
      (2 * Real.eulerMascheroniConstant + Real.log 3) / (3 * π)) + 1 / π * scorerGiLogSum m z =
      1 / 2 * (scorerHiNegInt (zeta12 ^ 2 * z) - (1 / π * (Complex.log z + (π / 3 : ℝ) * I) +
        (2 * Real.eulerMascheroniConstant + Real.log 3) / (3 * π)) -
          1 / π * -scorerGiLogSum m z) +
      1 / 2 * (scorerHiNegInt (zeta12 ^ 10 * z) - (1 / π * (Complex.log z + (-(π / 3) : ℝ) * I) +
        (2 * Real.eulerMascheroniConstant + Real.log 3) / (3 * π)) -
          1 / π * -scorerGiLogSum m z) := by
    rw [scorerGiInt_eq]; push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul, h2]
  linarith

end Azurite.DLMF
