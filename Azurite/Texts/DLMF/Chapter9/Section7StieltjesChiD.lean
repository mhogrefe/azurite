/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesChi
public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesD
public import Azurite.Texts.DLMF.Chapter9.Section7Good
public import Azurite.Texts.DLMF.Chapter8.Section12Asymp
public import Azurite.Texts.DLMF.Chapter8.Section19Param

@[expose] public section

/-!
# The `χ(n) + 1` bound for (9.7.6), (9.7.8) and 9.7.16

By `airyAiD_eq_lapM` the Stieltjes density `w̃` of `Section7StieltjesD` is

  `w̃(y)/y = K y^{1/3} ∫₀^∞ (1 + v) W(v) e^{−(2+v)y²} dv = K e^{−2s} s^{1/6} ∫₀^∞ v^{−5/6} φ(v) e^{−sv} dv`

with `s = y²`, `φ(v) = (1 + v)(2 + v)^{−5/6}`. The factor `s^{1/6}` is absorbed by an integration by
parts against `Γ(1/6, sv)` and the Stieltjes form of `Γ(1/6, ·)` (8.6.4):

  `s^{1/6} ∫ v^{−5/6} φ(v) e^{−sv} dv = Γ(1/6) φ(0) + (1/Γ(5/6)) ∫∫ φ′(t) w^{−1/6}/(1 + w) e^{−st(1+w)} dw dt`,

and `φ′ > 0`. So `w̃(y)/y` is a positive mixture of Gaussians `e^{−cy²}`, the terminant bound applies
with `p = n` (`σ = 0`), and `|S_n(z)| ≤ (χ(n) + 1)|v_n|/|ζ|ⁿ` for `|ph z| ≤ 2π/3`, `n ≥ 1`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### `φ(v) = (1 + v)(2 + v)^{−5/6}` -/

/-- `φ(v) = (1 + v)(2 + v)^{−5/6}`. -/
noncomputable def lapPhi (v : ℝ) : ℝ := (1 + v) * (2 + v) ^ (-(5 / 6 : ℝ))

/-- `φ′(v) = (2 + v)^{−11/6}(7/6 + v/6)`. -/
noncomputable def lapPhiD (v : ℝ) : ℝ := (2 + v) ^ (-(11 / 6 : ℝ)) * (7 / 6 + v / 6)

theorem hasDerivAt_lapPhi {v : ℝ} (hv : -2 < v) : HasDerivAt lapPhi (lapPhiD v) v := by
  have h2 : 0 < 2 + v := by linarith
  have h := ((hasDerivAt_id v).const_add 1).mul
    (((hasDerivAt_id v).const_add 2).rpow_const (p := -(5 / 6 : ℝ)) (Or.inl h2.ne'))
  convert h using 1
  · funext w; simp [lapPhi]
  simp only [lapPhiD, id]
  have e : (2 + v) ^ (-(5 / 6 : ℝ)) = (2 + v) ^ (-(11 / 6 : ℝ)) * (2 + v) := by
    rw [← Real.rpow_add_one h2.ne']; norm_num
  rw [show (-(5 / 6 : ℝ)) - 1 = -(11 / 6) by norm_num, e]
  ring

theorem continuousOn_lapPhi : ContinuousOn lapPhi (Ioi (-2)) := fun _ hv =>
  (hasDerivAt_lapPhi hv).continuousAt.continuousWithinAt

theorem continuousOn_lapPhiD : ContinuousOn lapPhiD (Ioi (-2)) := fun v hv => by
  have h2 : (0 : ℝ) < 2 + v := by have : (-2 : ℝ) < v := hv; linarith
  unfold lapPhiD
  exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne')).mul
    (by fun_prop)).continuousWithinAt

theorem lapPhi_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ lapPhi v := by
  unfold lapPhi; have : 0 < 2 + v := by linarith
  positivity

theorem lapPhi_le {v : ℝ} (hv : 0 ≤ v) : lapPhi v ≤ 1 + v := by
  unfold lapPhi
  have h1 : (2 + v) ^ (-(5 / 6 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 + v by linarith) (-(5 / 6 : ℝ))
  nlinarith

theorem lapPhiD_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ lapPhiD v := by
  unfold lapPhiD; have : 0 < 2 + v := by linarith
  positivity

theorem lapPhiD_le {v : ℝ} (hv : 0 < v) : lapPhiD v ≤ v ^ (-(5 / 6 : ℝ)) := by
  have h2 : 0 < 2 + v := by linarith
  unfold lapPhiD
  have e : (2 + v) ^ (-(5 / 6 : ℝ)) = (2 + v) ^ (-(11 / 6 : ℝ)) * (2 + v) := by
    rw [← Real.rpow_add_one h2.ne']; norm_num
  have h3 : (2 + v) ^ (-(5 / 6 : ℝ)) ≤ v ^ (-(5 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hv (by linarith) (by norm_num)
  have h4 : (2 + v) ^ (-(11 / 6 : ℝ)) * (7 / 6 + v / 6) ≤ (2 + v) ^ (-(11 / 6 : ℝ)) * (2 + v) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem lapPhiD_le_one {v : ℝ} (hv : 0 ≤ v) : lapPhiD v ≤ 1 := by
  have h2 : 0 < 2 + v := by linarith
  unfold lapPhiD
  have e : (2 + v) ^ (-(5 / 6 : ℝ)) = (2 + v) ^ (-(11 / 6 : ℝ)) * (2 + v) := by
    rw [← Real.rpow_add_one h2.ne']; norm_num
  have h3 : (2 + v) ^ (-(5 / 6 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h4 : (2 + v) ^ (-(11 / 6 : ℝ)) * (7 / 6 + v / 6) ≤ (2 + v) ^ (-(11 / 6 : ℝ)) * (2 + v) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem one_add_mul_lapW {v : ℝ} (hv : 0 < v) :
    (1 + v) * lapW v = v ^ (-(5 / 6 : ℝ)) * lapPhi v := by
  rw [lapW, Real.mul_rpow hv.le (by linarith), lapPhi]; ring

/-! ### Integration by parts against `Γ(1/6, st)` -/

theorem incGammaUpperR_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ incGammaUpperR a x := by
  unfold incGammaUpperR
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have : (0 : ℝ) < s := hs
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le

theorem incGammaUpperR_sixth_le {x : ℝ} (hx : 0 < x) :
    incGammaUpperR (1 / 6) x ≤ x ^ (-(5 / 6 : ℝ)) * Real.exp (-x) := by
  have h := dlmf_8_10_1 (a := 1 / 6) (by norm_num) (by norm_num) hx
  have hp : 0 < x ^ (1 - 1 / 6 : ℝ) * Real.exp x := by positivity
  have e : x ^ (-(5 / 6 : ℝ)) * Real.exp (-x) = 1 / (x ^ (1 - 1 / 6 : ℝ) * Real.exp x) := by
    rw [Real.exp_neg, Real.rpow_neg hx.le, show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num]; field_simp
  rw [e, le_div_iff₀ hp]; linarith

theorem integrableOn_rpow_lapPhi_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(s * t))) (Ioi 0) := by
  have hA := (integrableOn_rpow_mul_exp_neg_mul (s := -(5 / 6 : ℝ)) (by norm_num) hs).add
    (integrableOn_rpow_mul_exp_neg_mul (s := (1 / 6 : ℝ)) (by norm_num) hs)
  refine hA.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    exact ((((Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')).mul
      ((continuousOn_lapPhi t (by simp; linarith)).continuousAt
        (Ioi_mem_nhds (by linarith)))).mul (by fun_prop))).continuousWithinAt
  · have ht0 : (0 : ℝ) < t := ht
    have hφ := lapPhi_le ht0.le
    have hφ0 := lapPhi_nonneg ht0.le
    rw [Real.norm_of_nonneg (by positivity)]
    have e : t ^ (1 / 6 : ℝ) = t ^ (-(5 / 6 : ℝ)) * t := by
      rw [← Real.rpow_add_one ht0.ne']; norm_num
    simp only [Pi.add_apply]
    rw [e]
    have := Real.rpow_pos_of_pos ht0 (-(5 / 6 : ℝ))
    have := Real.exp_pos (-(s * t))
    have : t ^ (-(5 / 6 : ℝ)) * lapPhi t ≤ t ^ (-(5 / 6 : ℝ)) * (1 + t) := by gcongr
    nlinarith

theorem continuousOn_incGammaUpperR_mul (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t => incGammaUpperR a (s * t)) (Ioi 0) := fun _ ht =>
  ((hasDerivAt_incGammaUpperR a (mul_pos hs ht)).continuousAt.comp
    (continuous_const_mul s).continuousAt).continuousWithinAt

theorem integrableOn_lapPhiD_incGamma {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => lapPhiD t * incGammaUpperR (1 / 6) (s * t)) (Ioi 0) := by
  have hA := (integrableOn_rpow_mul_exp_neg_mul (s := -(5 / 6 : ℝ)) (by norm_num) hs).const_mul
    (s ^ (-(5 / 6 : ℝ)))
  refine hA.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  · exact (continuousOn_lapPhiD.mono (Ioi_subset_Ioi (by norm_num))).mul
      (continuousOn_incGammaUpperR_mul _ hs) |>.aestronglyMeasurable measurableSet_Ioi
  · have ht0 : (0 : ℝ) < t := ht
    have hst := mul_pos hs ht0
    have h1 := lapPhiD_le_one ht0.le
    have h0 := lapPhiD_nonneg ht0.le
    have hG := incGammaUpperR_nonneg (1 / 6) hst.le
    have hG' := incGammaUpperR_sixth_le hst
    rw [Real.norm_of_nonneg (mul_nonneg h0 hG), Real.mul_rpow hs.le ht0.le] at *
    calc lapPhiD t * incGammaUpperR (1 / 6) (s * t) ≤ 1 * incGammaUpperR (1 / 6) (s * t) := by
          gcongr
      _ ≤ _ := by rw [one_mul, ← mul_assoc]; exact hG'

theorem tendsto_mul_nhdsGT {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (eventually_nhdsWithin_of_forall fun t ht => mul_pos hs ht)
  have := ((continuous_const_mul s).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using this

/-- **Integration by parts**: `s^{1/6} ∫ v^{−5/6} φ(v) e^{−sv} dv = Γ(1/6) φ(0) + ∫ φ′(t) Γ(1/6, st) dt`. -/
theorem rpow_mul_integral_lapPhi {s : ℝ} (hs : 0 < s) :
    s ^ (1 / 6 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(s * t)) =
      Real.Gamma (1 / 6) * lapPhi 0 +
        ∫ t in Ioi (0 : ℝ), lapPhiD t * incGammaUpperR (1 / 6) (s * t) := by
  set v' : ℝ → ℝ := fun t => -((s * t) ^ ((1 / 6 : ℝ) - 1) * Real.exp (-(s * t))) * s with hv'
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => incGammaUpperR (1 / 6) (s * t)) (v' t) t :=
    fun t ht => by
      have := (hasDerivAt_incGammaUpperR (1 / 6) (mul_pos hs ht)).comp t
        ((hasDerivAt_id t).const_mul s)
      exact this.congr_deriv (by simp only [hv', mul_one])
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt lapPhi (lapPhiD t) t := fun t ht =>
    hasDerivAt_lapPhi (by have : (0 : ℝ) < t := ht; linarith)
  have huv : ∀ t ∈ Ioi (0 : ℝ), lapPhi t * v' t =
      -s ^ (1 / 6 : ℝ) * (t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(s * t))) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have e : s * s ^ ((1 / 6 : ℝ) - 1) = s ^ (1 / 6 : ℝ) := by
      rw [Real.rpow_sub hs, Real.rpow_one]; field_simp
    simp only [hv']
    rw [Real.mul_rpow hs.le ht0.le, show (1 / 6 : ℝ) - 1 = -(5 / 6) by norm_num] at *
    rw [← e]; ring
  have hI := integrableOn_rpow_lapPhi_exp hs
  have hI' : IntegrableOn (fun t => -s ^ (1 / 6 : ℝ) *
      (t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(s * t)))) (Ioi 0) := hI.const_mul _
  have huv' : IntegrableOn (lapPhi * v') (Ioi 0) :=
    hI'.congr_fun (fun t ht => (huv t ht).symm) measurableSet_Ioi
  have hzero : Tendsto (lapPhi * fun t => incGammaUpperR (1 / 6) (s * t)) (𝓝[>] 0)
      (𝓝 (lapPhi 0 * Real.Gamma (1 / 6))) := by
    have h1 : Tendsto lapPhi (𝓝[>] 0) (𝓝 (lapPhi 0)) :=
      ((continuousOn_lapPhi 0 (by simp)).continuousAt (Ioi_mem_nhds (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => incGammaUpperR (1 / 6) (s * t)) (𝓝[>] 0)
        (𝓝 (Real.Gamma (1 / 6))) := by
      have hl := ((tendsto_incGammaLowerR_zero (a := 1 / 6) (by norm_num)).comp
        (tendsto_mul_nhdsGT hs)).const_sub (Real.Gamma (1 / 6))
      rw [sub_zero] at hl
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := incGammaLowerR_add_upperR (a := 1 / 6) (by norm_num) (mul_pos hs ht)
      simp only [Function.comp]; linarith
    exact h1.mul h2
  have hinf : Tendsto (lapPhi * fun t => incGammaUpperR (1 / 6) (s * t)) atTop (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => s ^ (-(5 / 6 : ℝ)) * (Real.exp (-(s * t)) +
        (s * t) * Real.exp (-(s * t)) / s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => s * t) atTop atTop := tendsto_id.const_mul_atTop hs
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
      simp only [pow_one] at h3
      have := ((h2.add (h3.div_const s)).const_mul (s ^ (-(5 / 6 : ℝ))))
      simpa using this
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg (lapPhi_nonneg ht.le) (incGammaUpperR_nonneg _ (mul_pos hs ht).le)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (0 : ℝ) < t := by linarith
      have hG := incGammaUpperR_sixth_le (mul_pos hs ht0)
      have hG0 := incGammaUpperR_nonneg (1 / 6) (mul_pos hs ht0).le
      have hφ := lapPhi_le ht0.le
      have hφ0 := lapPhi_nonneg ht0.le
      have ht1 : t ^ (-(5 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
      rw [Real.mul_rpow hs.le ht0.le] at hG
      have hE := Real.exp_pos (-(s * t))
      have hs56 := Real.rpow_pos_of_pos hs (-(5 / 6 : ℝ))
      simp only [Pi.mul_apply]
      have e : s ^ (-(5 / 6 : ℝ)) * (Real.exp (-(s * t)) + s * t * Real.exp (-(s * t)) / s) =
          s ^ (-(5 / 6 : ℝ)) * Real.exp (-(s * t)) * (1 + t) := by field_simp
      rw [e]
      calc lapPhi t * incGammaUpperR (1 / 6) (s * t)
          ≤ (1 + t) * (s ^ (-(5 / 6 : ℝ)) * t ^ (-(5 / 6 : ℝ)) * Real.exp (-(s * t))) := by
            gcongr
        _ ≤ (1 + t) * (s ^ (-(5 / 6 : ℝ)) * 1 * Real.exp (-(s * t))) := by gcongr
        _ = _ := by ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' (integrableOn_lapPhiD_incGamma hs)
    hzero hinf
  rw [setIntegral_congr_fun measurableSet_Ioi huv, MeasureTheory.integral_const_mul] at key
  linarith

/-! ### The Stieltjes form of `Γ(1/6, x)` (8.6.4) -/

theorem integral_rpow_div_one_add_sixth :
    ∫ w in Ioi (0 : ℝ), w ^ (-(1 / 6 : ℝ)) / (1 + w) = Real.Gamma (5 / 6) * Real.Gamma (1 / 6) := by
  have h := dlmf_5_12_3 (a := ((5 / 6 : ℝ) : ℂ)) (b := ((1 / 6 : ℝ) : ℂ)) (by simp)
    (by simp)
  rw [dlmfBeta] at h
  have hab : ((5 / 6 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; norm_num
  have hc : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((5 / 6 : ℝ) : ℂ) - 1) /
      (1 + (t : ℂ)) ^ (((5 / 6 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ)) =
      ((∫ w in Ioi (0 : ℝ), w ^ (-(1 / 6 : ℝ)) / (1 + w) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have e1 : (t : ℂ) ^ (((5 / 6 : ℝ) : ℂ) - 1) = ((t ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]; push_cast; ring_nf
    rw [e1, hab, ofReal_one, cpow_one]; push_cast; ring
  rw [hc, hab, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Real.Gamma_one] at h
  have h' : ∫ w in Ioi (0 : ℝ), w ^ (-(1 / 6 : ℝ)) / (1 + w) =
      Real.Gamma (5 / 6) * Real.Gamma (1 / 6) / 1 := by exact_mod_cast h
  rw [h', div_one]

theorem integrableOn_rpow_div_one_add_sixth :
    IntegrableOn (fun w : ℝ => w ^ (-(1 / 6 : ℝ)) / (1 + w)) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_div_one_add_sixth]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
  positivity

/-- `Γ(1/6, x) = (1/Γ(5/6)) ∫₀^∞ w^{−1/6}/(1 + w) e^{−x(1+w)} dw`, `x > 0`. -/
theorem incGammaUpperR_sixth_eq {x : ℝ} (hx : 0 < x) :
    incGammaUpperR (1 / 6) x = 1 / Real.Gamma (5 / 6) *
      ∫ w in Ioi (0 : ℝ), w ^ (-(1 / 6 : ℝ)) / (1 + w) * Real.exp (-(x * (1 + w))) := by
  have h1 := genExpIntE_stieltjes (p := ((5 / 6 : ℝ) : ℂ)) (by simp)
    (ofReal_mem_slitPlane.2 hx)
  rw [genExp_stieltjes_scale _ hx, dlmf_8_19_1] at h1
  have hx0 : (x : ℂ) ^ (((5 / 6 : ℝ) : ℂ) - 1) ≠ 0 :=
    cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hx.ne'))
  have h2 : incGammaUpper (1 - ((5 / 6 : ℝ) : ℂ)) x = cexp (-(x : ℂ)) / Gamma ((5 / 6 : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((5 / 6 : ℝ) : ℂ) - 1) * cexp (-((x : ℂ) * t)) / (1 + t) :=
    mul_left_cancel₀ hx0 (by rw [h1]; ring)
  have hI : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((5 / 6 : ℝ) : ℂ) - 1) * cexp (-((x : ℂ) * t)) / (1 + t) =
      ((∫ w in Ioi (0 : ℝ), w ^ (-(1 / 6 : ℝ)) / (1 + w) * Real.exp (-(x * w)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have e1 : (t : ℂ) ^ (((5 / 6 : ℝ) : ℂ) - 1) = ((t ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht0.le]; push_cast; ring_nf
    rw [e1]; push_cast; ring
  have hE : cexp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := by rw [ofReal_exp, ofReal_neg]
  rw [show (1 : ℂ) - ((5 / 6 : ℝ) : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; norm_num,
    incGammaUpper_ofReal _ hx.le, Complex.Gamma_ofReal, hI, hE] at h2
  have h3 : incGammaUpperR (1 / 6) x = Real.exp (-x) / Real.Gamma (5 / 6) *
      ∫ w in Ioi (0 : ℝ), w ^ (-(1 / 6 : ℝ)) / (1 + w) * Real.exp (-(x * w)) := by
    exact_mod_cast h2
  rw [h3, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  have : Real.exp (-x) * Real.exp (-(x * w)) = Real.exp (-(x * (1 + w))) := by
    rw [← Real.exp_add]; ring_nf
  rw [← this]; ring

/-! ### The `(t, w)` mixture -/

/-- The mixing measure `dt dw` on `(0, ∞)²`. -/
noncomputable abbrev mixNu : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))

/-- The mixing density `φ′(t) w^{−1/6}/(1 + w)`. -/
noncomputable def mixK (q : ℝ × ℝ) : ℝ := lapPhiD q.1 * (q.2 ^ (-(1 / 6 : ℝ)) / (1 + q.2))

/-- The Gaussian rate `t(1 + w)`. -/
noncomputable def mixC (q : ℝ × ℝ) : ℝ := q.1 * (1 + q.2)

theorem measurable_mixK : Measurable mixK := by
  unfold mixK lapPhiD; fun_prop

theorem measurable_mixC : Measurable mixC := by
  unfold mixC; fun_prop

theorem ae_mixNu_pos : ∀ᵐ q ∂mixNu, 0 < q.1 ∧ 0 < q.2 := by
  rw [mixNu, Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
  exact Eventually.of_forall fun q hq => hq

theorem mixK_nonneg {q : ℝ × ℝ} (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) : 0 ≤ mixK q := by
  unfold mixK
  have := lapPhiD_nonneg h1
  have : 0 < 1 + q.2 := by linarith
  positivity

theorem mixC_nonneg {q : ℝ × ℝ} (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) : 0 ≤ mixC q := by
  unfold mixC; have : 0 < 1 + q.2 := by linarith
  positivity

theorem integrableOn_exp_neg_mul' {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul (s := 0) (by norm_num) hs
  refine this.congr_fun (fun t _ => by simp) measurableSet_Ioi

theorem integrable_mixK_exp {s : ℝ} (hs : 0 < s) :
    Integrable (fun q => mixK q * Real.exp (-(s * mixC q))) mixNu := by
  have hB := (integrableOn_exp_neg_mul' hs).integrable.mul_prod
    integrableOn_rpow_div_one_add_sixth.integrable
  refine hB.mono' ((measurable_mixK.mul (measurable_mixC.const_mul s).neg.exp).aestronglyMeasurable)
    ?_
  filter_upwards [ae_mixNu_pos] with q hq
  obtain ⟨h1, h2⟩ := hq
  have hK := mixK_nonneg h1.le h2.le
  rw [Real.norm_of_nonneg (by positivity)]
  have hE : Real.exp (-(s * mixC q)) ≤ Real.exp (-(s * q.1)) := by
    refine Real.exp_le_exp.2 ?_
    unfold mixC; nlinarith [mul_pos hs h1]
  have hD := lapPhiD_le_one h1.le
  have hD0 := lapPhiD_nonneg h1.le
  have hw : 0 ≤ q.2 ^ (-(1 / 6 : ℝ)) / (1 + q.2) := by
    have : 0 < 1 + q.2 := by linarith
    positivity
  unfold mixK
  calc lapPhiD q.1 * (q.2 ^ (-(1 / 6 : ℝ)) / (1 + q.2)) * Real.exp (-(s * mixC q))
      ≤ 1 * (q.2 ^ (-(1 / 6 : ℝ)) / (1 + q.2)) * Real.exp (-(s * q.1)) := by gcongr
    _ = _ := by ring

/-- **The mixture identity**: `s^{1/6} ∫ v^{−5/6} φ(v) e^{−sv} dv =
Γ(1/6) φ(0) + (1/Γ(5/6)) ∫∫ φ′(t) w^{−1/6}/(1 + w) e^{−st(1+w)} dt dw`. -/
theorem rpow_mul_integral_lapPhi_mix {s : ℝ} (hs : 0 < s) :
    s ^ (1 / 6 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(s * t)) =
      Real.Gamma (1 / 6) * lapPhi 0 +
        1 / Real.Gamma (5 / 6) * ∫ q, mixK q * Real.exp (-(s * mixC q)) ∂mixNu := by
  rw [rpow_mul_integral_lapPhi hs, mixNu, integral_prod _ (integrable_mixK_exp hs),
    ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [incGammaUpperR_sixth_eq (mul_pos hs ht), ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  simp only [mixK, mixC]
  ring_nf

/-! ### `w̃(y)/y` as a mixture of Gaussians -/

/-- `K̃ = (2/(√π (3/2)^{1/6})) (Ai(0)/L) √((3/2)^{2/3})`. -/
noncomputable def airyKD : ℝ :=
  2 / (Real.sqrt π * airySA) * (Airy.c₁ / lapL) * Real.sqrt airySB

theorem airyKD_pos : 0 < airyKD := by
  have := airySA_pos; have := lapL_pos; have := Airy.c₁_pos; have := Real.sqrt_pos.2 Real.pi_pos
  have := Real.sqrt_pos.2 airySB_pos
  unfold airyKD; positivity

/-- **`w̃(y)/y` is a positive Gaussian mixture**:
`w̃(y)/y = K̃ Γ(1/6) φ(0) e^{−2y²} + ∫∫ (K̃/Γ(5/6)) φ′(t) w^{−1/6}/(1+w) e^{−(2 + t(1+w))y²}`. -/
theorem airySWD_div_eq {y : ℝ} (hy : 0 < y) :
    airySWD y / y = airyKD * Real.Gamma (1 / 6) * lapPhi 0 * Real.exp (-2 * y ^ 2) +
      ∫ q, airyKD / Real.Gamma (5 / 6) * mixK q * Real.exp (-(2 + mixC q) * y ^ 2) ∂mixNu := by
  have hr : 0 < airySR y := by unfold airySR; have := airySB_pos; positivity
  have hA := airyAiD_eq_lapM hr
  rw [bessZeta_airySR hy] at hA
  have hsq : Real.sqrt (airySR y) = Real.sqrt airySB * y ^ (2 / 3 : ℝ) := by
    rw [airySR, Real.sqrt_mul airySB_pos.le, Real.sqrt_eq_rpow (y ^ (4 / 3 : ℝ)),
      ← Real.rpow_mul hy.le]
    norm_num
  have hL : Real.exp (-y ^ 2) * lapM 1 (y ^ 2) = Real.exp (-2 * y ^ 2) *
      ∫ t in Ioi (0 : ℝ), t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(y ^ 2 * t)) := by
    rw [lapM, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : (0 : ℝ) < v := hv
    have hW := one_add_mul_lapW hv0
    have he : Real.exp (-y ^ 2) * Real.exp (-(y ^ 2 * (1 + v))) =
        Real.exp (-2 * y ^ 2) * Real.exp (-(y ^ 2 * v)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    simp only [airyLapF, pow_one]
    calc Real.exp (-y ^ 2) * ((1 + v) * Real.exp (-(y ^ 2 * (1 + v))) * lapW v)
        = (Real.exp (-y ^ 2) * Real.exp (-(y ^ 2 * (1 + v)))) * ((1 + v) * lapW v) := by ring
      _ = _ := by rw [he, hW]; ring
  have hmix := rpow_mul_integral_lapPhi_mix (s := y ^ 2) (by positivity)
  have hy13 : y ^ (2 / 3 : ℝ) * y ^ (2 / 3 : ℝ) / y = (y ^ 2) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hy, show (y ^ 2 : ℝ) = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hy.le,
      div_eq_iff hy.ne', ← Real.rpow_add_one hy.ne']
    norm_num
  have hint_eq : ∫ q, airyKD / Real.Gamma (5 / 6) * mixK q * Real.exp (-(2 + mixC q) * y ^ 2)
      ∂mixNu = airyKD / Real.Gamma (5 / 6) * Real.exp (-2 * y ^ 2) *
        ∫ q, mixK q * Real.exp (-(y ^ 2 * mixC q)) ∂mixNu := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext q
    rw [show -(2 + mixC q) * y ^ 2 = -2 * y ^ 2 + -(y ^ 2 * mixC q) by ring, Real.exp_add]
    ring
  have hlhs : airySWD y / y = airyKD * (y ^ (2 / 3 : ℝ) * y ^ (2 / 3 : ℝ) / y) *
      (Real.exp (-y ^ 2) * lapM 1 (y ^ 2)) := by
    rw [airySWD, hA, hsq, airyKD]
    ring
  rw [hint_eq, hlhs, hL, hy13]
  calc airyKD * (y ^ 2) ^ (1 / 6 : ℝ) * (Real.exp (-2 * y ^ 2) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(y ^ 2 * t)))
      = airyKD * Real.exp (-2 * y ^ 2) * ((y ^ 2) ^ (1 / 6 : ℝ) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(y ^ 2 * t))) := by ring
    _ = _ := by rw [hmix]; ring

/-! ### The terminant bound with `p = n` -/

theorem rpow_two_mul_add_one_div {y : ℝ} (hy : 0 < y) (N : ℕ) (w : ℝ) :
    y ^ (2 * ((N : ℝ) + 1) - 1) * (w / y) = y ^ (2 * N) * w := by
  rw [show 2 * ((N : ℝ) + 1) - 1 = ((2 * N + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    pow_succ]
  field_simp

/-- The `(q, y)`-integrability behind the mixture form of `w̃(y)/y`. -/
theorem integrable_airySWD_mix (N : ℕ) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => (airyKD / Real.Gamma (5 / 6) * mixK q.1) *
      (q.2 ^ (2 * ((N : ℝ) + 1) - 1) * Real.exp (-(2 + mixC q.1) * q.2 ^ 2)))
      (mixNu.prod (volume.restrict (Ioi 0))) := by
  set p : ℝ := (N : ℝ) + 1 with hpdef
  have hp : 0 < p := by positivity
  set A : ℝ := airyKD * Real.Gamma (1 / 6) * lapPhi 0 with hAdef
  have hA : 0 ≤ A := by
    have := airyKD_pos; have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
    have := lapPhi_nonneg (le_refl (0 : ℝ))
    positivity
  set κ : ℝ × ℝ → ℝ := fun q => airyKD / Real.Gamma (5 / 6) * mixK q with hκdef
  set Ψ : ℝ × ℝ → ℝ → ℝ := fun q y => Real.exp (-(2 + mixC q) * y ^ 2) with hΨdef
  have hG' := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have hκ : ∀ᵐ q ∂mixNu, 0 ≤ κ q := by
    filter_upwards [ae_mixNu_pos] with q hq
    have := mixK_nonneg hq.1.le hq.2.le
    have := airyKD_pos
    simp only [hκdef]; positivity
  have hΨ : ∀ᵐ q ∂mixNu, TermGood p (Ψ q) := by
    filter_upwards [ae_mixNu_pos] with q hq
    exact termGood_gauss hp (by have := mixC_nonneg hq.1.le hq.2.le; linarith)
  set f : (ℝ × ℝ) × ℝ → ℝ := fun q => κ q.1 * (q.2 ^ (2 * p - 1) * Ψ q.1 q.2) with hfdef
  have hfm : Measurable f := by
    simp only [hfdef, hκdef, hΨdef]
    exact ((measurable_mixK.comp measurable_fst).const_mul _).mul
      ((measurable_snd.pow_const _).mul
        ((((measurable_mixC.comp measurable_fst).const_add 2).neg.mul
          (measurable_snd.pow_const 2)).exp))
  have hsec : ∀ y : ℝ, 0 < y → ∀ q, f (q, y) = (airyKD / Real.Gamma (5 / 6) *
      (y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2))) * (mixK q * Real.exp (-(y ^ 2 * mixC q))) :=
    fun y _ q => by
      simp only [hfdef, hκdef, hΨdef]
      rw [show -(2 + mixC q) * y ^ 2 = -2 * y ^ 2 + -(y ^ 2 * mixC q) by ring, Real.exp_add]
      ring
  have hint : Integrable f (mixNu.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    constructor
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun y hy => ?_
      have hy0 : (0 : ℝ) < y := hy
      exact ((integrable_mixK_exp (s := y ^ 2) (by positivity)).const_mul _).congr
        (Eventually.of_forall fun q => (hsec y hy0 q).symm)
    · have hR : IntegrableOn (fun y : ℝ => y ^ (2 * N) * airySWD y -
          A * (y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2))) (Ioi 0) :=
        (integrableOn_pow_mul_airySWD N).sub ((integrableOn_term_gauss hp two_pos).const_mul A)
      refine hR.congr_fun (fun y hy => ?_) measurableSet_Ioi |>.integrable
      have hy0 : (0 : ℝ) < y := hy
      have hnn : ∀ᵐ q ∂mixNu, ‖f (q, y)‖ = f (q, y) := by
        filter_upwards [hκ] with q hq
        exact Real.norm_of_nonneg (by simp only [hfdef, hΨdef]; positivity)
      rw [integral_congr_ae hnn]
      have hval : ∫ q, f (q, y) ∂mixNu = y ^ (2 * p - 1) * ∫ q, κ q * Ψ q y ∂mixNu := by
        rw [← MeasureTheory.integral_const_mul]
        congr 1; ext q; simp only [hfdef]; ring
      have hmix := airySWD_div_eq hy0
      have hI : ∫ q, κ q * Ψ q y ∂mixNu = airySWD y / y - A * Real.exp (-2 * y ^ 2) := by
        rw [hmix]; simp only [hκdef, hΨdef, hAdef]; ring
      rw [hval, hI, mul_sub, rpow_two_mul_add_one_div hy0]
      ring
  exact hint

/-- `w̃(y)/y` satisfies the terminant bound of order `p = N + 1`. -/
theorem termGood_airySWD (N : ℕ) : TermGood ((N : ℝ) + 1) (fun y => airySWD y / y) := by
  set p : ℝ := (N : ℝ) + 1 with hpdef
  have hp : 0 < p := by positivity
  set A : ℝ := airyKD * Real.Gamma (1 / 6) * lapPhi 0 with hAdef
  have hA : 0 ≤ A := by
    have := airyKD_pos; have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
    have := lapPhi_nonneg (le_refl (0 : ℝ))
    positivity
  set κ : ℝ × ℝ → ℝ := fun q => airyKD / Real.Gamma (5 / 6) * mixK q with hκdef
  set Ψ : ℝ × ℝ → ℝ → ℝ := fun q y => Real.exp (-(2 + mixC q) * y ^ 2) with hΨdef
  have hG' := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have hκ : ∀ᵐ q ∂mixNu, 0 ≤ κ q := by
    filter_upwards [ae_mixNu_pos] with q hq
    have := mixK_nonneg hq.1.le hq.2.le
    have := airyKD_pos
    simp only [hκdef]; positivity
  have hΨ : ∀ᵐ q ∂mixNu, TermGood p (Ψ q) := by
    filter_upwards [ae_mixNu_pos] with q hq
    exact termGood_gauss hp (by have := mixC_nonneg hq.1.le hq.2.le; linarith)
  set f : (ℝ × ℝ) × ℝ → ℝ := fun q => κ q.1 * (q.2 ^ (2 * p - 1) * Ψ q.1 q.2) with hfdef
  have hfm : Measurable f := by
    simp only [hfdef, hκdef, hΨdef]
    exact ((measurable_mixK.comp measurable_fst).const_mul _).mul
      ((measurable_snd.pow_const _).mul
        ((((measurable_mixC.comp measurable_fst).const_add 2).neg.mul
          (measurable_snd.pow_const 2)).exp))
  have hsec : ∀ y : ℝ, 0 < y → ∀ q, f (q, y) = (airyKD / Real.Gamma (5 / 6) *
      (y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2))) * (mixK q * Real.exp (-(y ^ 2 * mixC q))) :=
    fun y _ q => by
      simp only [hfdef, hκdef, hΨdef]
      rw [show -(2 + mixC q) * y ^ 2 = -2 * y ^ 2 + -(y ^ 2 * mixC q) by ring, Real.exp_add]
      ring
  have hint : Integrable f (mixNu.prod (volume.restrict (Ioi 0))) := integrable_airySWD_mix N
  have h1 : TermGood p (fun y => A * Real.exp (-2 * y ^ 2)) :=
    (termGood_gauss hp two_pos).const_mul hA
  have h2 : TermGood p (fun y => ∫ q, κ q * Ψ q y ∂mixNu) := TermGood.mix hκ hΨ hint
  refine (h1.add h2).congr fun y hy => ?_
  simp only [hκdef, hΨdef, hAdef]
  exact (airySWD_div_eq hy).symm

/-- **`|ζ J̃_N(ζ)| ≤ (1 + χ(N + 1)) |v_{N+1}|`** for `ζ` off `(−∞, 0]`. -/
theorem norm_zeta_mul_airySJD_le {ζ : ℂ} (hζ : ζ ∈ slitPlane) (N : ℕ) :
    ‖ζ * airySJD N ζ‖ ≤ (1 + airyChi ((N : ℝ) + 1)) * -airyV (N + 1) := by
  have hg := (termGood_airySWD N).2.2 ζ hζ
  have hJ : ζ * airySJD N ζ = ∫ y in Ioi (0 : ℝ),
      ((y ^ (2 * ((N : ℝ) + 1) - 1) * (airySWD y / y) : ℝ) : ℂ) * (ζ / (ζ + (y : ℂ) ^ 2)) := by
    rw [airySJD, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    have h0 := add_sq_ne_zero_of_slit hζ y
    rw [rpow_two_mul_add_one_div hy0]
    push_cast
    field_simp
  have hM : ∫ y in Ioi (0 : ℝ), y ^ (2 * ((N : ℝ) + 1) - 1) * (airySWD y / y) = -airyV (N + 1) := by
    rw [← airySMomD_eq, airySMomD]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => rpow_two_mul_add_one_div hy _ _
  rw [hJ]
  rw [hM] at hg
  exact hg

/-- **DLMF 9.7.17, the `χ(n + σ) + 1` factor for (9.7.6)** (`σ = 0`, `n ≥ 1`), open sector
`|ph z| < 2π/3`. -/
theorem dlmf_9_7_17_AiD_chi_open {z : ℂ} (hz : z ≠ 0) (h : |arg z| < 2 * π / 3) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ (airyChi (n : ℝ) + 1) * |airyV n| / ‖airyZeta z‖ ^ n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hs := airyZeta_mem_slitPlane hz h
  have hζ0 := airyZeta_ne_zero hz
  have hn' : 0 < ‖airyZeta z‖ := norm_pos_iff.2 hζ0
  have hv : |airyV (N + 1)| = -airyV (N + 1) := by
    have := airySMomD_eq N; have := airySMomD_nonneg N
    rw [abs_of_nonpos (by linarith)]
  have hb := norm_zeta_mul_airySJD_le hs N
  rw [norm_mul] at hb
  rw [airyAiDRem_eq_airySJD hz h N, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_pow, hv]
  push_cast
  rw [pow_succ, le_div_iff₀ (by positivity)]
  calc 1 / ‖airyZeta z‖ ^ N * ‖airySJD N (airyZeta z)‖ * (‖airyZeta z‖ ^ N * ‖airyZeta z‖)
      = ‖airyZeta z‖ * ‖airySJD N (airyZeta z)‖ := by field_simp
    _ ≤ _ := by linarith

/-! ### The closed sector -/

theorem continuousAt_airyAiDRem {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    ContinuousAt (airyAiDRem n) z := by
  have hz0 := slitPlane_ne_zero hz
  have hζ := continuousAt_airyZeta hz
  have hζ0 := airyZeta_ne_zero hz0
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hz0)
  unfold airyAiDRem
  refine ContinuousAt.sub ?_ ?_
  · exact ((continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp hζ)).div
      (continuousAt_cpow_const (b := 1 / 4) hz) hq).neg.mul
      differentiable_airyAiD.continuous.continuousAt
  · exact tendsto_finsetSum _ fun k _ =>
      (continuousAt_const.div (hζ.pow k) (pow_ne_zero k hζ0)).tendsto

theorem dlmf_9_7_17_AiD_chi_ray {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (harg : arg z = s * (2 * π / 3)) {n : ℕ} (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ (airyChi (n : ℝ) + 1) * |airyV n| / ‖airyZeta z‖ ^ n := by
  have hpi := Real.pi_pos
  have hsl : z ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]; refine ⟨fun hp => ?_, hz⟩
    rw [hp] at harg; rcases hs with h | h <;> rw [h] at harg <;> linarith
  set w : ℝ → ℂ := fun t => z * cexp (((-(s * t)) : ℝ) * I) with hw
  have hwz : Tendsto w (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous w := by simp only [hw]; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hw] using this
  have hnorm : ∀ t : ℝ, ‖w t‖ = ‖z‖ := fun t => by
    simp only [hw, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖airyAiDRem n (w t)‖ ≤
      (airyChi (n : ℝ) + 1) * |airyV n| / ‖airyZeta z‖ ^ n := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 3 by positivity)] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hw0 : w t ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
    have hval : arg z + -(s * t) = s * (2 * π / 3 - t) := by rw [harg]; ring
    have hb1 : -π < arg z + -(s * t) := by
      rw [hval]; rcases hs with h | h <;> rw [h] <;> linarith
    have hb2 : arg z + -(s * t) ≤ π := by
      rw [hval]; rcases hs with h | h <;> rw [h] <;> linarith
    have harg' : arg (w t) = arg z + -(s * t) := airy_arg_rot hz hb1 hb2
    have hlt : |arg (w t)| < 2 * π / 3 := by
      rw [harg', hval, abs_mul]
      have hsa : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      rw [hsa, one_mul, abs_of_pos (by linarith)]; linarith
    have hb := dlmf_9_7_17_AiD_chi_open hw0 hlt hn
    rwa [norm_airyZeta_rpow, hnorm, ← norm_airyZeta_rpow] at hb
  exact le_of_tendsto ((continuous_norm.continuousAt.comp
    (continuousAt_airyAiDRem hsl n)).tendsto.comp hwz) hev

/-- **DLMF 9.7.17, the `χ(n + σ) + 1` factor for (9.7.6)** (`σ = 0`, `n ≥ 1`), on the closed
sector `|ph z| ≤ 2π/3`: `|S_n(z)| ≤ (χ(n) + 1)|v_n|/|ζ|ⁿ`. -/
theorem dlmf_9_7_17_AiD_chi {z : ℂ} (hz : z ≠ 0) (h : |arg z| ≤ 2 * π / 3) {n : ℕ} (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ (airyChi (n : ℝ) + 1) * |airyV n| / ‖airyZeta z‖ ^ n := by
  rcases h.lt_or_eq with hlt | heq
  · exact dlmf_9_7_17_AiD_chi_open hz hlt hn
  rcases le_or_gt 0 (arg z) with ha | ha
  · exact dlmf_9_7_17_AiD_chi_ray hz (Or.inl rfl) (by rw [abs_of_nonneg ha] at heq; linarith) hn
  · exact dlmf_9_7_17_AiD_chi_ray hz (Or.inr rfl) (by rw [abs_of_neg ha] at heq; linarith) hn

/-! ### (9.7.8) and 9.7.16: `Bi′` on the positive axis -/

/-- On the ray `ph z = 2π/3` the normalized `Ai′` is `√π x^{−1/4} e^{−ξ}(Bi′(x) + i Ai′(x))`. -/
theorem airyAiDRem_two_thirds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    airyAiDRem n ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) =
      ((Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) * Airy.BiD x -
        ∑ k ∈ Finset.range n, airyV k / airyXi x ^ k : ℝ) : ℂ) +
      ((Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) * Airy.AiD x : ℝ) : ℂ) * I := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have ha : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
  have hpi := Real.pi_pos
  have h1 : -π < arg (x : ℂ) + 2 * π / 3 := by rw [ha]; linarith
  have h2 : arg (x : ℂ) + 2 * π / 3 ≤ π := by rw [ha]; linarith
  have hz : airyZeta ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) = -(airyXi x : ℂ) := by
    rw [airyZeta_rot hx0 h1 h2, airyZeta_ofReal hx,
      show (3 / 2 : ℂ) * ((2 * π / 3 : ℝ) : ℂ) * I = π * I by push_cast; ring, exp_pi_mul_I]
    ring
  have hq : ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) ^ (1 / 4 : ℂ) =
      ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (((π / 6 : ℝ) : ℂ) * I) := by
    rw [cpow_rot hx0 h1 h2, ofReal_cpow hx.le]
    congr 1
    · push_cast; ring_nf
    · congr 1; push_cast; ring
  have hA := dlmf_9_2_11_lower_deriv (x : ℂ)
  rw [airyAiD_ofReal, airyBiD_ofReal, show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by
    push_cast; ring] at hA
  have hP : cexp (((π / 6 : ℝ) : ℂ) * I) * cexp (π * I / 3) = I := by
    rw [← Complex.exp_add, show ((π / 6 : ℝ) : ℂ) * I + π * I / 3 = ((π / 2 : ℝ) : ℂ) * I by
      push_cast; ring, cexp_pi_div_two_I]
  have hC : cexp (((2 * π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 3) * cexp (π * I / 3) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ k * (airyV k : ℂ) / (-(airyXi x : ℂ)) ^ k =
      (airyV k : ℂ) / (airyXi x : ℂ) ^ k := fun k => by
    rw [neg_pow (airyXi x : ℂ), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  have hsum : ∑ k ∈ Finset.range n, (-1) ^ k * (airyV k : ℂ) / (-(airyXi x : ℂ)) ^ k =
      ((∑ k ∈ Finset.range n, airyV k / airyXi x ^ k : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun k _ => hterm k]; push_cast; rfl
  have hx4 : (x ^ (1 / 4 : ℝ) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hneg : x ^ (-(1 / 4) : ℝ) = (x ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hx.le _
  rw [airyAiDRem, hz, hq, hsum, hneg]
  have hE6 : cexp (((π / 6 : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hP0 : cexp (π * I / 3) ≠ 0 := Complex.exp_ne_zero _
  generalize airyAiD ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) = Az at *
  rw [hC] at hA
  generalize cexp (((π / 6 : ℝ) : ℂ) * I) = E6 at *
  generalize cexp (π * I / 3) = P at *
  have hAz : Az = ((Airy.AiD x : ℂ) - I * Airy.BiD x) / (2 * P) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hP0)]
    apply mul_left_cancel₀ hP0
    linear_combination hA
  rw [hAz]
  push_cast
  generalize cexp (-(airyXi x : ℂ)) = Ex
  have hX : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx4
  generalize ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) = X at *
  field_simp
  linear_combination (-(Real.sqrt π : ℂ) * Ex * (Airy.AiD x : ℂ) * I -
    (Real.sqrt π : ℂ) * Ex * (Airy.BiD x : ℂ)) * hP + (-(Real.sqrt π : ℂ) * Ex * (Airy.AiD x : ℂ)) * I_sq

/-- **§9.7(iii) for (9.7.8)** (Nemes 2017b): for `x > 0` and `n ≥ 1`, the error in
`Bi′(x) ∼ x^{1/4} e^{ξ}/√π ∑ v_k/ξ^k` after `n` terms is bounded in magnitude by the first
neglected term times `χ(n) + 1`. Stated for the normalized error
`√π x^{−1/4} e^{−ξ} Bi′(x) − ∑_{k<n} v_k/ξ^k`. -/
theorem dlmf_9_7_8_bound {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    |Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) * Airy.BiD x -
      ∑ k ∈ Finset.range n, airyV k / airyXi x ^ k| ≤
      (airyChi (n : ℝ) + 1) * (|airyV n| / airyXi x ^ n) := by
  have hpi := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set z := (x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I) with hzdef
  have hz0 : z ≠ 0 := mul_ne_zero hx0 (Complex.exp_ne_zero _)
  have harg : arg z = 2 * π / 3 := by
    rw [hzdef, airy_arg_rot hx0 (by rw [arg_ofReal_of_nonneg hx.le]; linarith)
      (by rw [arg_ofReal_of_nonneg hx.le]; linarith), arg_ofReal_of_nonneg hx.le, zero_add]
  have hb := dlmf_9_7_17_AiD_chi hz0 (by rw [harg, abs_of_pos (by positivity)]) hn
  have hnz : ‖airyZeta z‖ = airyXi x := by
    rw [norm_airyZeta_rpow, hzdef, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hx.le, airyXi]
  rw [hnz, airyAiDRem_two_thirds hx n] at hb
  have hre := abs_re_le_norm (((Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) *
        Airy.BiD x - ∑ k ∈ Finset.range n, airyV k / airyXi x ^ k : ℝ) : ℂ) +
      ((Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) * Airy.AiD x : ℝ) : ℂ) * I)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero] at hre
  calc _ ≤ _ := hre
    _ ≤ _ := hb
    _ = _ := by ring

/-- **DLMF 9.7.16, second inequality**: `Bi′(x) ≤ x^{1/4} e^{ξ}/√π (1 + (π/2 + 1)·7/(72ξ))`,
`x > 0` (`χ(1) = π/2`). -/
theorem dlmf_9_7_16_BiD {x : ℝ} (hx : 0 < x) :
    Airy.BiD x ≤ x ^ (1 / 4 : ℝ) * Real.exp (airyXi x) / Real.sqrt π *
      (1 + (π / 2 + 1) * (7 / (72 * airyXi x))) := by
  have h := dlmf_9_7_8_bound hx (n := 1) le_rfl
  have hv1 : airyV 1 = -(7 / 72) := by norm_num [airyV, airyU]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, Nat.cast_one, pow_one,
    hv1, airyV_zero, airyChi_one] at h
  have hξ := airyXi_pos hx
  have hs := Real.sqrt_pos.2 Real.pi_pos
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := by positivity
  have hE := Real.exp_pos (airyXi x)
  have hle := (abs_le.1 h).2
  have hBd : Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) * Airy.BiD x ≤
      1 + (π / 2 + 1) * (7 / (72 * airyXi x)) := by
    have e : |-(7 / 72 : ℝ)| / airyXi x = 7 / (72 * airyXi x) := by
      rw [abs_neg, abs_of_pos (by norm_num)]; field_simp
    rw [← e]; linarith
  have key : Airy.BiD x = x ^ (1 / 4 : ℝ) * Real.exp (airyXi x) / Real.sqrt π *
      (Real.sqrt π * x ^ (-(1 / 4) : ℝ) * Real.exp (-airyXi x) * Airy.BiD x) := by
    rw [Real.rpow_neg hx.le, Real.exp_neg]
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_left hBd (by positivity)

end Azurite.DLMF
