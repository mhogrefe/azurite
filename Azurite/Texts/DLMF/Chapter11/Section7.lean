/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section12
public import Azurite.Texts.DLMF.Chapter11.Section4

@[expose] public section

/-!
# DLMF §11.7(i) Indefinite Integrals (of the Struve functions), and 11.7.7

Source: <https://dlmf.nist.gov/11.7>.

* **11.7.1–11.7.4** as derivatives (from 11.4.27–11.4.30).
* **11.7.5, 11.7.6** (`struveIntF`, `dlmf_11_7_6`): the integral is along the segment from `0`, `|ph z| < π`, `ℜν > −1`. The power on the page,
  `(½z²)^{ν+1}`, is principal only for `|ph z| ≤ ½π` (`dlmf_11_7_6_printed`); in general it is `2^{−ν−1}z^{2ν+2}`.
* **11.7.7** (`dlmf_11_7_7`): termwise, with 5.12.2.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### (i) -/

/-- **DLMF 11.7.1, 11.7.3**: `∫z^ν𝐇_{ν−1}(z)dz = z^ν𝐇_ν(z)`, `∫z^ν𝐋_{ν−1}(z)dz = z^ν𝐋_ν(z)`. -/
theorem dlmf_11_7_1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => z ^ ν * struveH ν z) (z ^ ν * struveH (ν - 1) z) z ∧
      HasDerivAt (fun z => z ^ ν * struveL ν z) (z ^ ν * struveL (ν - 1) z) z := dlmf_11_4_27 ν hz

/-- **DLMF 11.7.2, 11.7.4**: `∫z^{−ν}𝐇_{ν+1}(z)dz = −z^{−ν}𝐇_ν(z) + 2^{−ν}z/(√πΓ(ν+3/2))`,
`∫z^{−ν}𝐋_{ν+1}(z)dz = z^{−ν}𝐋_ν(z) − 2^{−ν}z/(√πΓ(ν+3/2))`. -/
theorem dlmf_11_7_2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z => -(z ^ (-ν) * struveH ν z) + 2 ^ (-ν) * z / (√π * Gamma (ν + 3 / 2))) (z ^ (-ν) * struveH (ν + 1) z) z ∧
      HasDerivAt (fun z => z ^ (-ν) * struveL ν z - 2 ^ (-ν) * z / (√π * Gamma (ν + 3 / 2))) (z ^ (-ν) * struveL (ν + 1) z) z := by
  obtain ⟨h1, h2⟩ := dlmf_11_4_28 ν hz
  have h3 := ((hasDerivAt_id z).const_mul (2 ^ (-ν) : ℂ)).div_const (√π * Gamma (ν + 3 / 2))
  exact ⟨(h1.neg.add h3).congr_deriv (by rw [mul_one]; ring), (h2.sub h3).congr_deriv (by rw [mul_one]; ring)⟩

/-- **DLMF 11.7.5**: `f_ν(z) = ∫₀ᶻ t^ν𝐇_ν(t)dt`, along the segment. -/
noncomputable def struveIntF (ν z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, z * ((z * s) ^ ν * struveH ν (z * s))

theorem mul_ofReal_cpow_pos (z s : ℂ) {t : ℝ} (ht : 0 < t) : (z * t) ^ s = (t : ℂ) ^ s * z ^ s := by
  rw [mul_comm, ofReal_pos_mul_cpow ht]

/-- `𝐇_ν(zt) = t^{ν+1}(½z)^{ν+1}∑ c_k(ν)(¼z²t²)^k`, `t > 0`. -/
theorem struveH_mul_ofReal (ν z : ℂ) {t : ℝ} (ht : 0 < t) :
    struveH ν (z * t) = (t : ℂ) ^ (ν + 1) * ((1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (1 / 4 * (z * t) ^ 2)) := by
  rw [struveH_eq, qser, ← mul_assoc (1 / 2 : ℂ), mul_ofReal_cpow_pos _ _ ht, mul_assoc]

theorem intervalIntegrable_ofReal_cpow_mul {p : ℂ} (hp : -1 < p.re) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ p * g t) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_cpow' hp).mul_continuousOn hg.continuousOn

theorem slit_mul_ofReal {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 < t) : z * t ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rw [mul_comm, re_ofReal_mul, im_ofReal_mul]
  exact hz.imp (fun h => by positivity) fun h => mul_ne_zero ht.ne' h

theorem intervalIntegrable_struveIntF {ν : ℂ} (hν : -1 < ν.re) (z : ℂ) :
    IntervalIntegrable (fun s : ℝ => z * ((z * s) ^ ν * struveH ν (z * s))) volume 0 1 := by
  have h := intervalIntegrable_ofReal_cpow_mul (p := 2 * ν + 1) (by simp; linarith)
    (g := fun t : ℝ => z * z ^ ν * ((1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (1 / 4 * (z * t) ^ 2)))
    (continuous_const.mul (continuous_const.mul ((continuous_pseries_struveC ν).comp (by fun_prop))))
  refine h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_))
  rw [uIoc_of_le zero_le_one] at ht
  simp only
  rw [struveH_mul_ofReal ν z ht.1, mul_ofReal_cpow_pos _ _ ht.1, show 2 * ν + 1 = ν + (ν + 1) by ring,
    cpow_add _ _ (ofReal_ne_zero.2 ht.1.ne')]
  ring

/-- **DLMF 11.7.6**: `f_{ν+1}(z) = (2ν+1)f_ν(z) − z^{ν+1}𝐇_ν(z) + 2^{−ν−1}z^{2ν+2}/((ν+1)√πΓ(ν+3/2))`, `ℜν > −1`, `|ph z| < π`. -/
theorem dlmf_11_7_6 {ν : ℂ} (hν : -1 < ν.re) {z : ℂ} (hz : z ∈ slitPlane) : struveIntF (ν + 1) z =
    (2 * ν + 1) * struveIntF ν z - z ^ (ν + 1) * struveH ν z + (1 / 2) ^ (ν + 1) * z ^ (2 * ν + 2) / ((ν + 1) * √π * Gamma (ν + 3 / 2)) := by
  have hz0 := slitPlane_ne_zero hz
  have hν1 : ν + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have hre1 : 0 < (ν + 1).re := by simp; linarith
  -- the derivative of `w^{ν+1}𝐇_ν(w)`
  have hd : ∀ w ∈ slitPlane, HasDerivAt (fun w => w ^ (ν + 1) * struveH ν w)
      ((2 * ν + 1) * (w ^ ν * struveH ν w) + 2 ^ (-ν) / (√π * Gamma (ν + 3 / 2)) * w ^ (2 * ν + 1) - w ^ (ν + 1) * struveH (ν + 1) w) w := fun w hw => by
    have hw0 := slitPlane_ne_zero hw
    have h1 := (hasDerivAt_cpow_slit (ν + 1) hw).mul (hasDerivAt_struveH_sub ν hw)
    have h2 := dlmf_11_4_23 ν hw
    refine h1.congr_deriv ?_
    have e : (1 / 2 * w) ^ ν = 2 ^ (-ν) * w ^ ν := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
        inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg]
    rw [e] at h2
    rw [show 2 * ν + 1 = ν + (ν + 1) by ring, cpow_add ν (ν + 1) hw0, cpow_add _ _ hw0, cpow_one]
    generalize w ^ ν = p at *
    rw [eq_sub_of_add_eq h2]
    field_simp
    ring
  have hin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z * (t : ℂ)) z t := fun t => by simpa using ((hasDerivAt_id t).ofReal_comp).const_mul z
  -- the limits at the ends
  have hlim0 : Tendsto (fun t : ℝ => (z * t) ^ (ν + 1) * struveH ν (z * t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ => (t : ℂ) ^ (ν + 1) * z ^ (ν + 1) * ((t : ℂ) ^ (ν + 1) *
        ((1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (1 / 4 * (z * t) ^ 2))) :=
      ((continuous_ofReal_cpow_const hre1).mul continuous_const).mul ((continuous_ofReal_cpow_const hre1).mul
        (continuous_const.mul ((continuous_pseries_struveC ν).comp (by fun_prop))))
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [ofReal_zero, zero_cpow hν1, zero_mul, zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [struveH_mul_ofReal ν z ht, mul_ofReal_cpow_pos _ _ ht]
  have hlim1 : Tendsto (fun t : ℝ => (z * t) ^ (ν + 1) * struveH ν (z * t)) (𝓝[<] 1) (𝓝 (z ^ (ν + 1) * struveH ν z)) := by
    have h1 : ContinuousAt (fun t : ℝ => (z * t) ^ (ν + 1) * struveH ν (z * t)) 1 :=
      ContinuousAt.comp (g := fun w => w ^ (ν + 1) * struveH ν w) (f := fun t : ℝ => z * (t : ℂ)) (by simpa using (hd z hz).continuousAt) (by fun_prop)
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  have i1 := intervalIntegrable_struveIntF hν z
  have i2 := intervalIntegrable_struveIntF (ν := ν + 1) (by simp; linarith) z
  have hp : -1 < (2 * ν + 1).re := by simp; linarith
  have i3 : IntervalIntegrable (fun t : ℝ => z * z ^ (2 * ν + 1) * (t : ℂ) ^ (2 * ν + 1)) volume 0 1 := (intervalIntegral.intervalIntegrable_cpow' hp).const_mul _
  set K := 2 ^ (-ν) / (√π * Gamma (ν + 3 / 2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (f' := fun t : ℝ => (2 * ν + 1) * (z * ((z * t) ^ ν * struveH ν (z * t))) + K * (z * z ^ (2 * ν + 1) * (t : ℂ) ^ (2 * ν + 1)) -
      z * ((z * t) ^ (ν + 1) * struveH (ν + 1) (z * t)))
    (fun t ht => (HasDerivAt.comp t (hd _ (slit_mul_ofReal hz ht.1)) (hin t)).congr_deriv (by rw [mul_ofReal_cpow_pos z (2 * ν + 1) ht.1]; ring))
    (((i1.const_mul _).add (i3.const_mul _)).sub i2) hlim0 hlim1
  rw [intervalIntegral.integral_sub ((i1.const_mul _).add (i3.const_mul _)) i2, intervalIntegral.integral_add (i1.const_mul _) (i3.const_mul _),
    intervalIntegral.integral_const_mul (2 * ν + 1), intervalIntegral.integral_const_mul K, intervalIntegral.integral_const_mul (z * z ^ (2 * ν + 1)),
    integral_cpow (Or.inl hp), sub_zero] at h
  have h22 : 2 * ν + 1 + 1 ≠ 0 := by rw [show 2 * ν + 1 + 1 = 2 * (ν + 1) by ring]; exact mul_ne_zero two_ne_zero hν1
  rw [ofReal_one, one_cpow, ofReal_zero, zero_cpow h22, sub_zero] at h
  change (2 * ν + 1) * struveIntF ν z + _ - struveIntF (ν + 1) z = _ at h
  have e1 : z * z ^ (2 * ν + 1) = z ^ (2 * ν + 2) := by rw [show 2 * ν + 2 = 2 * ν + 1 + 1 by ring, cpow_add (2 * ν + 1) 1 hz0, cpow_one, mul_comm]
  have e2 : (1 / 2 : ℂ) ^ (ν + 1) = 2 ^ (-ν) / 2 := by
    rw [cpow_add _ _ (by norm_num), cpow_one, one_div, inv_cpow _ _ (by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_neg]; ring
  rw [e1] at h
  have e3 : (1 / 2) ^ (ν + 1) * z ^ (2 * ν + 2) / ((ν + 1) * √π * Gamma (ν + 3 / 2)) = K * (z ^ (2 * ν + 2) * (1 / (2 * ν + 1 + 1))) := by
    rw [e2, show 2 * ν + 1 + 1 = 2 * (ν + 1) by ring]
    simp only [K, div_eq_mul_inv, mul_inv]; ring
  rw [e3]
  linear_combination -h

/-- **DLMF 11.7.6** as printed, with `(½z²)^{ν+1}`, for `−½π < ph z ≤ ½π`. -/
theorem dlmf_11_7_6_printed {ν : ℂ} (hν : -1 < ν.re) {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : struveIntF (ν + 1) z =
    (2 * ν + 1) * struveIntF ν z - z ^ (ν + 1) * struveH ν z + (1 / 2 * z ^ 2) ^ (ν + 1) / ((ν + 1) * √π * Gamma (ν + 3 / 2)) := by
  rw [dlmf_11_7_6 hν (mem_slitPlane_iff_arg.2 ⟨by linarith [Real.pi_pos], hz⟩)]
  congr 2
  have h3 : log (z ^ 2) = 2 * log z := by
    have h4 : (2 * log z).im = 2 * arg z := by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, log_im]
    have h5 : z ^ 2 = cexp (2 * log z) := by rw [two_mul, Complex.exp_add, Complex.exp_log hz, sq]
    rw [h5, Complex.log_exp (by rw [h4]; linarith) (by rw [h4]; linarith)]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), cpow_def_of_ne_zero (pow_ne_zero 2 hz), h3,
    cpow_def_of_ne_zero hz]
  congr 2; ring

/-! ### 11.7.7 -/

/-- `∑_{k≥0} (−1)^k z^{2k+2}/(2k+2)! = 1 − cos z`. -/
theorem hasSum_one_sub_cos_pow (z : ℂ) : HasSum (fun k : ℕ => (-1) ^ k * z ^ (2 * k + 2) / ((2 * k + 2)! : ℂ)) (1 - cos z) := by
  have h := ((hasSum_nat_add_iff' 1).2 (Complex.hasSum_cos z)).neg
  simp only [Finset.sum_range_one, pow_zero, mul_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [neg_sub] at h
  refine h.congr_fun fun k => ?_
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]; ring

/-- **DLMF 11.7.7**: `∫₀^{π/2} 𝐇_ν(z sin θ)(sin θ)^{ν+1}/(cos θ)^{2ν}dθ = 2^{−ν}/√π·Γ(½−ν)z^{ν−1}(1 − cos z)`, `−3/2 < ℜν < ½`, `z ≠ 0`. -/
theorem dlmf_11_7_7 {ν : ℂ} (h1 : -3 / 2 < ν.re) (h2 : ν.re < 1 / 2) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), struveH ν (z * Real.sin θ) * ((Real.sin θ : ℂ) ^ (ν + 1) / (Real.cos θ : ℂ) ^ (2 * ν)) =
      2 ^ (-ν) / √π * Gamma (1 / 2 - ν) * z ^ (ν - 1) * (1 - cos z) := by
  have hπ := Real.pi_pos
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hπ)
  set u := 1 / 4 * z ^ 2 with hu
  -- the Beta integrals
  set w : ℕ → ℝ → ℂ := fun k θ => (Real.sin θ : ℂ) ^ (2 * (ν + k + 3 / 2) - 1) * (Real.cos θ : ℂ) ^ (2 * (1 / 2 - ν) - 1) with hw
  have hra : ∀ k : ℕ, 0 < (ν + k + 3 / 2).re := fun k => by simp; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hrb : 0 < (1 / 2 - ν).re := by simp; linarith
  have hB : ∀ k, ∫ θ in (0 : ℝ)..(π / 2), w k θ = 1 / 2 * dlmfBeta (ν + k + 3 / 2) (1 / 2 - ν) := fun k => dlmf_5_12_2 (hra k) hrb
  -- integrability of the first
  have hint0 : IntegrableOn (w 0) (Ioc 0 (π / 2)) := by
    by_contra hc
    have h3 := hB 0
    rw [intervalIntegral.integral_of_le (by positivity), integral_undef hc] at h3
    have h4 : dlmfBeta (ν + (0 : ℕ) + 3 / 2) (1 / 2 - ν) ≠ 0 := div_ne_zero
      (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (hra 0)) (Complex.Gamma_ne_zero_of_re_pos hrb)) (Complex.Gamma_ne_zero_of_re_pos (by
        rw [show ν + ((0 : ℕ) : ℂ) + 3 / 2 + (1 / 2 - ν) = ((2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; norm_num))
    exact h4 (by have := h3.symm; simpa using this)
  have hsc : ∀ θ ∈ Ioo 0 (π / 2), 0 < Real.sin θ ∧ 0 < Real.cos θ := fun θ hθ =>
    ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]), Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩⟩
  have hwk : ∀ k : ℕ, ∀ θ ∈ Ioo 0 (π / 2), w k θ = (Real.sin θ : ℂ) ^ (2 * k) * w 0 θ := fun k θ hθ => by
    have hs := (hsc θ hθ).1
    simp only [hw]
    rw [← mul_assoc, ← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.2 hs.ne')]
    congr 2; push_cast; ring
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at hint0
  have hmk : ∀ k : ℕ, IntegrableOn (w k) (Ioo 0 (π / 2)) ∧ ∫ θ in Ioo 0 (π / 2), ‖w k θ‖ ≤ ∫ θ in Ioo 0 (π / 2), ‖w 0 θ‖ := fun k => by
    have hle : ∀ θ ∈ Ioo 0 (π / 2), ‖w k θ‖ ≤ ‖w 0 θ‖ := fun θ hθ => by
      rw [hwk k θ hθ, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (hsc θ hθ).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hsc θ hθ).1.le (Real.sin_le_one θ))
    have hi : IntegrableOn (w k) (Ioo 0 (π / 2)) := Integrable.mono hint0 (Measurable.aestronglyMeasurable (by simp only [hw]; fun_prop))
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hle))
    exact ⟨hi, setIntegral_mono_on hi.norm hint0.norm measurableSet_Ioo hle⟩
  -- termwise integration
  set F : ℕ → ℝ → ℂ := fun k θ => (1 / 2 * z) ^ (ν + 1) * (struveC ν k * u ^ k) * w k θ
  have hsumn := (struveC_entire ν).summable u |>.norm
  have hS := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioo 0 (π / 2))) (F := F) (fun k => (hmk k).1.const_mul _) (by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun θ => norm_nonneg _) (fun k => ?_)
      ((hsumn.mul_left ‖(1 / 2 * z) ^ (ν + 1)‖).mul_right (∫ θ in Ioo 0 (π / 2), ‖w 0 θ‖))
    simp only [F, norm_mul, integral_const_mul]
    rw [← norm_mul (struveC ν k)]
    exact mul_le_mul_of_nonneg_left (hmk k).2 (by positivity))
  have hpt : ∀ θ ∈ Ioo 0 (π / 2), ∑' k, F k θ = struveH ν (z * Real.sin θ) * ((Real.sin θ : ℂ) ^ (ν + 1) / (Real.cos θ : ℂ) ^ (2 * ν)) := fun θ hθ => by
    obtain ⟨hs, hc⟩ := hsc θ hθ
    have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have e1 : ∀ k, F k θ = (1 / 2 * z) ^ (ν + 1) * w 0 θ * (struveC ν k * (1 / 4 * (z * Real.sin θ) ^ 2) ^ k) := fun k => by
      simp only [F]
      rw [hwk k θ hθ, show 1 / 4 * (z * (Real.sin θ : ℂ)) ^ 2 = u * (Real.sin θ : ℂ) ^ 2 by rw [hu]; ring, mul_pow, ← pow_mul]; ring
    rw [tsum_congr e1, tsum_mul_left, struveH_mul_ofReal ν z hs]
    simp only [hw]
    rw [show 2 * (ν + ((0 : ℕ) : ℂ) + 3 / 2) - 1 = (ν + 1) + (ν + 1) by push_cast; ring, cpow_add _ _ hs0, show 2 * (1 / 2 - ν) - 1 = -(2 * ν) by ring, cpow_neg]
    simp only [pseries, div_eq_mul_inv]; ring
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, ← setIntegral_congr_fun measurableSet_Ioo hpt]
  refine hS.unique ?_
  have hcos := (hasSum_one_sub_cos_pow z).mul_left (2 ^ (-ν) / √π * Gamma (1 / 2 - ν) * z ^ (ν - 1))
  refine hcos.congr_fun fun k => ?_
  simp only [F]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity), hB k, dlmfBeta,
    show ν + k + 3 / 2 + (1 / 2 - ν) = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial, struveC]
  have hG := Complex.Gamma_ne_zero_of_re_pos (hra k)
  have hf := Gamma_nat_add_half_mul_factorial (k + 1)
  rw [show ((k + 1 : ℕ) : ℂ) + 1 / 2 = k + 3 / 2 by push_cast; ring, show 2 * (k + 1) = 2 * k + 2 by ring] at hf
  have hG2 : Gamma ((k : ℂ) + 3 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hf1 : (((k + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have hf2 : (((2 * k + 2)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 2).factorial_ne_zero
  have e2 : (1 / 2 * z) ^ (ν + 1) = 2 ^ (-ν) / 2 * (z ^ (ν - 1) * z ^ 2) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), cpow_add _ _ two_ne_zero,
      cpow_one, cpow_neg, show ν + 1 = ν - 1 + ((2 : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ hz, cpow_natCast, mul_inv]
    ring
  have e3 : u ^ k = (4 ^ k)⁻¹ * z ^ (2 * k) := by rw [hu, mul_pow, pow_mul, one_div, inv_pow]
  have e4 : (Gamma ((k : ℂ) + 3 / 2))⁻¹ * (((k + 1)! : ℕ) : ℂ)⁻¹ = 4 ^ (k + 1) * ((√π : ℝ) : ℂ)⁻¹ * (((2 * k + 2)! : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, hf]; field_simp
  rw [e2, e3]
  have h4 : ((4 : ℂ) ^ k)⁻¹ * 4 ^ (k + 1) = 4 := by rw [pow_succ]; field_simp
  have hG' : (Gamma (ν + k + 3 / 2))⁻¹ * Gamma (ν + k + 3 / 2) = 1 := inv_mul_cancel₀ hG
  generalize (Gamma (ν + k + 3 / 2))⁻¹ = g' at *
  generalize Gamma (ν + k + 3 / 2) = g at *
  generalize (Gamma ((k : ℂ) + 3 / 2))⁻¹ = c at *
  generalize Gamma (1 / 2 - ν) = B
  generalize z ^ (ν - 1) = p
  generalize ((4 : ℂ) ^ k)⁻¹ = q at *
  generalize (4 : ℂ) ^ (k + 1) = q' at *
  simp only [div_eq_mul_inv]
  rw [show z ^ (2 * k + 2) = z ^ (2 * k) * z ^ 2 from pow_add _ _ _]
  linear_combination ((2 : ℂ) ^ (-ν) * 2⁻¹ * (p * z ^ 2) * ((-1) ^ k * (q * z ^ (2 * k))) * (1 * 2⁻¹) * B) * (c * (((k + 1)! : ℕ) : ℂ)⁻¹ * hG' + e4) +
    ((2 : ℂ) ^ (-ν) * 2⁻¹ * (p * z ^ 2) * ((-1) ^ k * z ^ (2 * k)) * (1 * 2⁻¹) * B * ((√π : ℝ) : ℂ)⁻¹ * (((2 * k + 2)! : ℕ) : ℂ)⁻¹) * h4

end Azurite.DLMF
