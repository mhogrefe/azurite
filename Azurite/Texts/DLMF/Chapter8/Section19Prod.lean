/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19Int

@[expose] public section

/-!
# DLMF 8.19.26, and the missing condition in 8.19.25

* **8.19.26** (`dlmf_8_19_26`): `∫_0^∞ E_p(t) E_q(t) dt = (L(p) + L(q))/(p + q − 1)`,
  `p, q > 0`, `p + q > 1`, `L(p) = ∫_0^∞ e^{−t} E_p(t) dt` (8.19.27): by 8.19.12, 8.19.13,
  `d(t E_p E_q)/dt = (p + q − 1) E_p E_q − e^{−t}(E_p + E_q)`, and `t E_p E_q → 0` at `0` and `∞`.
  Near `0`, `E_p(t) ≤ E_r(t) ≤ Γ(1 − r) t^{r−1}` for `0 < r < 1`, `r ≤ p`.
* `dlmf_8_19_25_not_integrable`: for `a = 0`, `p = 3`, `b = −½` (so `ℜa > −1`, `ℜ(p + b) > 1`)
  the integral in 8.19.25 diverges; the condition `ℜb > 0` is missing in DLMF.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Bounds for `E_p(t)`, real `p` -/

theorem genExpIntR_anti_param {r p : ℝ} (h : r ≤ p) {t : ℝ} (ht : 0 < t) :
    genExpIntR p t ≤ genExpIntR r t := by
  refine setIntegral_mono_on (integrableOn_genExpIntR p ht) (integrableOn_genExpIntR r ht)
    measurableSet_Ioi fun u hu => ?_
  have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
    (Real.exp_pos _).le

/-- `E_p(t) ≥ E_p(1)` for `0 < t ≤ 1`. -/
theorem genExpIntR_ge_one (p : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    genExpIntR p 1 ≤ genExpIntR p t := by
  refine setIntegral_mono_on (integrableOn_genExpIntR p one_pos) (integrableOn_genExpIntR p ht)
    measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hu0.le _)
  nlinarith

theorem genExpIntR_eq_incGamma (r : ℝ) {t : ℝ} (ht : 0 < t) :
    genExpIntR r t = t ^ (r - 1) * incGammaUpperR (1 - r) t := by
  have h := genExpIntE_ofReal r ht
  rw [genExpIntE, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
    incGammaUpper_ofReal _ ht.le, show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow ht.le] at h
  exact_mod_cast h.symm

/-- `E_r(t) ≤ Γ(1 − r) t^{r−1}` for `r < 1`. -/
theorem genExpIntR_le_rpow {r : ℝ} (hr : r < 1) {t : ℝ} (ht : 0 < t) :
    genExpIntR r t ≤ Real.Gamma (1 - r) * t ^ (r - 1) := by
  rw [genExpIntR_eq_incGamma r ht, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
  have h := incGammaLowerR_add_upperR (a := 1 - r) (by linarith) ht
  have h0 : 0 ≤ incGammaLowerR (1 - r) t := by
    rw [incGammaLowerR]
    refine intervalIntegral.integral_nonneg ht.le fun u hu => ?_
    exact mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.exp_pos _).le
  linarith

/-- `E_p(t) ≤ E_p(1) e^{−(t−1)}` for `t ≥ 1`. -/
theorem genExpIntR_le_exp (p : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    genExpIntR p t ≤ genExpIntR p 1 * Real.exp (-(t - 1)) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  have h := norm_genExpIntE_le (p : ℂ) (w := (t : ℂ)) (by simpa using ht)
  rw [genExpIntE_ofReal p ht0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (genExpIntR_pos p ht0)] at h
  simpa using h

theorem continuousAt_genExpIntR (p : ℝ) {t : ℝ} (ht : 0 < t) : ContinuousAt (genExpIntR p) t :=
  (hasDerivAt_genExpIntR p ht).continuousAt

theorem exists_exponents {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q) :
    ∃ r s : ℝ, 0 < r ∧ r < 1 ∧ r ≤ p ∧ 0 < s ∧ s < 1 ∧ s ≤ q ∧ 1 < r + s := by
  set δ := min (min p q) 1 / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδp : δ ≤ p / 3 := by
    rw [hδ]; exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδq : δ ≤ q / 3 := by
    rw [hδ]; exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ1 : δ ≤ 1 / 3 := by
    rw [hδ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨min p (1 - δ), min q (1 - δ), lt_min hp (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), min_le_left _ _, lt_min hq (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), min_le_left _ _, ?_⟩
  rcases le_total p (1 - δ) with h1 | h1 <;> rcases le_total q (1 - δ) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact hpq
  · rw [min_eq_left h1, min_eq_right h2]; linarith
  · rw [min_eq_right h1, min_eq_left h2]; linarith
  · rw [min_eq_right h1, min_eq_right h2]; linarith

/-! ### 8.19.26 -/

theorem integrableOn_Ioi_of_bounds {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) {C₁ e C₂ : ℝ}
    (he : -1 < e) (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, |f t| ≤ C₁ * t ^ e)
    (h2 : ∀ t ∈ Ioi (1 : ℝ), |f t| ≤ C₂ * Real.exp (-t)) : IntegrableOn f (Ioi 0) := by
  have ha : IntegrableOn f (Ioc 0 1) := by
    have hb : IntegrableOn (fun t : ℝ => C₁ * t ^ e) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' he)).const_mul C₁
    exact hb.mono' ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => by
        rw [Real.norm_eq_abs]; exact h1 t ht))
  have hb : IntegrableOn f (Ioi 1) :=
    ((integrableOn_exp_neg_Ioi 1).const_mul C₂).mono'
      ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => by
        rw [Real.norm_eq_abs]; exact h2 t ht))
  have := ha.union hb
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

theorem integrableOn_exp_mul_genExpIntR {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * genExpIntR p t) (Ioi 0) := by
  have hr0 : 0 < min p (1 / 2) := lt_min hp (by norm_num)
  have hr1 : min p (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine integrableOn_Ioi_of_bounds (C₁ := Real.Gamma (1 - min p (1 / 2)))
    (e := min p (1 / 2) - 1) (C₂ := genExpIntR p 1 * Real.exp 1)
    (fun t ht => ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      (continuousAt_genExpIntR p ht)).continuousWithinAt) (by linarith) ?_ ?_
  · intro t ht
    have hE := genExpIntR_pos p ht.1
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hE)]
    have h1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [ht.1]
    calc Real.exp (-t) * genExpIntR p t ≤ 1 * genExpIntR p t :=
          mul_le_mul_of_nonneg_right h1 hE.le
      _ = genExpIntR p t := one_mul _
      _ ≤ genExpIntR (min p (1 / 2)) t := genExpIntR_anti_param (min_le_left _ _) ht.1
      _ ≤ _ := genExpIntR_le_rpow hr1 ht.1
  · intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
    have hE := genExpIntR_pos p ht0
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hE)]
    have h1 := genExpIntR_le_exp p ht1.le
    have h2 : Real.exp (-(t - 1)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have hE1 := genExpIntR_pos p one_pos
    calc Real.exp (-t) * genExpIntR p t ≤ Real.exp (-t) * (genExpIntR p 1 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hE1.le))
            (Real.exp_pos _).le
      _ = _ := by ring

theorem genExpProd_bounds {p q r s : ℝ} (hr1 : r < 1) (hrp : r ≤ p) (hs1 : s < 1)
    (hsq : s ≤ q) :
    (∀ t ∈ Ioc (0 : ℝ) 1, genExpIntR p t * genExpIntR q t ≤
      Real.Gamma (1 - r) * Real.Gamma (1 - s) * t ^ (r + s - 2)) ∧
    (∀ t ∈ Ioi (1 : ℝ), genExpIntR p t * genExpIntR q t ≤
      genExpIntR p 1 * genExpIntR q 1 * Real.exp 2 * Real.exp (-t)) := by
  constructor
  · intro t ht
    have ht0 := ht.1
    have a1 := (genExpIntR_anti_param hrp ht0).trans (genExpIntR_le_rpow hr1 ht0)
    have a2 := (genExpIntR_anti_param hsq ht0).trans (genExpIntR_le_rpow hs1 ht0)
    have e : t ^ (r + s - 2) = t ^ (r - 1) * t ^ (s - 1) := by
      rw [← Real.rpow_add ht0]; ring_nf
    rw [e]
    calc genExpIntR p t * genExpIntR q t
        ≤ Real.Gamma (1 - r) * t ^ (r - 1) * (Real.Gamma (1 - s) * t ^ (s - 1)) :=
          mul_le_mul a1 a2 (genExpIntR_pos q ht0).le
            ((genExpIntR_pos p ht0).le.trans a1)
      _ = _ := by ring
  · intro t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
    have a1 := genExpIntR_le_exp p ht1.le
    have a2 := genExpIntR_le_exp q ht1.le
    have he : Real.exp (-(t - 1)) * Real.exp (-(t - 1)) ≤ Real.exp 2 * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hE1 := (genExpIntR_pos p one_pos).le
    have hE2 := (genExpIntR_pos q one_pos).le
    calc genExpIntR p t * genExpIntR q t
        ≤ genExpIntR p 1 * Real.exp (-(t - 1)) * (genExpIntR q 1 * Real.exp (-(t - 1))) :=
          mul_le_mul a1 a2 (genExpIntR_pos q ht0).le ((genExpIntR_pos p ht0).le.trans a1)
      _ = genExpIntR p 1 * genExpIntR q 1 * (Real.exp (-(t - 1)) * Real.exp (-(t - 1))) := by
          ring
      _ ≤ genExpIntR p 1 * genExpIntR q 1 * (Real.exp 2 * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg hE1 hE2)
      _ = _ := by ring

theorem hasDerivAt_genExpProd (p q : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => y * genExpIntR p y * genExpIntR q y)
      ((p + q - 1) * (genExpIntR p t * genExpIntR q t) -
        Real.exp (-t) * (genExpIntR p t + genExpIntR q t)) t := by
  have h := ((hasDerivAt_id t).mul (hasDerivAt_genExpIntR p ht)).mul (hasDerivAt_genExpIntR q ht)
  have h' : HasDerivAt (fun y => y * genExpIntR p y * genExpIntR q y)
      ((1 * genExpIntR p t + t * -genExpIntR (p - 1) t) * genExpIntR q t +
        t * genExpIntR p t * -genExpIntR (q - 1) t) t := h
  refine h'.congr_deriv ?_
  have hrecp := genExpIntR_rec (p - 1) ht
  have hrecq := genExpIntR_rec (q - 1) ht
  rw [sub_add_cancel] at hrecp hrecq
  linear_combination (-(genExpIntR q t)) * hrecp + (-(genExpIntR p t)) * hrecq

/-- **DLMF 8.19.26**: `∫_0^∞ E_p(t) E_q(t) dt = (L(p) + L(q))/(p + q − 1)`, `p, q > 0`,
`p + q > 1`, with `L(p) = ∫_0^∞ e^{−t} E_p(t) dt` (8.19.27). -/
theorem dlmf_8_19_26 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q) :
    ∫ t in Ioi (0 : ℝ), genExpIntR p t * genExpIntR q t =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * genExpIntR p t) +
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * genExpIntR q t) / (p + q - 1) := by
  obtain ⟨r, s, hr0, hr1, hrp, hs0, hs1, hsq, hrs⟩ := exists_exponents hp hq hpq
  obtain ⟨hb1, hb2⟩ := genExpProd_bounds (p := p) (q := q) hr1 hrp hs1 hsq
  have hΓ : 0 < Real.Gamma (1 - r) * Real.Gamma (1 - s) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hpos : ∀ t : ℝ, 0 < t → 0 < genExpIntR p t * genExpIntR q t := fun t ht =>
    mul_pos (genExpIntR_pos p ht) (genExpIntR_pos q ht)
  have hLp := integrableOn_exp_mul_genExpIntR hp
  have hLq := integrableOn_exp_mul_genExpIntR hq
  have hprod : IntegrableOn (fun t : ℝ => genExpIntR p t * genExpIntR q t) (Ioi 0) :=
    integrableOn_Ioi_of_bounds
      (fun t ht => ((continuousAt_genExpIntR p ht).mul
        (continuousAt_genExpIntR q ht)).continuousWithinAt) (e := r + s - 2) (by linarith)
      (fun t ht => by rw [abs_of_pos (hpos t ht.1)]; exact hb1 t ht)
      (fun t ht => by
        rw [abs_of_pos (hpos t (lt_trans one_pos ht))]; exact hb2 t ht)
  -- `f(t) = t E_p(t) E_q(t)`
  have hcont0 : ContinuousWithinAt (fun y => y * genExpIntR p y * genExpIntR q y) (Ici 0) 0 := by
    have hg : Tendsto (fun t : ℝ => Real.Gamma (1 - r) * Real.Gamma (1 - s) * t ^ (r + s - 1))
        (𝓝[Ici 0] 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 (r + s - 1) (Or.inr (by linarith))).tendsto.const_mul
        (Real.Gamma (1 - r) * Real.Gamma (1 - s)))
      rw [Real.zero_rpow (by linarith), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt]
    simp only [zero_mul]
    refine squeeze_zero_norm' ?_ hg
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] (0 : ℝ) := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos))
    filter_upwards [hmem] with t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]; simp [Real.zero_rpow (by linarith : r + s - 1 ≠ 0)]
    · have hb := hb1 t ⟨h0, ht.2⟩
      rw [Real.norm_eq_abs, mul_assoc, abs_of_pos (mul_pos h0 (hpos t h0))]
      have e : t ^ (r + s - 1) = t * t ^ (r + s - 2) := by
        rw [show r + s - 1 = 1 + (r + s - 2) by ring, Real.rpow_add h0, Real.rpow_one]
      rw [e]
      calc t * (genExpIntR p t * genExpIntR q t)
          ≤ t * (Real.Gamma (1 - r) * Real.Gamma (1 - s) * t ^ (r + s - 2)) :=
            mul_le_mul_of_nonneg_left hb h0.le
        _ = _ := by ring
  have htend : Tendsto (fun y => y * genExpIntR p y * genExpIntR q y) atTop (𝓝 0) := by
    have hg : Tendsto (fun t : ℝ => genExpIntR p 1 * genExpIntR q 1 * Real.exp 2 *
        (t ^ 1 * Real.exp (-t))) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
        (genExpIntR p 1 * genExpIntR q 1 * Real.exp 2)
      rwa [mul_zero] at h
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_gt_atTop 1] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, mul_assoc, abs_of_pos (mul_pos ht0 (hpos t ht0)), pow_one]
    calc t * (genExpIntR p t * genExpIntR q t)
        ≤ t * (genExpIntR p 1 * genExpIntR q 1 * Real.exp 2 * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (hb2 t ht) ht0.le
      _ = _ := by ring
  have hint : IntegrableOn (fun t : ℝ => (p + q - 1) * (genExpIntR p t * genExpIntR q t) -
      Real.exp (-t) * (genExpIntR p t + genExpIntR q t)) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => (p + q - 1) * (genExpIntR p t * genExpIntR q t) -
        (Real.exp (-t) * genExpIntR p t + Real.exp (-t) * genExpIntR q t)) (Ioi 0) :=
      (hprod.const_mul (p + q - 1)).sub (hLp.add hLq)
    exact h.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont0
    (fun t ht => hasDerivAt_genExpProd p q ht) hint htend
  have hsplit : ∫ t in Ioi (0 : ℝ), ((p + q - 1) * (genExpIntR p t * genExpIntR q t) -
      Real.exp (-t) * (genExpIntR p t + genExpIntR q t)) =
      (p + q - 1) * (∫ t in Ioi (0 : ℝ), genExpIntR p t * genExpIntR q t) -
        ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * genExpIntR p t) +
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * genExpIntR q t) := by
    have e : ∫ t in Ioi (0 : ℝ), ((p + q - 1) * (genExpIntR p t * genExpIntR q t) -
        Real.exp (-t) * (genExpIntR p t + genExpIntR q t)) =
        ∫ t in Ioi (0 : ℝ), ((p + q - 1) * (genExpIntR p t * genExpIntR q t) -
          (Real.exp (-t) * genExpIntR p t + Real.exp (-t) * genExpIntR q t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [e, integral_sub (f := fun t : ℝ => (p + q - 1) * (genExpIntR p t * genExpIntR q t))
        (g := fun t : ℝ => Real.exp (-t) * genExpIntR p t + Real.exp (-t) * genExpIntR q t)
        (hprod.const_mul (p + q - 1)) (hLp.add hLq), integral_const_mul,
      integral_add (f := fun t : ℝ => Real.exp (-t) * genExpIntR p t)
        (g := fun t : ℝ => Real.exp (-t) * genExpIntR q t) hLp hLq]
  rw [hsplit] at hF
  simp only [zero_mul, sub_zero] at hF
  rw [eq_div_iff (by linarith)]
  linarith

/-- The real `L(p)` of 8.19.27 is the complex integral. -/
theorem genExpL_ofReal {p : ℝ} :
    ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * genExpIntE (p : ℂ) t =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-t) * genExpIntR p t : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [genExpIntE_ofReal p ht]
  push_cast
  rfl

/-! ### The missing condition in 8.19.25 -/

/-- For `a = 0`, `p = 3`, `b = −½` the integral in 8.19.25 diverges, although `ℜa > −1` and
`ℜ(p + b) > 1`: the condition `ℜb > 0` is needed. -/
theorem dlmf_8_19_25_not_integrable :
    ¬ IntegrableOn (fun t : ℝ => cexp (-((0 : ℂ) * t)) * (t : ℂ) ^ ((-1 / 2 : ℂ) - 1) *
      genExpIntE 3 t) (Ioi 0) := by
  intro h
  have hc := genExpIntR_pos 3 one_pos
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioo 0 1) := by
    have hn0 : IntegrableOn (fun t : ℝ => ‖cexp (-((0 : ℂ) * t)) * (t : ℂ) ^ ((-1 / 2 : ℂ) - 1) *
        genExpIntE 3 t‖) (Ioi 0) := h.norm
    have hn := (hn0.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)).const_mul (1 / genExpIntR 3 1)
    refine hn.mono' ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Real.continuousAt_rpow_const t _ (Or.inl ht.1.ne')).continuousWithinAt) measurableSet_Ioo)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
      have ht0 := ht.1
      have hE : genExpIntE 3 (t : ℂ) = (genExpIntR 3 t : ℂ) := by
        have := genExpIntE_ofReal 3 ht0; simpa using this
      have hge := genExpIntR_ge_one 3 ht0 ht.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _), norm_mul, norm_mul, hE,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (genExpIntR_pos 3 ht0),
        norm_cpow_eq_rpow_re_of_pos ht0, zero_mul, neg_zero, Complex.exp_zero, norm_one, one_mul]
      have hre : ((-1 / 2 : ℂ) - 1).re = -(3 / 2 : ℝ) := by norm_num
      rw [hre]
      have h4 : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
      calc t ^ (-(3 / 2 : ℝ)) = 1 / genExpIntR 3 1 * (t ^ (-(3 / 2 : ℝ)) * genExpIntR 3 1) := by
            field_simp
        _ ≤ 1 / genExpIntR 3 1 * (t ^ (-(3 / 2 : ℝ)) * genExpIntR 3 t) := by gcongr
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h1
  norm_num at h1

end Azurite.DLMF
