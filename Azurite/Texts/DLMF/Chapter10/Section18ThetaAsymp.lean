/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Theta
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# DLMF 10.18.18: `θ_ν` for large argument

`θ_ν′ = 1/((πx/2)M_ν²)`. With 10.18.17, the reciprocal series (`recip_asymp`, coefficients of
the inverse power series `recipCoeffR`) gives `θ_ν′ ∼ ∑ r_k x^{−2k}`. Integrating from `∞`
(`abs_le_of_deriv_tail`) gives `θ_ν(x) = x + C_ν − ∑_{k≥1} r_k x^{1−2k}/(2k−1) + O(…)`, where
`C_ν = lim (θ_ν(x) − x)` (`besselThetaC`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- The coefficients of `1/∑ aₖyᵏ`. -/
noncomputable def recipCoeffR (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (PowerSeries.mk a)⁻¹

theorem recipCoeffR_conv {a : ℕ → ℝ} (ha : a 0 = 1) (s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), a k * recipCoeffR a (s - k) = if s = 0 then 1 else 0 := by
  have h := PowerSeries.mul_inv_cancel (PowerSeries.mk a) (by simp [ha])
  have hc := congrArg (PowerSeries.coeff s) h
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hc
  rw [← hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.mk a) * PowerSeries.coeff j (PowerSeries.mk a)⁻¹)]
  simp [recipCoeffR]

theorem recipCoeffR_zero {a : ℕ → ℝ} (ha : a 0 = 1) : recipCoeffR a 0 = 1 := by
  have := recipCoeffR_conv ha 0
  simpa [ha] using this

/-- **Reciprocal of an asymptotic series in `x^{−2}`.** -/
theorem recip_asymp {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : a 0 = 1) (K : ℕ) {C R : ℝ} (hR : 1 ≤ R)
    (hf : ∀ x, R ≤ x → |f x - ∑ k ∈ Finset.range (K + 1), a k / x ^ (2 * k)| ≤
      C / x ^ (2 * K + 2)) :
    ∃ C' R', 1 ≤ R' ∧ ∀ x, R' ≤ x →
      |1 / f x - ∑ k ∈ Finset.range (K + 1), recipCoeffR a k / x ^ (2 * k)| ≤
        C' / x ^ (2 * K + 2) := by
  set r := recipCoeffR a
  set A := ∑ k ∈ Finset.range (K + 1), |a k|
  set B := ∑ k ∈ Finset.range (K + 1), |r k|
  set Cc := ∑ k ∈ Finset.range (K + 1), ∑ s ∈ Finset.range (K + 1), ‖(a k : ℂ)‖ * ‖(r s : ℂ)‖
  set R' := max R (Real.sqrt (2 * (|C| + A + 1)))
  refine ⟨2 * (Cc + |C| * B), R', hR.trans (le_max_left _ _), fun x hx => ?_⟩
  have hxR : R ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := hR.trans hxR
  have hx0 : 0 < x := by linarith
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  set S := ∑ k ∈ Finset.range (K + 1), a k / x ^ (2 * k)
  set T := ∑ k ∈ Finset.range (K + 1), r k / x ^ (2 * k)
  -- `|S T − 1| ≤ Cc/x^{2K+2}`
  have hST : |S * T - 1| ≤ Cc / x ^ (2 * K + 2) := by
    have hc := norm_cauchy_trunc_sub_le (fun k => (a k : ℂ)) (fun k => (r k : ℂ)) (K + 1) hx2
    have hconv : ∑ s ∈ Finset.range (K + 1),
        (∑ k ∈ Finset.range (s + 1), (a k : ℂ) * (r (s - k) : ℂ)) / ((x ^ 2 : ℝ) : ℂ) ^ s = 1 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_sub, pow_zero, div_one, zero_add, Finset.sum_range_one]
      have : ∀ i ∈ Finset.range K, (∑ k ∈ Finset.range (i + 1 + 1),
          (a k : ℂ) * (r (i + 1 - k) : ℂ)) / ((x ^ 2 : ℝ) : ℂ) ^ (i + 1) = 0 := fun i _ => by
        have h := recipCoeffR_conv ha (i + 1)
        rw [if_neg (by omega)] at h
        have h' : (∑ k ∈ Finset.range (i + 1 + 1), (a k : ℂ) * (r (i + 1 - k) : ℂ)) = 0 := by
          exact_mod_cast h
        rw [h', zero_div]
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, zero_add]
      have h0 : a 0 * r 0 = 1 := by
        have := recipCoeffR_conv ha 0
        simpa using this
      exact_mod_cast h0
    rw [hconv] at hc
    have e1 : (∑ k ∈ Finset.range (K + 1), (a k : ℂ) / ((x ^ 2 : ℝ) : ℂ) ^ k) = (S : ℂ) := by
      simp only [S]; push_cast; refine Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    have e2 : (∑ k ∈ Finset.range (K + 1), (r k : ℂ) / ((x ^ 2 : ℝ) : ℂ) ^ k) = (T : ℂ) := by
      simp only [T]; push_cast; refine Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hc
    refine hc.trans (le_of_eq ?_)
    rw [← pow_mul, show 2 * (K + 1) = 2 * K + 2 by ring]
  -- `|f − S| ≤ |C|/x^{2K+2}` and `f ≥ 1/2`
  have hfS : |f x - S| ≤ |C| / x ^ (2 * K + 2) :=
    (hf x hxR).trans (by gcongr; exact le_abs_self _)
  have hS1 : |S - 1| ≤ A / x ^ 2 := by
    simp only [S, A]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [mul_zero, pow_zero, div_one, ha, add_sub_cancel_right]
    rw [add_div, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
      (le_add_of_nonneg_right (by positivity)))
    rw [abs_div, abs_of_pos (pow_pos hx0 _)]
    gcongr
    omega
  have hT : |T| ≤ B := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [abs_div, abs_of_pos (pow_pos hx0 _)]; exact div_le_self (abs_nonneg _) (one_le_pow₀ hx1))
  have hxs : 2 * (|C| + A + 1) ≤ x ^ 2 := by
    have := (le_max_right R (Real.sqrt (2 * (|C| + A + 1)))).trans hx
    have h0 : 0 ≤ Real.sqrt (2 * (|C| + A + 1)) := Real.sqrt_nonneg _
    have := pow_le_pow_left₀ h0 this 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hf1 : 1 / 2 ≤ f x := by
    have h1 : |C| / x ^ (2 * K + 2) ≤ |C| / x ^ 2 := by
      gcongr <;> first | exact hx1 | omega
    have h2 : (|C| + A) / x ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have := abs_sub_le (f x) S 1
    have : |f x - 1| ≤ 1 / 2 := by
      calc |f x - 1| ≤ |f x - S| + |S - 1| := abs_sub_le _ _ _
        _ ≤ |C| / x ^ 2 + A / x ^ 2 := add_le_add (hfS.trans h1) hS1
        _ = (|C| + A) / x ^ 2 := by ring
        _ ≤ 1 / 2 := h2
    linarith [(abs_le.mp this).1]
  have hfpos : 0 < f x := by linarith
  have e : 1 / f x - T = (1 - S * T - (f x - S) * T) / f x := by field_simp; ring
  rw [e, abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos]
  have hn : |1 - S * T - (f x - S) * T| ≤ Cc / x ^ (2 * K + 2) + |C| / x ^ (2 * K + 2) * B := by
    calc |1 - S * T - (f x - S) * T| ≤ |1 - S * T| + |(f x - S) * T| := abs_sub _ _
      _ ≤ Cc / x ^ (2 * K + 2) + |C| / x ^ (2 * K + 2) * B := by
          rw [abs_sub_comm, abs_mul]
          exact add_le_add hST (mul_le_mul hfS hT (abs_nonneg _) (by positivity))
  have hpos : 0 ≤ Cc / x ^ (2 * K + 2) + |C| / x ^ (2 * K + 2) * B := by positivity
  calc |1 - S * T - (f x - S) * T| ≤ Cc / x ^ (2 * K + 2) + |C| / x ^ (2 * K + 2) * B := hn
    _ ≤ (Cc / x ^ (2 * K + 2) + |C| / x ^ (2 * K + 2) * B) * (2 * f x) := by nlinarith
    _ = 2 * (Cc + |C| * B) / x ^ (2 * K + 2) * f x := by ring

/-! ### `θ_ν′` and the constant `C_ν` -/

/-- `a_k = d_k/4^k`, the coefficients of `(πx/2)M²` in powers of `x^{−2}`. -/
noncomputable def besselThetaA (ν : ℝ) (k : ℕ) : ℝ := besselM2CoeffR ν k / 4 ^ k

theorem besselThetaA_zero (ν : ℝ) : besselThetaA ν 0 = 1 := by
  simp [besselThetaA, besselM2CoeffR]

/-- `θ_ν′(x) = 2/(πxM_ν(x)²)`. -/
noncomputable def besselThetaD (ν x : ℝ) : ℝ := 2 / (π * x * besselM ν x ^ 2)

/-- `θ_ν′ ∼ ∑ r_k x^{−2k}`, `r = 1/(∑ a_k yᵏ)`, all real `ν`. -/
theorem besselThetaD_asymp (ν : ℝ) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
    |besselThetaD ν x - ∑ k ∈ Finset.range (K + 1), recipCoeffR (besselThetaA ν) k / x ^ (2 * k)| ≤
      C / x ^ (2 * K + 2) := by
  obtain ⟨C, R, hR, h⟩ := dlmf_10_18_17 ν (K + 1)
  have hπ := Real.pi_pos
  have hf : ∀ x, R ≤ x → |π / 2 * x * besselM ν x ^ 2 -
      ∑ k ∈ Finset.range (K + 1), besselThetaA ν k / x ^ (2 * k)| ≤ π / 2 * |C| / x ^ (2 * K + 2) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have e : ∑ k ∈ Finset.range (K + 1), besselThetaA ν k / x ^ (2 * k) =
        ∑ k ∈ Finset.range (K + 1), besselM2CoeffR ν k / (2 * x) ^ (2 * k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [besselThetaA, mul_pow, pow_mul, pow_mul]
      norm_num
      field_simp
    rw [e, show π / 2 * x * besselM ν x ^ 2 - ∑ k ∈ Finset.range (K + 1),
        besselM2CoeffR ν k / (2 * x) ^ (2 * k) = π / 2 * x * (besselM ν x ^ 2 - 2 / (π * x) *
          ∑ k ∈ Finset.range (K + 1), besselM2CoeffR ν k / (2 * x) ^ (2 * k)) by field_simp,
      abs_mul, abs_of_pos (by positivity : 0 < π / 2 * x)]
    calc π / 2 * x * |_| ≤ π / 2 * x * (|C| / x ^ (2 * (K + 1) + 1)) := by
          gcongr; exact (h x hx).trans (by gcongr; exact le_abs_self _)
      _ = _ := by rw [show 2 * (K + 1) + 1 = 2 * K + 2 + 1 by ring, pow_succ]; field_simp
  obtain ⟨C', R', hR', h'⟩ := recip_asymp (besselThetaA_zero ν) K hR hf
  refine ⟨C', R', hR', fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hM := (besselM_pos ν hx0).ne'
  rw [show besselThetaD ν x = 1 / (π / 2 * x * besselM ν x ^ 2) by
    simp only [besselThetaD]; field_simp]
  exact h' x hx

theorem continuousOn_besselThetaD (ν : ℝ) : ContinuousOn (besselThetaD ν) (Ioi 0) := by
  refine continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul
    ((continuousOn_besselM ν).pow 2)) fun x hx => ?_
  have := besselM_pos ν hx
  have hx' : (0 : ℝ) < x := hx
  positivity

theorem integrableOn_besselThetaD_sub (ν : ℝ) :
    IntegrableOn (fun t => besselThetaD ν t - 1) (Ioi 1) := by
  obtain ⟨C, R, hR, h⟩ := besselThetaD_asymp ν 0
  have hc : ContinuousOn (fun t => besselThetaD ν t - 1) (Ioi 0) :=
    (continuousOn_besselThetaD ν).sub continuousOn_const
  have h1 : IntegrableOn (fun t => besselThetaD ν t - 1) (Ioc 1 R) :=
    ((hc.mono fun t (ht : t ∈ Icc 1 R) => show t ∈ Ioi 0 from
      lt_of_lt_of_le one_pos ht.1).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => besselThetaD ν t - 1) (Ioi R) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num)
      (by linarith : (0 : ℝ) < R)).const_mul |C|).mono'
      ((hc.mono fun t (ht : t ∈ Ioi R) => show t ∈ Ioi 0 from
        lt_of_lt_of_le (by linarith) (le_of_lt ht)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : R < t) => ?_)
    have ht0 : 0 < t := by linarith
    have hb := h t ht.le
    simp only [zero_add, Finset.sum_range_one, mul_zero, pow_zero, div_one,
      recipCoeffR_zero (besselThetaA_zero ν)] at hb
    rw [Real.norm_eq_abs, Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    refine hb.trans ?_
    gcongr
    exact le_abs_self _
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact h1.union h2

/-- `C_ν = θ_ν(1) − 1 + ∫_1^∞ (θ_ν′ − 1)`, the limit of `θ_ν(x) − x`. -/
noncomputable def besselThetaC (ν : ℝ) : ℝ :=
  besselTheta ν 1 - 1 + ∫ t in Ioi 1, (besselThetaD ν t - 1)

theorem besselTheta_sub_eq {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 1 ≤ x) :
    besselTheta ν x - x = besselTheta ν 1 - 1 + ∫ t in (1 : ℝ)..x, (besselThetaD ν t - 1) := by
  have hd : ∀ t ∈ uIcc 1 x, HasDerivAt (fun t => besselTheta ν t - t) (besselThetaD ν t - 1) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact (hasDerivAt_besselTheta hν (by linarith [ht.1])).sub (hasDerivAt_id t)
  have hi : IntervalIntegrable (fun t => besselThetaD ν t - 1) volume 1 x :=
    ((continuousOn_besselThetaD ν).sub continuousOn_const |>.mono fun t ht => by
      rw [uIcc_of_le hx] at ht; exact lt_of_lt_of_le one_pos ht.1).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

theorem tendsto_besselTheta_sub {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x => besselTheta ν x - x) atTop (𝓝 (besselThetaC ν)) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_besselThetaD_sub ν)
    tendsto_id).const_add (besselTheta ν 1 - 1)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact (besselTheta_sub_eq hν hx).symm

/-- `θ_ν(x) = x + C_ν − ∑_{k<K} r_{k+1}/((2k+1)x^{2k+1}) + O(x^{−2K−1})`. -/
theorem besselTheta_expansion {ν : ℝ} (hν : 0 ≤ ν) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ x →
    |besselTheta ν x - x - besselThetaC ν + ∑ k ∈ Finset.range K,
      recipCoeffR (besselThetaA ν) (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1))| ≤
        C / x ^ (2 * K + 1) := by
  obtain ⟨C, R, hR, h⟩ := besselThetaD_asymp ν K
  set r := recipCoeffR (besselThetaA ν)
  set hf : ℝ → ℝ := fun x => besselTheta ν x - x - besselThetaC ν +
    ∑ k ∈ Finset.range K, r (k + 1) / (2 * k + 1) * (x ^ (2 * k + 1))⁻¹
  have hd : ∀ t, R ≤ t → HasDerivAt hf
      (besselThetaD ν t - ∑ k ∈ Finset.range (K + 1), r k / t ^ (2 * k)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h1 := ((hasDerivAt_besselTheta hν ht0).sub (hasDerivAt_id t)).sub_const (besselThetaC ν)
    have h2 := HasDerivAt.fun_sum (u := Finset.range K) (x := t)
      (A := fun k y => r (k + 1) / (2 * k + 1) * (y ^ (2 * k + 1))⁻¹)
      (fun k _ => ((hasDerivAt_pow (2 * k + 1) t).inv (pow_ne_zero _ ht0.ne')).const_mul _)
    convert h1.add h2 using 1
    · funext y; simp only [hf, Pi.sub_apply, id, Pi.add_apply]
    have hr0 : r 0 = 1 := recipCoeffR_zero (besselThetaA_zero ν)
    rw [Finset.sum_range_succ', hr0]
    simp only [besselThetaD, id, mul_zero, pow_zero, div_one]
    have hT : ∑ i ∈ Finset.range K, r (i + 1) / (2 * (i : ℝ) + 1) *
        (-(((2 * i + 1 : ℕ) : ℝ) * t ^ (2 * i + 1 - 1)) / (t ^ (2 * i + 1)) ^ 2) =
        -∑ k ∈ Finset.range K, r (k + 1) / t ^ (2 * (k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      rw [show 2 * k + 1 - 1 = 2 * k by omega]
      push_cast
      field_simp
      ring
    rw [hT]
    ring
  have hlim : Tendsto hf atTop (𝓝 0) := by
    have h1 := (tendsto_besselTheta_sub hν).sub_const (besselThetaC ν)
    rw [sub_self] at h1
    have h2 : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range K, r (k + 1) / (2 * k + 1) *
        (x ^ (2 * k + 1))⁻¹) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range K) (fun k _ =>
        ((tendsto_pow_atTop (show 2 * k + 1 ≠ 0 by omega)).inv_tendsto_atTop).const_mul
          (r (k + 1) / (2 * k + 1)))
      simpa using this
    simpa using h1.add h2
  have hb : ∀ t, R ≤ t → |besselThetaD ν t - ∑ k ∈ Finset.range (K + 1), r k / t ^ (2 * k)| ≤
      |C| / t ^ (2 * K + 2) := fun t ht => (h t ht).trans
        (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _))
  have htail := abs_le_of_deriv_tail (m := 2 * K) (by linarith : (0 : ℝ) < R) hd hb hlim
  refine ⟨|C| / (2 * K + 1), R, hR, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have e : besselTheta ν x - x - besselThetaC ν + ∑ k ∈ Finset.range K,
      r (k + 1) / ((2 * k + 1) * x ^ (2 * k + 1)) = hf x := by
    simp only [hf]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  rw [e]
  refine (htail x hx).trans (le_of_eq ?_)
  push_cast
  field_simp

/-- `e^{i(C_ν + νπ/2 + π/4)} = 1`: `C_ν ≡ −(ν/2 + 1/4)π (mod 2π)`. -/
theorem besselThetaC_mod {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ k : ℤ, besselThetaC ν + ν * π / 2 + π / 4 = 2 * π * k := by
  obtain ⟨C1, R1, hR1, h1⟩ := hankNorm1_real_expansion ν 1
  have hπ := Real.pi_pos
  -- `N1 → 1`
  have hN : Tendsto (fun x : ℝ => hankNorm1 ν x) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ ((tendsto_const_nhds (x := C1)).div_atTop tendsto_id))
    filter_upwards [eventually_ge_atTop R1] with x hx
    have := h1 x hx
    simpa [hankelA_zero] using this
  -- `N1 = |N1| e^{i(θ − ω)}`
  have hrep : ∀ x : ℝ, 0 < x → hankNorm1 ν x =
      (‖hankNorm1 ν x‖ : ℂ) * cexp (((besselTheta ν x - x + ν * π / 2 + π / 4 : ℝ) : ℂ) * I) := by
    intro x hx
    have hH := (dlmf_10_18_1 hν hx).symm
    have hn := norm_hankNorm1_sq ν hx
    have hs : ‖hankNorm1 ν x‖ = Real.sqrt (π / 2 * x) * besselM ν x := by
      rw [← Real.sqrt_sq (norm_nonneg _), hn, Real.sqrt_mul' _ (sq_nonneg _),
        Real.sqrt_sq (besselM_pos ν hx).le]
    rw [hs, hankNorm1, hH]
    have hsx : (x : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; norm_num
    rw [hsx, Real.sqrt_mul' _ hx.le, show Real.sqrt (π / 2) = √(π / 2) from rfl]
    have e : -(I * hankelOmega (ν : ℂ) (x : ℂ)) + (besselTheta ν x : ℂ) * I =
        (((besselTheta ν x - x + ν * π / 2 + π / 4 : ℝ) : ℂ) * I) := by
      simp only [hankelOmega]; push_cast; ring
    push_cast at e ⊢
    rw [← e, Complex.exp_add]
    ring
  -- the direction tends to `1`
  have hdir : Tendsto (fun x : ℝ => cexp (((besselTheta ν x - x + ν * π / 2 + π / 4 : ℝ) : ℂ) * I))
      atTop (𝓝 1) := by
    have hn0 := (continuous_norm.tendsto _).comp hN
    have hn : Tendsto (fun x : ℝ => ‖hankNorm1 ν x‖) atTop (𝓝 1) := by
      simpa [Function.comp_def] using hn0
    have hdiv := hN.div (Complex.continuous_ofReal.tendsto _ |>.comp hn) (by simp)
    simp only [Function.comp_def, norm_one, Complex.ofReal_one, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hn.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      |>.mono fun _ h => h)] with x hx hpos
    have hne : (‖hankNorm1 ν x‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [Pi.div_apply]
    rw [div_eq_iff hne, mul_comm]
    exact hrep x hx
  have hlim : Tendsto (fun x : ℝ => cexp (((besselTheta ν x - x + ν * π / 2 + π / 4 : ℝ) : ℂ) * I))
      atTop (𝓝 (cexp (((besselThetaC ν + ν * π / 2 + π / 4 : ℝ) : ℂ) * I))) := by
    have := ((tendsto_besselTheta_sub hν).add_const (ν * π / 2)).add_const (π / 4)
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto
      _).comp this
  have heq := tendsto_nhds_unique hlim hdir
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

end Azurite.DLMF
