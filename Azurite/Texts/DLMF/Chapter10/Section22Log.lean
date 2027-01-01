/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22MellinY
public import Azurite.Texts.DLMF.Chapter10.Section8

@[expose] public section

/-!
# DLMF §10.22(iii): `∫_x^∞ J₀(t)dt/t` and `∫_x^∞ Y₀(t)dt/t`

Both follow from the Mellin transforms 10.22.43 and 10.22.44 at `μ = s − 1`, `ν = 0`, as
`s → 0+`. On `(0, x)` the singular parts `1` of `J₀` and `(2/π)(ln(½t) + γ)` of `Y₀` are integrated
exactly; they cancel the poles of the Mellin transforms at `s = 0`, up to a first-order (`J₀`) and
a second-order (`Y₀`, `tendsto_div_sq_of_hasDerivAt`) Taylor coefficient. **10.22.39** (first equality; the second is
`integral_one_sub_besselJ_zero_div`) and **10.22.40**.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Tools -/

/-- If `h(0) = h′(0) = 0` and `h″(0) = L` then `h(s)/s² → ½L` as `s → 0+`. -/
theorem tendsto_div_sq_of_hasDerivAt {h h' : ℝ → ℂ} {L : ℂ} (hd : ∀ s : ℝ, 0 ≤ s → s < 1 → HasDerivAt h (h' s) s)
    (h0 : h 0 = 0) (h1 : h' 0 = 0) (h2 : HasDerivAt h' L 0) :
    Tendsto (fun s : ℝ => h s / (s : ℂ) ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlo := (hasDerivAt_iff_isLittleO.1 h2).def (half_pos hε)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨min r 1, lt_min hr one_pos, fun {s} hs hsd => ?_⟩
  have hs0 : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0, lt_min_iff] at hsd
  set g : ℝ → ℂ := fun u => h u - L / 2 * (u : ℂ) ^ 2 with hg
  have hgd : ∀ u ∈ Icc 0 s, HasDerivWithinAt g (h' u - L * u) (Icc 0 s) u := fun u hu => by
    have e : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (u : ℂ)) u := by
      simpa using (hasDerivAt_pow 2 (u : ℂ)).comp_ofReal
    exact (((hd u hu.1 (hu.2.trans_lt hsd.2)).sub (e.const_mul (L / 2))).congr_deriv
      (by ring)).hasDerivWithinAt
  have hb : ∀ u ∈ Ico 0 s, ‖h' u - L * u‖ ≤ ε / 2 * s := fun u hu => by
    have := hr' (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans hsd.1)
    simp only [h1, sub_zero, real_smul, Real.norm_eq_abs, abs_of_nonneg hu.1] at this
    rw [mul_comm L]
    exact this.trans (mul_le_mul_of_nonneg_left hu.2.le (half_pos hε).le)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hgd hb s ⟨hs0.le, le_rfl⟩
  simp only [hg, h0, ofReal_zero, sub_zero] at this
  norm_num at this
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  rw [dist_eq_norm, show h s / (s : ℂ) ^ 2 - L / 2 = (h s - L / 2 * (s : ℂ) ^ 2) / (s : ℂ) ^ 2 by
    field_simp, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hs0.le,
    div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hs0 hs0, mul_pos hε (mul_pos hs0 hs0)]

/-- `∫_S t^{s−1}f → ∫_S t^{−1}f` as `s → 0+`. -/
theorem tendsto_integral_cpow_sub_one {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    {f : ℝ → ℂ} (hf : ContinuousOn f S)
    (h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) * f t) S)
    (h2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(3 / 4) : ℂ) * f t) S) :
    Tendsto (fun s : ℝ => ∫ t in S, (t : ℂ) ^ ((s : ℂ) - 1) * f t) (𝓝[>] 0)
      (𝓝 (∫ t in S, (t : ℂ) ^ (-1 : ℂ) * f t)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖(t : ℂ) ^ (-1 : ℂ) * f t‖ + ‖(t : ℂ) ^ (-(3 / 4) : ℂ) * f t‖)
    (Eventually.of_forall fun s => ContinuousOn.aestronglyMeasurable (fun t ht =>
      ((hasDerivAt_cpow_ofReal _ (hS0 ht)).continuousAt.continuousWithinAt).mul (hf t ht)) hS)
    ?_ (h1.norm.add h2.norm) ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    filter_upwards [ae_restrict_mem hS] with t ht
    have ht0 : 0 < t := hS0 ht
    rw [norm_mul, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, norm_cpow_ofReal_pos ht0,
      norm_cpow_ofReal_pos ht0, ← add_mul]
    gcongr
    have e1 : ((s : ℂ) - 1).re = s - 1 := by simp
    have e2 : (-1 : ℂ).re = -1 := by simp
    have e3 : (-(3 / 4) : ℂ).re = -(3 / 4) := by
      rw [show (-(3 / 4) : ℂ) = ((-(3 / 4) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [e1, e2, e3]
    have p1 := Real.rpow_nonneg ht0.le (-1)
    have p2 := Real.rpow_nonneg ht0.le (-(3 / 4))
    rcases le_total t 1 with h | h
    · linarith [Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith [hs.1] : (-1 : ℝ) ≤ s - 1)]
    · linarith [Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.2] : s - 1 ≤ -(3 / 4))]
  · filter_upwards [ae_restrict_mem hS] with t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt (hS0 ht))
    have hc : Continuous fun s : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) :=
      (continuous_ofReal.sub continuous_const).const_cpow (Or.inl ht0)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [ofReal_zero, zero_sub] at this
    exact this.mul_const _

theorem hasDerivAt_Gamma_one_add_half {s : ℂ} (hs : 0 ≤ s.re) :
    HasDerivAt (fun s : ℂ => Gamma (1 + s / 2))
      (1 / 2 * digamma (1 + s / 2) * Gamma (1 + s / 2)) s := by
  have hre : 0 < (1 + s / 2).re := by
    rw [show 1 + s / 2 = 1 + ((1 / 2 : ℝ) : ℂ) * s by push_cast; ring, add_re, re_ofReal_mul,
      one_re]; positivity
  have hG := (differentiableAt_Gamma (1 + s / 2) fun (m : ℕ) (e : 1 + s / 2 = -(m : ℂ)) => by
    have := congrArg re e
    rw [neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).hasDerivAt
  have hl : HasDerivAt (fun s : ℂ => 1 + s / 2) (1 / 2) s :=
    ((hasDerivAt_id s).div_const 2).const_add 1
  refine (hG.comp s hl).congr_deriv ?_
  rw [digamma_def, logDeriv_apply]
  rw [mul_assoc (1 / 2 : ℂ), div_mul_cancel₀ _ (Gamma_ne_zero_of_re_pos hre)]; ring

theorem hasDerivAt_two_cpow (s : ℂ) :
    HasDerivAt (fun s : ℂ => (2 : ℂ) ^ s) ((2 : ℂ) ^ s * Complex.log 2) s := by
  simpa using (hasDerivAt_id s).const_cpow (c := 2) (Or.inl two_ne_zero)

theorem hasDerivAt_ofReal_const_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun s : ℂ => (x : ℂ) ^ s) ((x : ℂ) ^ s * Complex.log x) s := by
  simpa using (hasDerivAt_id s).const_cpow (c := (x : ℂ)) (Or.inl (ofReal_ne_zero.2 hx.ne'))

theorem log_half_mul_ofReal {t : ℝ} (ht : 0 < t) :
    Complex.log (1 / 2 * (t : ℂ)) = Complex.log t - Complex.log 2 := by
  rw [show (1 / 2 : ℂ) * t = ((t / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity),
    Real.log_div ht.ne' two_ne_zero, ← ofReal_log ht.le,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_log two_pos.le]
  push_cast; rfl

/-! ### DLMF 10.22.39 -/

theorem integral_Ioc_cpow_sub_one {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) = (x : ℂ) ^ (s : ℂ) / s := by
  rw [← intervalIntegral.integral_of_le hx.le, integral_cpow (Or.inl (by simp; linarith))]
  rw [sub_add_cancel, ofReal_zero, zero_cpow (ofReal_ne_zero.2 hs.ne'), sub_zero]

theorem integrableOn_Ioc_cpow_sub_one_ofReal {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1)) (Ioc 0 x) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
    (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))

/-- `∫_x^∞ t^{s−1}J₀` in terms of the Mellin transform. -/
theorem integral_Ioi_cpow_mul_besselJ_zero {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs2 : s < 1 / 2) :
    ∫ t in Ioi x, (t : ℂ) ^ ((s : ℂ) - 1) * besselJ 0 t =
      ((2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) / Gamma (1 - s / 2) - (x : ℂ) ^ (s : ℂ)) / s +
        ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * (1 - besselJ 0 t) := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have c1 : -1 < ((s : ℂ) - 1 + 0).re := by simp; linarith
  have c2 : ((s : ℂ) - 1).re < -(1 / 2) := by simp; linarith
  have hi := integrableOn_cpow_mul_besselJ c1 c2
  have hM := integral_cpow_mul_besselJ_strip c1 c2
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x)) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hx.le))
  rw [Ioc_union_Ioi_eq_Ioi hx.le, hM] at hsplit
  have hhead : ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * besselJ 0 t = (x : ℂ) ^ (s : ℂ) / s -
      ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * (1 - besselJ 0 t) := by
    rw [← integral_Ioc_cpow_sub_one hx hs, ← integral_sub (integrableOn_Ioc_cpow_sub_one_ofReal hx hs)
      (integrableOn_cpow_mul_one_sub_besselJ_zero (by simp; linarith) x)]
    congr 1; funext t; ring
  rw [hhead] at hsplit
  have hG := Complex.Gamma_add_one (s / 2 : ℂ) (div_ne_zero hsc two_ne_zero)
  have hval : (2 : ℂ) ^ ((s : ℂ) - 1) * Gamma ((0 + ((s : ℂ) - 1) + 1) / 2) /
      Gamma ((0 - ((s : ℂ) - 1) + 1) / 2) =
      (2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) / Gamma (1 - s / 2) / s := by
    rw [show (0 + ((s : ℂ) - 1) + 1) / 2 = s / 2 by ring,
      show (0 - ((s : ℂ) - 1) + 1) / 2 = 1 - s / 2 by ring, show 1 + (s : ℂ) / 2 = s / 2 + 1 by ring,
      hG, cpow_sub _ _ two_ne_zero, cpow_one]
    field_simp
  rw [hval] at hsplit
  linear_combination -hsplit

/-- `(2^sΓ(1 + ½s)/Γ(1 − ½s) − x^s)/s → ln 2 − γ − ln x`. -/
theorem tendsto_mellinJ_pole {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℝ => ((2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) / Gamma (1 - s / 2) -
      (x : ℂ) ^ (s : ℂ)) / s) (𝓝[>] 0)
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ) - Complex.log (1 / 2 * x))) := by
  have g1 := hasDerivAt_Gamma_one_add_half (s := 0) le_rfl
  have g2 : HasDerivAt (fun s : ℂ => Gamma (1 - s / 2)) (-(1 / 2 * digamma 1 * Gamma 1)) 0 := by
    have h := hasDerivAt_Gamma_one_add_half (s := -(0 : ℂ)) (by simp)
    have h' := h.scomp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    simp only [neg_zero, zero_div, add_zero] at h'
    refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv (by simp)
    simp only [Function.comp]; congr 1; ring
  have hd := ((((hasDerivAt_two_cpow 0).mul g1).div g2 (by simp)).sub
    (hasDerivAt_ofReal_const_cpow hx 0)).comp_ofReal (z := (0 : ℝ))
  have hsl := hd.tendsto_slope_zero_right
  have hψ : digamma 1 = -(Real.eulerMascheroniConstant : ℂ) := digamma_one
  convert hsl using 1
  · funext s
    simp only [Pi.sub_apply, zero_add, ofReal_zero, cpow_zero, zero_div, add_zero, sub_zero, Gamma_one, mul_one,
      div_one, sub_self, real_smul, ofReal_inv, Pi.mul_apply, Pi.div_apply]
    rw [div_eq_inv_mul]
  · congr 1
    simp only [Pi.mul_apply, zero_div, add_zero, sub_zero, cpow_zero, Gamma_one, hψ]
    rw [log_half_mul_ofReal hx]
    ring

/-- `t^{−1}J₀` on `(x, ∞)`. -/
theorem integrableOn_Ioi_cpow_mul_besselJ {μ : ℂ} (ν : ℂ) (hμ : μ.re < -(1 / 2)) {x : ℝ}
    (hx : 0 < x) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * besselJ ν t) (Ioi x) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow ν
  exact integrableOn_Ioi_cpow_mul_of_decay (fun t ht =>
    (continuousAt_besselJ_ofReal ν ht).continuousWithinAt) hK0 hK hμ hx

theorem integrableOn_Ioi_cpow_mul_besselY {μ : ℂ} (ν : ℂ) (hμ : μ.re < -(1 / 2)) {x : ℝ}
    (hx : 0 < x) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) (Ioi x) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_rpow ν
  exact integrableOn_Ioi_cpow_mul_of_decay (fun t ht =>
    (continuousAt_besselY_ofReal ν ht).continuousWithinAt) hK0 hK hμ hx

theorem re_neg_three_quarters : (-(3 / 4) : ℂ).re = -(3 / 4) := by
  rw [show (-(3 / 4) : ℂ) = ((-(3 / 4) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]

/-- **DLMF 10.22.39**: for `x > 0`,
`∫_x^∞ J₀(t)/t dt + γ + ln(½x) = ∫₀^x (1 − J₀(t))/t dt = ∑_{k≥1} (−1)^{k−1}(½x)^{2k}/(2k(k!)²)`. -/
theorem dlmf_10_22_39 {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi x, besselJ 0 (t : ℂ) / t) + Real.eulerMascheroniConstant +
        (Real.log (1 / 2 * x) : ℝ) = ∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t ∧
      HasSum (fun k : ℕ => (-1 : ℂ) ^ k * (1 / 2 * x) ^ (2 * (k + 1)) /
        (2 * (k + 1) * ((k + 1)! : ℂ) ^ 2)) (∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t) := by
  constructor
  · have l1 := tendsto_integral_cpow_sub_one measurableSet_Ioi (Ioi_subset_Ioi hx.le)
      (f := fun t : ℝ => besselJ 0 t)
      (fun t ht => (continuousAt_besselJ_ofReal 0 (hx.trans ht)).continuousWithinAt)
      (integrableOn_Ioi_cpow_mul_besselJ 0 (by simp; norm_num) hx)
      (integrableOn_Ioi_cpow_mul_besselJ 0 (by rw [re_neg_three_quarters]; norm_num) hx)
    have l2 := tendsto_integral_cpow_sub_one measurableSet_Ioc (fun t ht => ht.1 : Ioc 0 x ⊆ Ioi 0)
      (f := fun t : ℝ => 1 - besselJ 0 t)
      (fun t ht => (continuousAt_const.sub
        (continuousAt_besselJ_ofReal 0 ht.1)).continuousWithinAt)
      (integrableOn_cpow_mul_one_sub_besselJ_zero (by simp) x)
      (integrableOn_cpow_mul_one_sub_besselJ_zero (by rw [re_neg_three_quarters]; norm_num) x)
    have l3 := (tendsto_mellinJ_pole hx).add l2
    have heq := tendsto_nhds_unique l1 (l3.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact (integral_Ioi_cpow_mul_besselJ_zero hx hs.1 hs.2).symm))
    have e1 : ∫ t in Ioi x, besselJ 0 (t : ℂ) / t =
        ∫ t in Ioi x, (t : ℂ) ^ (-1 : ℂ) * besselJ 0 t := by
      congr 1; funext t; rw [cpow_neg_one]; ring
    have e2 : ∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t =
        ∫ t in Ioc 0 x, (t : ℂ) ^ (-1 : ℂ) * (1 - besselJ 0 t) := by
      rw [intervalIntegral.integral_of_le hx.le]
      congr 1; funext t; rw [cpow_neg_one]; ring
    have e3 : ((Real.log (1 / 2 * x) : ℝ) : ℂ) = Complex.log (1 / 2 * x) := by
      rw [ofReal_log (by positivity)]; push_cast; rfl
    rw [e1, e2, heq, e3]; ring
  · rw [integral_one_sub_besselJ_zero_div hx.le, qser]
    have h := (oneSubJ0Coeff_entire.summable (1 / 4 * (x : ℂ) ^ 2)).hasSum
    have h' := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.sum_range_one] at h'
    rw [show oneSubJ0Coeff 0 = 0 by simp [oneSubJ0Coeff], zero_mul, sub_zero] at h'
    refine h'.congr_fun fun k => ?_
    rw [oneSubJ0Coeff, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_mul,
      show (1 / 2 * (x : ℂ)) ^ 2 = 1 / 4 * (x : ℂ) ^ 2 by ring]
    push_cast; ring

/-! ### The regular part of `Y₀` -/

/-- `b_k = −(−1)^k(ψ(k + 1) + 1/(2k))/(2k(k!)²)`, `b₀ = 0`. -/
noncomputable def mellinY0Coeff (k : ℕ) : ℂ :=
  if k = 0 then 0 else -((-1) ^ k * (digamma (k + 1) + 1 / (2 * k)) / (2 * k * (k ! : ℂ) ^ 2))

theorem norm_mellinY0Coeff_le (k : ℕ) : ‖mellinY0Coeff k‖ ≤ 2 / k ! := by
  unfold mellinY0Coeff
  split_ifs with h
  · rw [norm_zero]; positivity
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have hf : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    have h1 := digamma_succ_sub_one k
    have h2 : digamma ((k : ℂ) + 1) = harmonicC k - Real.eulerMascheroniConstant := by
      have : digamma 1 = -(Real.eulerMascheroniConstant : ℂ) := digamma_one
      rw [← h1, this]; ring
    have hγ : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
      linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    have h3 : ‖digamma ((k : ℂ) + 1) + 1 / (2 * k)‖ ≤ 3 * k := by
      rw [h2]
      have h4 : ‖(1 : ℂ) / (2 * k)‖ ≤ 1 := by
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_one, show ‖(2 : ℂ)‖ = 2 by simp,
          div_le_one (by positivity)]
        linarith
      have := norm_add_le (harmonicC k - Real.eulerMascheroniConstant) (1 / (2 * (k : ℂ)))
      have := norm_sub_le (harmonicC k) (Real.eulerMascheroniConstant : ℂ)
      linarith [norm_harmonicC_le k]
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
      norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ k !),
      mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ k * k !)]

theorem mellinY0Coeff_entire : IsEntireCoeff mellinY0Coeff := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((Real.summable_pow_div_factorial R).mul_left 2)
  calc ‖mellinY0Coeff n‖ * R ^ n ≤ 2 / n ! * R ^ n :=
        mul_le_mul_of_nonneg_right (norm_mellinY0Coeff_le n) (by positivity)
    _ = 2 * (R ^ n / n !) := by ring

/-- `uF′(u) = ∑ ka_ku^k`. -/
theorem hasSum_nat_mul_coeff_mul_pow {a : ℕ → ℂ} (ha : IsEntireCoeff a) (u : ℂ) :
    HasSum (fun k : ℕ => (k : ℂ) * a k * u ^ k) (u * pseries (pshift a) u) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((ha.shift.summable u).hasSum.mul_left u).congr_fun fun k => ?_
  rw [pshift, pow_succ]; push_cast; ring

/-- `t(d/dt)B(¼t²) − A(¼t²) = ∑ (−1)^{k+1}H_k(¼t²)^k/(k!)² + γ(J₀(t) − 1)`. -/
theorem mellinY0_identity (t : ℂ) :
    t * qser1 mellinY0Coeff t - qser oneSubJ0Coeff t =
      (∑' k : ℕ, (-1) ^ (k + 1) * (harmonic k : ℂ) * (1 / 4 * t ^ 2) ^ k / (k ! : ℂ) ^ 2) +
        Real.eulerMascheroniConstant * (besselJ 0 t - 1) := by
  set u := 1 / 4 * t ^ 2 with hu
  have h1 := (hasSum_nat_mul_coeff_mul_pow mellinY0Coeff_entire u).mul_left 2
  have h2 := (oneSubJ0Coeff_entire.summable u).hasSum
  have h3 : HasSum (fun k : ℕ => (-1 : ℂ) ^ k * u ^ k / (k ! : ℂ) ^ 2) (besselJ 0 t) := by
    have := ((besselC_entire 0).summable u).hasSum
    have e : besselJ 0 t = ∑' k, besselC 0 k * u ^ k := by
      rw [besselJ_eq_mul_besselE, cpow_zero, one_mul, besselE]
    rw [e]
    refine this.congr_fun fun k => ?_
    rw [besselC, zero_add, Complex.Gamma_nat_eq_factorial]; ring
  have h4 := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  have h5 := (h1.sub h2).sub ((h3.sub h4).mul_left (Real.eulerMascheroniConstant : ℂ))
  have h6 : (fun k : ℕ => (-1 : ℂ) ^ (k + 1) * (harmonic k : ℂ) * u ^ k / (k ! : ℂ) ^ 2) =
      fun k : ℕ => 2 * ((k : ℂ) * mellinY0Coeff k * u ^ k) - oneSubJ0Coeff k * u ^ k -
        Real.eulerMascheroniConstant * ((-1 : ℂ) ^ k * u ^ k / (k ! : ℂ) ^ 2 -
          if k = 0 then 1 else 0) := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp [mellinY0Coeff, oneSubJ0Coeff]
    · have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hs : (-1 : ℂ) ^ k = -(-1) ^ (k - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]; ring
      simp only [mellinY0Coeff, oneSubJ0Coeff, hk, ↓reduceIte]
      rw [digamma_nat_add_one k, pow_succ, hs]
      field_simp
      ring
  rw [h6, h5.tsum_eq, qser1, qser, ← hu]
  rw [show t * (pseries (pshift mellinY0Coeff) u * (1 / 2 * t)) =
    2 * (u * pseries (pshift mellinY0Coeff) u) by rw [hu]; ring]
  simp only [pseries]
  ring

/-- The antiderivative `(2/π)(B(¼t²) − ln(½t)A(¼t²))` of `(Y₀(t) − (2/π)(ln(½t) + γ))/t`. -/
noncomputable def mellinY0W (t : ℝ) : ℂ :=
  2 / π * (qser mellinY0Coeff t - Complex.log (1 / 2 * t) * qser oneSubJ0Coeff t)

/-- The regular part `Y₀(t) − (2/π)(ln(½t) + γ)` of `Y₀`. -/
noncomputable def besselY0Reg (t : ℝ) : ℂ :=
  besselY 0 t - 2 / π * (Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant)

theorem hasDerivAt_clog_half {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => Complex.log (1 / 2 * t)) (1 / (t : ℂ)) t := by
  have h1 : HasDerivAt (fun z : ℂ => 1 / 2 * z) (1 / 2) (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul (1 / 2 : ℂ)
  have hs : 1 / 2 * (t : ℂ) ∈ slitPlane := by
    rw [show (1 / 2 : ℂ) * t = ((1 / 2 * t : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  refine ((h1.clog hs).comp_ofReal).congr_deriv ?_
  have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  field_simp

/-- `Y₀(t) − (2/π)(ln(½t) + γ)` through entire series. -/
theorem besselY0Reg_eq {t : ℝ} (ht : 0 < t) :
    besselY0Reg t = 2 / π * (t * qser1 mellinY0Coeff t - qser oneSubJ0Coeff t -
      Complex.log (1 / 2 * t) * (1 - besselJ 0 t)) := by
  rw [mellinY0_identity, besselY0Reg, dlmf_10_8_2 (ofReal_ne_zero.2 ht.ne')]
  ring

theorem hasDerivAt_mellinY0W {t : ℝ} (ht : 0 < t) :
    HasDerivAt mellinY0W ((t : ℂ) ^ (-1 : ℂ) * besselY0Reg t) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hB := (mellinY0Coeff_entire.hasDerivAt_qser (t : ℂ)).comp_ofReal
  have hA := (oneSubJ0Coeff_entire.hasDerivAt_qser (t : ℂ)).comp_ofReal
  have hm : HasDerivAt (fun t : ℝ => Complex.log (1 / 2 * t) * qser oneSubJ0Coeff t)
      (1 / (t : ℂ) * qser oneSubJ0Coeff t + Complex.log (1 / 2 * t) * qser1 oneSubJ0Coeff t) t :=
    (hasDerivAt_clog_half ht).mul hA
  refine ((hB.sub hm).const_mul (2 / π : ℂ)).congr_deriv ?_
  rw [qser1_oneSubJ0Coeff h0, cpow_neg_one, besselY0Reg_eq ht]
  field_simp
  ring

theorem continuous_pseries {a : ℕ → ℂ} (ha : IsEntireCoeff a) : Continuous (pseries a) :=
  continuous_iff_continuousAt.2 fun u => (ha.hasDerivAt u).continuousAt

theorem qser_oneSubJ0Coeff_eq (t : ℝ) : qser oneSubJ0Coeff (t : ℂ) =
    t * (t / 4 * pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * (t : ℂ) ^ 2)) := by
  rw [qser, pseries_eq_zero_add _ oneSubJ0Coeff_entire]
  simp only [oneSubJ0Coeff, ↓reduceIte]
  ring

theorem oneSubJ0Coeff_succ_entire : IsEntireCoeff fun k => oneSubJ0Coeff (k + 1) := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial R)
  have h1 := norm_oneSubJ0Coeff_le (k + 1)
  have h2 : (1 : ℝ) / (k + 1)! ≤ 1 / k ! := by
    have : (k ! : ℝ) ≤ (k + 1)! := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    gcongr
  calc _ ≤ 1 / (k ! : ℝ) * R ^ k := by gcongr; exact h1.trans h2
    _ = _ := by ring

theorem clog_half_eq {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * Complex.log (1 / 2 * t) = ((2 * (t / 2 * Real.log (t / 2)) : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) * t = ((t / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity)]
  push_cast; ring

/-- `‖Y₀(t) − (2/π)(ln(½t) + γ)‖ ≤ Ct` on `(0, x]`. -/
theorem exists_norm_besselY0Reg_le (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioc (0 : ℝ) x, ‖besselY0Reg t‖ ≤ C * t := by
  set Z : ℝ → ℂ := fun t => 2 / π * (qser1 mellinY0Coeff t -
    t / 4 * pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * (t : ℂ) ^ 2) -
    ((2 * (t / 2 * Real.log (t / 2)) : ℝ) : ℂ) *
      (1 / 2 * pseries (pshift oneSubJ0Coeff) (1 / 4 * (t : ℂ) ^ 2))) with hZ
  have hlog : Continuous fun t : ℝ => ((2 * (t / 2 * Real.log (t / 2)) : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_mul_log.comp (continuous_id.div_const 2)))
  have hc : Continuous Z := by
    have c1 := (continuous_pseries mellinY0Coeff_entire.shift).comp
      (by fun_prop : Continuous fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2)
    have c2 := (continuous_pseries oneSubJ0Coeff_succ_entire).comp
      (by fun_prop : Continuous fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2)
    have c3 := (continuous_pseries oneSubJ0Coeff_entire.shift).comp
      (by fun_prop : Continuous fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2)
    exact continuous_const.mul (((c1.mul (by fun_prop)).sub
      ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) / 4).mul c2)).sub
        (hlog.mul (continuous_const.mul c3)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have e : besselY0Reg t = t * Z t := by
    rw [besselY0Reg_eq ht.1, one_sub_besselJ_zero_eq, qser_oneSubJ0Coeff_eq]
    simp only [hZ]
    rw [← clog_half_eq ht.1]; ring
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, mul_comm]
  have ht0 := ht.1.le
  gcongr
  exact (hC t ⟨ht0, ht.2⟩).trans (le_max_left _ _)

theorem continuousAt_besselY0Reg {t : ℝ} (ht : 0 < t) : ContinuousAt besselY0Reg t :=
  (continuousAt_besselY_ofReal 0 ht).sub (continuousAt_const.mul
    ((hasDerivAt_clog_half ht).continuousAt.add continuousAt_const))

theorem integrableOn_cpow_mul_besselY0Reg {c : ℂ} (hc : -2 < c.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ c * besselY0Reg t) (Ioc 0 x) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselY0Reg_le x
  have hg : IntegrableOn (fun t : ℝ => C * t ^ (c.re + 1)) (Ioc 0 x) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  refine Integrable.mono' hg (ContinuousOn.aestronglyMeasurable (fun t ht =>
    ((hasDerivAt_cpow_ofReal c ht.1).continuousAt.mul
      (continuousAt_besselY0Reg ht.1)).continuousWithinAt) measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 := ht.1
  rw [norm_mul, norm_cpow_ofReal_pos ht.1, Real.rpow_add_one ht.1.ne']
  calc _ ≤ t ^ c.re * (C * t) := by gcongr; exact hC t ht
    _ = _ := by ring

/-- `∫₀^x (Y₀(t) − (2/π)(ln(½t) + γ))dt/t = (2/π)(B(¼x²) − ln(½x)A(¼x²))`. -/
theorem integral_besselY0Reg {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioc 0 x, (t : ℂ) ^ (-1 : ℂ) * besselY0Reg t = mellinY0W x := by
  have hi := integrableOn_cpow_mul_besselY0Reg (c := -1) (by simp) hx
  have h0 : Tendsto mellinY0W (𝓝[>] 0) (𝓝 0) := by
    have hlog : Continuous fun t : ℝ => ((2 * (t / 2 * Real.log (t / 2)) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_mul_log.comp (continuous_id.div_const 2)))
    have c1 := (continuous_pseries mellinY0Coeff_entire).comp
      (by fun_prop : Continuous fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2)
    have c2 := (continuous_pseries oneSubJ0Coeff_succ_entire).comp
      (by fun_prop : Continuous fun t : ℝ => 1 / 4 * (t : ℂ) ^ 2)
    have hc : Continuous fun t : ℝ => (2 / π : ℂ) * (pseries mellinY0Coeff (1 / 4 * (t : ℂ) ^ 2) -
        ((2 * (t / 2 * Real.log (t / 2)) : ℝ) : ℂ) * ((t : ℂ) / 4 *
          pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * (t : ℂ) ^ 2))) :=
      continuous_const.mul (c1.sub (hlog.mul
        ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) / 4).mul c2)))
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hz : pseries mellinY0Coeff 0 = 0 := by
      rw [pseries_eq_zero_add _ mellinY0Coeff_entire]; simp [mellinY0Coeff]
    have hv : (2 / π : ℂ) * (pseries mellinY0Coeff (1 / 4 * ((0 : ℝ) : ℂ) ^ 2) -
        ((2 * ((0 : ℝ) / 2 * Real.log (0 / 2)) : ℝ) : ℂ) * (((0 : ℝ) : ℂ) / 4 *
          pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * ((0 : ℝ) : ℂ) ^ 2))) = 0 := by
      simp [hz]
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mellinY0W, qser_oneSubJ0Coeff_eq, ← clog_half_eq ht, qser]; ring
  have hx' := (hasDerivAt_mellinY0W hx).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio x))
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx
      (fun t ht => hasDerivAt_mellinY0W ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hi) h0 hx', sub_zero]

/-! ### The poles -/

/-- `h(s) = x^s − sℓx^s − 2^sΓ(1 + ½s)² cos(½πs)`, `ℓ = ln(½x) + γ`. -/
noncomputable def mellinYPole (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s - s * (Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) * (x : ℂ) ^ s -
    (2 : ℂ) ^ s * Gamma (1 + s / 2) ^ 2 * Complex.cos (π / 2 * s)

theorem integral_Ioc_cpow_mul_log {x s : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) *
      (Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant)) (Ioc 0 x)) :
    ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) *
        (Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant) =
      (x : ℂ) ^ (s : ℂ) *
        ((Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) / s - 1 / (s : ℂ) ^ 2) := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ (s : ℂ) *
    ((Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant) / s - 1 / (s : ℂ) ^ 2) with hF
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt F ((t : ℂ) ^ ((s : ℂ) - 1) *
      (Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant)) t := fun t ht => by
    have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    refine ((hasDerivAt_cpow_ofReal (s : ℂ) ht).mul
      ((((hasDerivAt_clog_half ht).add_const _).div_const _).sub_const _)).congr_deriv ?_
    rw [cpow_sub _ _ h0, cpow_one]
    field_simp
    ring
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun t : ℝ => (t : ℂ) ^ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_id.rpow_const fun _ => Or.inr hs.le).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [id, Real.zero_rpow hs.ne'] at this
      have h2 := (continuous_ofReal.tendsto 0).comp this
      rw [ofReal_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp, id]; rw [ofReal_cpow (le_of_lt ht)]
    have a2 : Tendsto (fun t : ℝ => (t : ℂ) ^ (s : ℂ) * Complex.log t) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (continuous_ofReal.tendsto 0).comp (tendsto_log_mul_rpow_nhdsGT_zero hs)
      rw [ofReal_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp]
      rw [ofReal_mul, ofReal_cpow (le_of_lt ht), ofReal_log (le_of_lt ht)]; ring
    have a3 := (a2.div_const (s : ℂ)).add (a1.mul_const
      ((-Complex.log 2 + Real.eulerMascheroniConstant) / s - 1 / (s : ℂ) ^ 2))
    rw [zero_div, zero_mul, add_zero] at a3
    refine a3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [hF]; rw [log_half_mul_ofReal ht]; ring
  have hx' := (hd x hx).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x))
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun t ht => hd t ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hi) h0 hx', sub_zero]

/-- `∫_x^∞ t^{s−1}Y₀` in terms of the Mellin transform. -/
theorem integral_Ioi_cpow_mul_besselY_zero {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (hs2 : s < 1 / 2) :
    ∫ t in Ioi x, (t : ℂ) ^ ((s : ℂ) - 1) * besselY 0 t =
      2 / π * (mellinYPole x s / (s : ℂ) ^ 2) -
        ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * besselY0Reg t := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have c1 : -1 < ((s : ℂ) - 1 + 0).re := by simp; linarith
  have c1' : -1 < ((s : ℂ) - 1 - 0).re := by simp; linarith
  have c2 : ((s : ℂ) - 1).re < -(1 / 2) := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) * besselY 0 t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (integrableOn_Ioc_cpow_mul_besselY c1 c1').union
      (integrableOn_Ioi_cpow_mul_besselY 0 c2 one_pos)
  have hM := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
    (dlmf_10_22_44 c1 c1' (c2.trans (by norm_num)))
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x)) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hx.le))
  rw [Ioc_union_Ioi_eq_Ioi hx.le, hM] at hsplit
  have hreg := integrableOn_cpow_mul_besselY0Reg (c := (s : ℂ) - 1) (by simp; linarith) hx
  have hlogi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) *
      (Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant)) (Ioc 0 x) := by
    refine (((hi.mono_set Ioc_subset_Ioi_self).sub hreg).const_mul (π / 2 : ℂ)).congr
      (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, besselY0Reg]
    field_simp
    ring
  have hhead : ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * besselY 0 t =
      2 / π * ((x : ℂ) ^ (s : ℂ) * ((Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) / s -
        1 / (s : ℂ) ^ 2)) + ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * besselY0Reg t := by
    rw [← integral_Ioc_cpow_mul_log hx hs hlogi, ← integral_const_mul,
      ← integral_add (hlogi.const_mul _) hreg]
    congr 1; funext t; simp only [besselY0Reg]; ring
  rw [hhead] at hsplit
  have hG := Complex.Gamma_add_one (s / 2 : ℂ) (div_ne_zero hsc two_ne_zero)
  have hval : (2 : ℂ) ^ ((s : ℂ) - 1) / π * Gamma (1 / 2 * ((s : ℂ) - 1) + 1 / 2 * 0 + 1 / 2) *
      Gamma (1 / 2 * ((s : ℂ) - 1) - 1 / 2 * 0 + 1 / 2) *
        Complex.sin ((1 / 2 * ((s : ℂ) - 1) - 1 / 2 * 0) * π) =
      -(2 / π * ((2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 * Complex.cos (π / 2 * s))
        / (s : ℂ) ^ 2) := by
    rw [show 1 / 2 * ((s : ℂ) - 1) + 1 / 2 * 0 + 1 / 2 = s / 2 by ring,
      show 1 / 2 * ((s : ℂ) - 1) - 1 / 2 * 0 + 1 / 2 = s / 2 by ring,
      show (1 / 2 * ((s : ℂ) - 1) - 1 / 2 * 0) * π = π / 2 * s - π / 2 by ring,
      Complex.sin_sub_pi_div_two, show 1 + (s : ℂ) / 2 = s / 2 + 1 by ring,
      hG, cpow_sub _ _ two_ne_zero, cpow_one]
    field_simp
  rw [hval] at hsplit
  have hfin : -(2 / π * ((2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 * Complex.cos (π / 2 * s))
        / (s : ℂ) ^ 2) - 2 / π * ((x : ℂ) ^ (s : ℂ) *
        ((Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) / s - 1 / (s : ℂ) ^ 2)) =
      2 / π * (mellinYPole x s / (s : ℂ) ^ 2) := by
    rw [mellinYPole]; field_simp; ring
  linear_combination -hsplit + hfin

theorem tendsto_mellinYPole {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℝ => mellinYPole x s / (s : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 (((π : ℂ) ^ 2 / 6 -
        (Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) ^ 2) / 2)) := by
  set l : ℂ := Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant with hl
  set m : ℂ := Complex.log x with hm
  have hlm : l = m - Complex.log 2 + Real.eulerMascheroniConstant := by
    rw [hl, log_half_mul_ofReal hx]
  have hψ : digamma 1 = -(Real.eulerMascheroniConstant : ℂ) := digamma_one
  have hψ' := hasDerivAt_digamma one_not_mem_gammaPoles
  rw [dlmf_5_4_12_deriv] at hψ'
  -- first derivative
  set Q : ℂ → ℂ := fun s => (Complex.log 2 + digamma (1 + s / 2)) * Complex.cos (π / 2 * s) -
    π / 2 * Complex.sin (π / 2 * s) with hQ
  set E : ℂ → ℂ := fun s => (2 : ℂ) ^ s * Gamma (1 + s / 2) ^ 2 with hE
  set D : ℂ → ℂ := fun s => (x : ℂ) ^ s * m - (l * (x : ℂ) ^ s + s * l * ((x : ℂ) ^ s * m)) -
    E s * Q s with hD
  have hlin : ∀ s : ℂ, HasDerivAt (fun s : ℂ => π / 2 * s) (π / 2 : ℂ) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (π / 2 : ℂ)
  have hsl : ∀ s : ℂ, HasDerivAt (fun s : ℂ => s * l) l s := fun s => by
    simpa using (hasDerivAt_id s).mul_const l
  have hEd : ∀ s : ℂ, 0 ≤ s.re → HasDerivAt E (E s * (Complex.log 2 + digamma (1 + s / 2))) s :=
    fun s hs => by
      refine ((hasDerivAt_two_cpow s).mul ((hasDerivAt_Gamma_one_add_half hs).pow 2)).congr_deriv ?_
      simp only [hE, Pi.pow_apply]; push_cast; ring
  have hd : ∀ s : ℝ, 0 ≤ s → s < 1 →
      HasDerivAt (fun s : ℝ => mellinYPole x s) (D s) s := fun s hs _ => by
    have h1 := hasDerivAt_ofReal_const_cpow hx (s : ℂ)
    have h3 := (hEd (s : ℂ) (by rwa [ofReal_re])).mul (hlin (s : ℂ)).ccos
    refine ((h1.sub ((hsl (s : ℂ)).mul h1)).sub h3).comp_ofReal.congr_deriv ?_
    simp only [hD, hQ]; ring
  have hE0 : E 0 = 1 := by simp [hE]
  have hQ0 : Q 0 = Complex.log 2 - Real.eulerMascheroniConstant := by
    simp only [hQ, zero_div, add_zero, hψ, mul_zero, Complex.cos_zero, Complex.sin_zero]; ring
  -- second derivative at `0`
  have hψh : HasDerivAt (fun s : ℂ => digamma (1 + s / 2)) ((π : ℂ) ^ 2 / 6 * (1 / 2)) 0 := by
    have hl2 : HasDerivAt (fun s : ℂ => 1 + s / 2) (1 / 2) (0 : ℂ) :=
      ((hasDerivAt_id (0 : ℂ)).div_const 2).const_add 1
    have h' : HasDerivAt digamma ((π : ℂ) ^ 2 / 6) (1 + (0 : ℂ) / 2) := by
      rw [zero_div, add_zero]; exact hψ'
    exact h'.comp (0 : ℂ) hl2
  have hQd : HasDerivAt Q (-((π : ℂ) ^ 2 / 6)) 0 := by
    refine (((hψh.const_add (Complex.log 2)).mul (hlin 0).ccos).sub
      ((hlin 0).csin.const_mul (π / 2 : ℂ))).congr_deriv ?_
    simp only [mul_zero, Complex.cos_zero, Complex.sin_zero]; ring
  have h1 := hasDerivAt_ofReal_const_cpow hx (0 : ℂ)
  have hDd : HasDerivAt D ((π : ℂ) ^ 2 / 6 - l ^ 2) 0 := by
    refine (((h1.mul_const m).sub ((h1.const_mul l).add ((hsl 0).mul (h1.mul_const m)))).sub
      ((hEd 0 (by simp)).mul hQd)).congr_deriv ?_
    rw [hE0, hQ0]
    simp only [cpow_zero, zero_div, add_zero, hψ, ← hm]
    rw [hlm]; ring
  have hD0 : D 0 = 0 := by
    simp only [hD]; rw [hE0, hQ0, cpow_zero, hlm]; ring
  refine tendsto_div_sq_of_hasDerivAt (h := fun s : ℝ => mellinYPole x s)
    (h' := fun s : ℝ => D s) hd ?_ (by simpa using hD0) hDd.comp_ofReal
  simp [mellinYPole]

/-! ### DLMF 10.22.40 -/

/-- **DLMF 10.22.40**: for `x > 0`,
`∫_x^∞ Y₀(t)/t dt = −(1/π)(ln(½x) + γ)² + π/6
  + (2/π)∑_{k≥1} (−1)^k(ψ(k + 1) + 1/(2k) − ln(½x))(½x)^{2k}/(2k(k!)²)`
(the series is summed over `k + 1`, `k ≥ 0`). -/
theorem dlmf_10_22_40 {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ (k + 1) * (digamma ((k + 1 : ℕ) + 1) + 1 / (2 * (k + 1 : ℕ)) -
        (Real.log (1 / 2 * x) : ℝ)) * ((1 / 2 * x) ^ (2 * (k + 1)) /
          (2 * (k + 1 : ℕ) * ((k + 1)! : ℂ) ^ 2)))
      (π / 2 * ((∫ t in Ioi x, besselY 0 (t : ℂ) / t) +
        1 / π * ((Real.log (1 / 2 * x) : ℝ) + Real.eulerMascheroniConstant) ^ 2 - π / 6)) := by
  have e3 : ((Real.log (1 / 2 * x) : ℝ) : ℂ) = Complex.log (1 / 2 * x) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have l1 := tendsto_integral_cpow_sub_one measurableSet_Ioi (Ioi_subset_Ioi hx.le)
    (f := fun t : ℝ => besselY 0 t)
    (fun t ht => (continuousAt_besselY_ofReal 0 (hx.trans ht)).continuousWithinAt)
    (integrableOn_Ioi_cpow_mul_besselY 0 (by simp; norm_num) hx)
    (integrableOn_Ioi_cpow_mul_besselY 0 (by rw [re_neg_three_quarters]; norm_num) hx)
  have l2 := tendsto_integral_cpow_sub_one measurableSet_Ioc (fun t ht => ht.1 : Ioc 0 x ⊆ Ioi 0)
    (f := besselY0Reg) (fun t ht => (continuousAt_besselY0Reg ht.1).continuousWithinAt)
    (integrableOn_cpow_mul_besselY0Reg (by simp) hx)
    (integrableOn_cpow_mul_besselY0Reg (by rw [re_neg_three_quarters]; norm_num) hx)
  have l3 := ((tendsto_mellinYPole hx).const_mul (2 / π : ℂ)).sub l2
  have heq := tendsto_nhds_unique l1 (l3.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact (integral_Ioi_cpow_mul_besselY_zero hx hs.1 hs.2).symm))
  rw [integral_besselY0Reg hx] at heq
  have e1 : ∫ t in Ioi x, besselY 0 (t : ℂ) / t =
      ∫ t in Ioi x, (t : ℂ) ^ (-1 : ℂ) * besselY 0 t := by
    congr 1; funext t; rw [cpow_neg_one]; ring
  have hA := (oneSubJ0Coeff_entire.summable (1 / 4 * (x : ℂ) ^ 2)).hasSum
  have hB := (mellinY0Coeff_entire.summable (1 / 4 * (x : ℂ) ^ 2)).hasSum
  have hS := (hasSum_nat_add_iff' 1).2 ((hA.mul_left (Complex.log (1 / 2 * x))).sub hB)
  simp only [Finset.sum_range_one] at hS
  rw [show oneSubJ0Coeff 0 = 0 by simp [oneSubJ0Coeff],
    show mellinY0Coeff 0 = 0 by simp [mellinY0Coeff]] at hS
  simp only [zero_mul, mul_zero, sub_zero] at hS
  rw [e1, heq, e3]
  convert hS using 1
  · funext k
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hf : ((k + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
    rw [oneSubJ0Coeff, mellinY0Coeff, ite_eq_right (Nat.succ_ne_zero k),
      ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_mul,
      show (1 / 2 * (x : ℂ)) ^ 2 = 1 / 4 * (x : ℂ) ^ 2 by ring, pow_succ (-1 : ℂ)]
    push_cast
    ring
  · rw [mellinY0W, qser, qser, pseries, pseries]
    field_simp
    ring

end Azurite.DLMF
