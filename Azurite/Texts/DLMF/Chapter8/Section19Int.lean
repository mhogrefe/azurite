/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19Param
public import Azurite.Texts.DLMF.Chapter8.Section14Hyp

@[expose] public section

/-!
# DLMF §8.19(x): integrals of `E_p`

* **8.19.23** (`dlmf_8_19_23`): `∫_z^∞ E_{p−1}(t) dt = E_p(z)` along the ray `z + s`, `|ph z| < π`
  (from 8.19.13 and the decay `|E_q(w)| ≤ E_{ℜq}(1) e^{1−ℜw}`, `norm_genExpIntE_le`).
* **8.19.24** (`dlmf_8_19_24`): by Fubini, `∫_0^∞ e^{−at} E_p(t) dt = ∫_1^∞ u^{−p}/(a + u) du`
  (`laplace_genExpIntE`); then induction on `n` from 8.14.2.
* **8.19.25** (`dlmf_8_19_25`, `dlmf_8_19_25_series`): 8.14.6 with `E_p(t) = t^{p−1} Γ(1 − p, t)`.
  The condition `ℜb > 0` is needed (missing in DLMF): `dlmf_8_19_25_not_integrable`.
* **8.19.27** (`dlmf_8_19_27`): the case `a = b = 1` of 8.19.25.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Decay -/

/-- `|E_q(w)| ≤ E_{ℜq}(1) e^{−(ℜw − 1)}` for `ℜw ≥ 1`. -/
theorem norm_genExpIntE_le (q : ℂ) {w : ℂ} (hw : 1 ≤ w.re) :
    ‖genExpIntE q w‖ ≤ genExpIntR q.re 1 * Real.exp (-(w.re - 1)) := by
  rw [dlmf_8_19_3 q (by linarith)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ t in Ioi (1 : ℝ), ‖cexp (-(w * t)) / (t : ℂ) ^ q‖ ≤
      ∫ t in Ioi (1 : ℝ), Real.exp (-(w.re - 1)) *
        (Real.exp (-((1 : ℝ) * t)) * t ^ (-q.re)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      ((integrableOn_genExpIntR q.re one_pos).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
    show ‖cexp (-(w * t)) / (t : ℂ) ^ q‖ ≤
      Real.exp (-(w.re - 1)) * (Real.exp (-((1 : ℝ) * t)) * t ^ (-q.re))
    rw [norm_genExp_integrand q w ht0, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht0.le _)
    nlinarith
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, genExpIntR, mul_comm]

theorem hasDerivAt_genExpIntE_ray (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun y : ℝ => genExpIntE p (z + y)) (-genExpIntE (p - 1) (z + s)) s := by
  have h := dlmf_8_19_13 p (add_ofReal_mem_slitPlane hz hs)
  have h2 := (h.comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add z)).comp_ofReal
  simpa using h2

/-- **DLMF 8.19.23**: `∫_z^∞ E_{p−1}(t) dt = E_p(z)`, `|ph z| < π` (along `t = z + s`). -/
theorem dlmf_8_19_23 (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ s in Ioi (0 : ℝ), genExpIntE (p - 1) (z + s) = genExpIntE p z := by
  set S := max 0 (1 - z.re) with hS
  have hS0 : 0 ≤ S := le_max_left _ _
  have hbound : ∀ (q : ℂ) (s : ℝ), S ≤ s → ‖genExpIntE q (z + s)‖ ≤
      genExpIntR q.re 1 * Real.exp (-(z.re - 1)) * Real.exp (-s) := by
    intro q s hs
    have hre : 1 ≤ (z + (s : ℂ)).re := by
      simp only [add_re, ofReal_re]; linarith [le_max_right 0 (1 - z.re)]
    refine (norm_genExpIntE_le q hre).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    simp only [add_re, ofReal_re]
    ring_nf
  have hcont : ∀ q : ℂ, ContinuousOn (fun s : ℝ => genExpIntE q (z + s)) (Ici 0) := fun q s hs =>
    (hasDerivAt_genExpIntE_ray q hz hs).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun s : ℝ => -genExpIntE (p - 1) (z + s)) (Ioi 0) := by
    refine Integrable.neg ?_
    have h1 : IntegrableOn (fun s : ℝ => genExpIntE (p - 1) (z + s)) (Ioc 0 S) :=
      (((hcont (p - 1)).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun s : ℝ => genExpIntE (p - 1) (z + s)) (Ioi S) := by
      refine ((integrableOn_exp_neg_Ioi S).const_mul
        (genExpIntR (p - 1).re 1 * Real.exp (-(z.re - 1)))).mono' ?_ ?_
      · exact ((hcont (p - 1)).mono fun s hs => hS0.trans (le_of_lt hs)).aestronglyMeasurable
          measurableSet_Ioi
      · exact (ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun s hs => hbound (p - 1) s (le_of_lt hs))
    have := h1.union h2
    rwa [Ioc_union_Ioi_eq_Ioi hS0] at this
  have htend : Tendsto (fun s : ℝ => genExpIntE p (z + s)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ => genExpIntR p.re 1 * Real.exp (-(z.re - 1)) *
        Real.exp (-s)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul
        (genExpIntR p.re 1 * Real.exp (-(z.re - 1)))
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop S] with s hs
    exact hbound p s hs
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun s : ℝ => genExpIntE p (z + s)) (a := 0) (m := 0)
    ((hcont p) 0 Set.self_mem_Ici)
    (fun s hs => hasDerivAt_genExpIntE_ray p hz (le_of_lt hs)) hint htend
  rw [integral_neg] at h
  simp only [ofReal_zero, add_zero, zero_sub] at h
  exact neg_injective h

/-! ### 8.19.24 -/

theorem genExp_re_add_ge {a : ℂ} (_ha : -1 < a.re) {u : ℝ} (hu : 1 < u) :
    min 1 (1 + a.re) * u ≤ a.re + u := by
  rcases le_total 0 a.re with h | h
  · have : min 1 (1 + a.re) ≤ 1 := min_le_left _ _
    nlinarith
  · have : min 1 (1 + a.re) ≤ 1 + a.re := min_le_right _ _
    nlinarith

/-- `∫_0^∞ e^{−at} E_p(t) dt = ∫_1^∞ u^{−p}/(a + u) du` (`ℜa > −1`, `ℜp > 0`). -/
theorem laplace_genExpIntE {a p : ℂ} (ha : -1 < a.re) (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ => cexp (-(a * t)) * genExpIntE p t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * genExpIntE p t =
        ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-p) / (a + u) := by
  have hm : 0 < min 1 (1 + a.re) := lt_min one_pos (by linarith)
  have hσ : ∀ u ∈ Ioi (1 : ℝ), 0 < (a + (u : ℂ)).re := fun u hu => by
    have hu1 : (1 : ℝ) < u := hu
    simp only [add_re, ofReal_re]; linarith
  have hint : IntegrableOn (fun u : ℝ => ‖(u : ℂ) ^ (-p)‖ * (a + (u : ℂ)).re ^ (-(1 : ℂ).re))
      (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -p.re - 1) (by linarith) one_pos).const_mul
      (1 / min 1 (1 + a.re))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
      have hc : ContinuousAt (fun t : ℝ => (t : ℂ)) u := continuous_ofReal.continuousAt
      have h1 : ContinuousAt (fun u : ℝ => ‖(u : ℂ) ^ (-p)‖) u :=
        (hc.cpow continuousAt_const (ofReal_mem_slitPlane.2 hu0)).norm
      have h2 : ContinuousAt (fun u : ℝ => (a + (u : ℂ)).re ^ (-(1 : ℂ).re)) u := by
        refine ContinuousAt.rpow_const (by fun_prop) (Or.inl (hσ u hu).ne')
      exact (h1.mul h2).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      have hge := genExp_re_add_ge ha hu1
      have hpos : 0 < a.re + u := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (hσ u hu).le _)), norm_cpow_eq_rpow_re_of_pos hu0]
      simp only [neg_re, one_re, add_re, ofReal_re, Real.rpow_neg_one]
      have e : u ^ (-p.re - 1) = u ^ (-p.re) / u := Real.rpow_sub_one hu0.ne' _
      rw [e]
      have h3 : (a.re + u)⁻¹ ≤ 1 / (min 1 (1 + a.re) * u) := by
        rw [one_div]; exact inv_anti₀ (by positivity) hge
      calc u ^ (-p.re) * (a.re + u)⁻¹ ≤ u ^ (-p.re) * (1 / (min 1 (1 + a.re) * u)) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hu0.le _)
        _ = 1 / min 1 (1 + a.re) * (u ^ (-p.re) / u) := by field_simp
  obtain ⟨hI, hV⟩ := laplace_fubini (α := 1) (by simp) measurableSet_Ioi
    (w := fun u : ℝ => (u : ℂ) ^ (-p)) (σ := fun u : ℝ => a + (u : ℂ))
    (Complex.measurable_ofReal.pow_const _) (measurable_const.add Complex.measurable_ofReal)
    hσ hint
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) *
      ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-p) * cexp (-((a + (u : ℂ)) * t)) =
      cexp (-(a * t)) * genExpIntE p t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [sub_self, cpow_zero, one_mul, dlmf_8_19_3 p (by simpa using ht0), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show -((a + (u : ℂ)) * t) = -(a * t) + -((t : ℂ) * u) by ring, Complex.exp_add, cpow_neg]
    ring
  refine ⟨hI.congr_fun hpt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, hV, Complex.Gamma_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [cpow_neg_one, div_eq_mul_inv]

theorem integrableOn_genExpJ {a p : ℂ} (ha : -1 < a.re) (hp : 0 < p.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-p) / (a + u)) (Ioi 1) := by
  have hm : 0 < min 1 (1 + a.re) := lt_min one_pos (by linarith)
  refine ((integrableOn_Ioi_rpow_of_lt (a := -p.re - 1) (by linarith) one_pos).const_mul
    (1 / min 1 (1 + a.re))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ)) u := continuous_ofReal.continuousAt
    have hne : a + (u : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    exact ((hc.cpow continuousAt_const (ofReal_mem_slitPlane.2 hu0)).div (by fun_prop)
      hne).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
    have hge := genExp_re_add_ge ha hu1
    have hpos : 0 < a.re + u := by linarith
    have hnorm : a.re + u ≤ ‖a + (u : ℂ)‖ := by
      have := Complex.re_le_norm (a + (u : ℂ)); simpa using this
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hu0]
    simp only [neg_re]
    have e : u ^ (-p.re - 1) = u ^ (-p.re) / u := Real.rpow_sub_one hu0.ne' _
    rw [e, div_le_iff₀ (lt_of_lt_of_le hpos hnorm)]
    have h4 : 0 ≤ u ^ (-p.re) := Real.rpow_nonneg hu0.le _
    have hm' := hm.ne'
    calc u ^ (-p.re) = 1 / min 1 (1 + a.re) * (u ^ (-p.re) / u) * (min 1 (1 + a.re) * u) := by
          field_simp
      _ ≤ 1 / min 1 (1 + a.re) * (u ^ (-p.re) / u) * ‖a + (u : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (hge.trans hnorm)
            (mul_nonneg (div_nonneg zero_le_one hm.le) (div_nonneg h4 hu0.le))

/-- `∫_1^∞ u^{−(n+2)}/(a + u) du = (1/a)(1/(n + 1) − ∫_1^∞ u^{−(n+1)}/(a + u) du)`. -/
theorem genExpJ_succ (n : ℕ) {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) :
    ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-((n : ℂ) + 1 + 1)) / (a + u) =
      1 / a * (1 / ((n : ℂ) + 1) - ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-((n : ℂ) + 1)) / (a + u)) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-((n : ℂ) + 1 + 1))) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have h2 := integrableOn_genExpJ (p := (n : ℂ) + 1) ha (by simp; linarith)
  have hv : ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-((n : ℂ) + 1 + 1)) = 1 / ((n : ℂ) + 1) := by
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
    simp only [ofReal_one, one_cpow]
    have : -((n : ℂ) + 1 + 1) + 1 = -((n : ℂ) + 1) := by ring
    rw [this]; field_simp
  rw [← hv, ← integral_sub h1 h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (lt_trans one_pos hu1).ne'
  have hne : a + (u : ℂ) ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have e : (u : ℂ) ^ (-((n : ℂ) + 1)) = (u : ℂ) ^ (-((n : ℂ) + 1 + 1)) * u := by
    conv_lhs => rw [show -((n : ℂ) + 1) = -((n : ℂ) + 1 + 1) + 1 by ring, cpow_add _ _ hu0,
      cpow_one]
  rw [e]
  field_simp
  ring

/-- **DLMF 8.19.24** (with `n + 1` for `n`): `∫_0^∞ e^{−at} E_{n+1}(t) dt =
((−1)ⁿ/a^{n+1})(ln(1 + a) + ∑_{k=1}^{n} (−1)ᵏ aᵏ/k)`, `ℜa > −1`, `a ≠ 0`. -/
theorem dlmf_8_19_24 (n : ℕ) {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * genExpIntE (n + 1) t =
      (-1) ^ n / a ^ (n + 1) *
        (log (1 + a) + ∑ k ∈ range n, (-1) ^ (k + 1) * a ^ (k + 1) / ((k : ℂ) + 1)) := by
  have hJ : ∀ n : ℕ, ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-((n : ℂ) + 1)) / (a + u) =
      (-1) ^ n / a ^ (n + 1) *
        (log (1 + a) + ∑ k ∈ range n, (-1) ^ (k + 1) * a ^ (k + 1) / ((k : ℂ) + 1)) := by
    intro n
    induction n with
    | zero =>
      have h := (laplace_genExpIntE (p := ((0 : ℕ) : ℂ) + 1) ha (by simp)).2
      rw [← h]
      have h2 := dlmf_8_14_2_b_zero ha ha0
      simp only [Nat.cast_zero, zero_add, pow_zero, Finset.range_zero, Finset.sum_empty,
        add_zero, pow_one, one_div]
      rw [← div_eq_inv_mul, ← h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp [genExpIntE]
    | succ n ih =>
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [show (((n + 1 : ℕ) : ℂ) + 1) = (n : ℂ) + 1 + 1 by push_cast; ring,
        genExpJ_succ n ha ha0, ih, Finset.sum_range_succ]
      generalize ∑ k ∈ range n, (-1 : ℂ) ^ (k + 1) * a ^ (k + 1) / ((k : ℂ) + 1) = S
      rcases neg_one_pow_eq_or ℂ n with h | h
      · rw [pow_succ (-1 : ℂ) n, h]
        field_simp
        ring
      · rw [pow_succ (-1 : ℂ) n, h]
        field_simp
        ring
  rw [(laplace_genExpIntE (p := (n : ℂ) + 1) ha (by simp; linarith)).2, hJ n]

/-! ### 8.19.25, 8.19.27 -/

theorem genExp_integrand_eq (a b p : ℂ) {t : ℝ} (ht : 0 < t) :
    cexp (-(a * t)) * (t : ℂ) ^ (b - 1) * genExpIntE p t =
      (t : ℂ) ^ (b + p - 1 - 1) * cexp (-(a * t)) * incGammaUpper (1 - p) t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [genExpIntE, show b + p - 1 - 1 = (b - 1) + (p - 1) by ring, cpow_add _ _ ht0]
  ring

/-- **DLMF 8.19.25**: `∫_0^∞ e^{−at} t^{b−1} E_p(t) dt =
(Γ(b)(1 + a)^{−b}/(p + b − 1)) F(1, b; p + b; a/(1 + a))`, `ℜa > −1`, `ℜ(p + b) > 1`, `ℜb > 0`,
for every `F` holomorphic in `ℜz < 1` that agrees with `₂F₁(1, b; p + b; ·)` on the unit disk. -/
theorem dlmf_8_19_25 {a b p : ℂ} (ha : -1 < a.re) (hb : 0 < b.re) (hpb : 1 < (p + b).re)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | z.re < 1})
    (hF1 : ∀ z, ‖z‖ < 1 → F z = ₂F₁ 1 b (p + b) z) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * (t : ℂ) ^ (b - 1) * genExpIntE p t =
      Gamma b * (1 + a) ^ (-b) / (p + b - 1) * F (a / (1 + a)) := by
  have h := dlmf_8_14_6 (a := b + p - 1) (b := 1 - p) (s := a) ha
    (by rw [show b + p - 1 + (1 - p) = b by ring]; exact hb)
    (by have : (b + p - 1).re = (p + b).re - 1 := by simp; ring
        rw [this]; linarith) hF
    (fun z hz => by
      rw [show b + p - 1 + (1 - p) = b by ring, show 1 + (b + p - 1) = p + b by ring]
      exact hF1 z hz)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => genExp_integrand_eq a b p ht, h,
    show b + p - 1 + (1 - p) = b by ring, cpow_neg]
  field_simp
  ring

/-- **DLMF 8.19.25** with the hypergeometric series itself (`ℜa > −1/2`, so `|a/(1 + a)| < 1`). -/
theorem dlmf_8_19_25_series {a b p : ℂ} (ha : -1 / 2 < a.re) (hb : 0 < b.re)
    (hpb : 1 < (p + b).re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * (t : ℂ) ^ (b - 1) * genExpIntE p t =
      Gamma b * (1 + a) ^ (-b) / (p + b - 1) * ₂F₁ 1 b (p + b) (a / (1 + a)) := by
  have h := dlmf_8_14_6_series (a := b + p - 1) (b := 1 - p) (s := a) ha
    (by rw [show b + p - 1 + (1 - p) = b by ring]; exact hb)
    (by have : (b + p - 1).re = (p + b).re - 1 := by simp; ring
        rw [this]; linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => genExp_integrand_eq a b p ht, h,
    show b + p - 1 + (1 - p) = b by ring, show 1 + (b + p - 1) = p + b by ring, cpow_neg]
  field_simp
  ring

/-- **DLMF 8.19.27**: `L(p) = ∫_0^∞ e^{−t} E_p(t) dt = (1/(2p)) F(1, 1; 1 + p; ½)`, `ℜp > 0`. -/
theorem dlmf_8_19_27 {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * genExpIntE p t =
      1 / (2 * p) * ₂F₁ 1 1 (1 + p) (1 / 2) := by
  have h := dlmf_8_19_25_series (a := 1) (b := 1) (p := p) (by norm_num) (by norm_num)
    (by simp; linarith)
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  simp only [one_mul, sub_self, cpow_zero, mul_one, Complex.Gamma_one] at h
  rw [h, show p + 1 - 1 = p by ring, show p + 1 = 1 + p by ring, cpow_neg_one,
    show (1 : ℂ) / (1 + 1) = 1 / 2 by norm_num]
  have : ((1 : ℂ) + 1)⁻¹ = 1 / 2 := by norm_num
  rw [this]
  field_simp

end Azurite.DLMF
