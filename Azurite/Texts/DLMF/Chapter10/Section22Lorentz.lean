/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32K
public import Azurite.Texts.DLMF.Chapter10.Section22Laplace

@[expose] public section

/-!
# DLMF 10.22.46: `∫₀^∞ t^{ν+1}J_ν(at)/(t² + b²)^{μ+1}dt`

By scaling `a = 1`. For `b > 0` and `ℜν < 2ℜμ + ½` (absolute convergence) write
`(t² + b²)^{−μ−1} = Γ(μ + 1)^{−1}∫₀^∞ u^μe^{−u(t²+b²)}du` and use 10.22.51 and 10.32.10; both sides
are holomorphic in `b` on `ℜb > 0`. One integration by parts,
`I(μ, ν) = 2(μ + 1)I(μ + 1, ν + 1)`, reaches `ℜν < 2ℜμ + 3/2`, where the integral converges
conditionally (stated as the limit of `∫₀^R`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The factor `(t² + c²)^e` -/

theorem lorentz_mem_slitPlane {c : ℂ} (hc : 0 < c.re) (t : ℝ) : (t : ℂ) ^ 2 + c ^ 2 ∈ slitPlane := by
  have := laplace_sq_add_sq_mem (a := c) (b := (t : ℂ)) (by simpa using hc)
  rwa [add_comm] at this

theorem continuous_lorentz_cpow {c : ℂ} (hc : 0 < c.re) (e : ℂ) :
    Continuous fun t : ℝ => ((t : ℂ) ^ 2 + c ^ 2) ^ e :=
  continuous_iff_continuousAt.2 fun t =>
    ((by fun_prop : ContinuousAt (fun t : ℝ => (t : ℂ) ^ 2 + c ^ 2) t).cpow continuousAt_const
      (lorentz_mem_slitPlane hc t))

/-- `κ(1 + t²) ≤ |t² + c²| ≤ K(1 + t²)`, locally uniformly in `c`. -/
theorem lorentz_two_sided {c₀ : ℂ} (hc : 0 < c₀.re) : ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
    ∀ c ∈ Metric.closedBall c₀ (c₀.re / 2), ∀ t : ℝ,
      κ * (1 + t ^ 2) ≤ ‖(t : ℂ) ^ 2 + c ^ 2‖ ∧ ‖(t : ℂ) ^ 2 + c ^ 2‖ ≤ K * (1 + t ^ 2) := by
  set δ := c₀.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set M := ‖c₀‖ + δ with hM
  have hM0 : 0 < M := by positivity
  set κ := δ / (1 + M + δ) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ ^ 2, 1 + M ^ 2, by positivity, by positivity, fun c hcb t => ?_⟩
  rw [mem_closedBall_iff_norm] at hcb
  have hcM : ‖c‖ ≤ M := by
    have := norm_add_le (c - c₀) c₀; rw [sub_add_cancel] at this; linarith
  have hcr : δ ≤ c.re := by
    have h1 := (abs_le.1 (abs_re_le_norm (c - c₀))).1
    rw [sub_re] at h1; linarith
  have key : ∀ w : ℂ, w.re = c.re → |t| - ‖c‖ ≤ ‖w‖ → κ * (1 + |t|) ≤ ‖w‖ := by
    intro w hw1 hw2
    have h1 : δ ≤ ‖w‖ := by rw [← hw1] at hcr; exact hcr.trans (re_le_norm w)
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  have hn : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → |t| - ‖c‖ ≤ ‖c + σ * (t * I)‖ := by
    intro σ hσ
    have h1 := norm_sub_norm_le (σ * (t * I) : ℂ) (-c)
    rw [norm_neg, sub_neg_eq_add, add_comm (σ * (t * I) : ℂ), norm_mul, norm_mul, norm_I,
      norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [this] at h1; linarith
  have h1 := key (c + (1 : ℝ) * (t * I)) (by simp) (hn 1 (Or.inl rfl))
  have h2 := key (c + (-1 : ℝ) * (t * I)) (by simp) (hn (-1) (Or.inr rfl))
  have hfac : (t : ℂ) ^ 2 + c ^ 2 = (c + (1 : ℝ) * (t * I)) * (c + (-1 : ℝ) * (t * I)) := by
    push_cast; linear_combination (t : ℂ) ^ 2 * I_sq
  constructor
  · rw [hfac, norm_mul]
    have h3 := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    refine le_trans ?_ h3
    have h4 : 1 + t ^ 2 ≤ (1 + |t|) * (1 + |t|) := by nlinarith [abs_nonneg t, sq_abs t]
    calc κ ^ 2 * (1 + t ^ 2) ≤ κ ^ 2 * ((1 + |t|) * (1 + |t|)) := by gcongr
      _ = _ := by ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    have : ‖c‖ ^ 2 ≤ M ^ 2 := by gcongr
    nlinarith [sq_nonneg t, sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg t)]

/-- `|(t² + c²)^e| ≤ C(1 + t²)^{ℜe}`, locally uniformly in `c`. -/
theorem exists_norm_lorentz_cpow_le {c₀ : ℂ} (hc : 0 < c₀.re) (e : ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ c ∈ Metric.closedBall c₀ (c₀.re / 2), ∀ t : ℝ,
      ‖((t : ℂ) ^ 2 + c ^ 2) ^ e‖ ≤ C * (1 + t ^ 2) ^ e.re := by
  obtain ⟨κ, K, hκ, hK, h⟩ := lorentz_two_sided hc
  refine ⟨(κ ^ e.re + K ^ e.re) * Real.exp (π * |e.im|), by positivity, fun c hcb t => ?_⟩
  obtain ⟨h1, h2⟩ := h c hcb t
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hq : 0 < κ * (1 + t ^ 2) := by positivity
  refine (norm_cpow_le_exp_pi _ e).trans ?_
  have h3 : ‖(t : ℂ) ^ 2 + c ^ 2‖ ^ e.re ≤ (κ ^ e.re + K ^ e.re) * (1 + t ^ 2) ^ e.re := by
    have p1 : 0 < κ ^ e.re * (1 + t ^ 2) ^ e.re := by positivity
    have p2 : 0 < K ^ e.re * (1 + t ^ 2) ^ e.re := by positivity
    rw [add_mul]
    rcases le_total 0 e.re with he | he
    · have := Real.rpow_le_rpow (norm_nonneg _) h2 he
      rw [Real.mul_rpow hK.le ht.le] at this; linarith
    · have := Real.rpow_le_rpow_of_nonpos hq h1 he
      rw [Real.mul_rpow hκ.le ht.le] at this; linarith
  calc _ ≤ (κ ^ e.re + K ^ e.re) * (1 + t ^ 2) ^ e.re * Real.exp (π * |e.im|) := by gcongr
    _ = _ := by ring

theorem one_add_sq_rpow_le {m : ℝ} (hm : m ≤ 0) {t : ℝ} (ht : 0 < t) :
    (1 + t ^ 2) ^ m ≤ 1 ∧ (1 + t ^ 2) ^ m ≤ t ^ (2 * m) := by
  constructor
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) hm
  · rw [Real.rpow_mul ht.le, Real.rpow_two]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hm

/-! ### Absolute convergence -/

/-- `t^{ν+1}J_ν(t)(1 + t²)^{−ℜμ−1}` is integrable for `−1 < ℜν < 2ℜμ + ½`. -/
theorem integrableOn_besselJ_lorentz_dom {μ ν : ℂ} (hν : -1 < ν.re) (hμ : ν.re < 2 * μ.re + 1 / 2) :
    IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ * (1 + t ^ 2) ^ (-(μ.re + 1)))
      (Ioi 0) := by
  have hm : -(μ.re + 1) ≤ 0 := by linarith
  have hcont : ContinuousOn (fun t : ℝ => ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ *
      (1 + t ^ 2) ^ (-(μ.re + 1))) (Ioi 0) :=
    (continuousOn_cpow_mul_besselJ (ν + 1) ν).norm.mul (Continuous.continuousOn
      (Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_cpow_mul_besselJ (μ := ν + 1) (ρ := ν) (by simp; linarith)
        zero_le_one)).norm
    refine Integrable.mono' h1 ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (norm_nonneg _) (one_add_sq_rpow_le hm ht.1).1
  · obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow ν
    have hg : IntegrableOn (fun t : ℝ => K * t ^ (ν.re + 1 - 1 / 2 - 2 * (μ.re + 1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine Integrable.mono' hg ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_cpow_ofReal_pos ht0, add_re, one_re]
    have e : t ^ (ν.re + 1 - 1 / 2 - 2 * (μ.re + 1)) =
        t ^ (ν.re + 1) * t ^ (-(1 / 2) : ℝ) * t ^ (2 * -(μ.re + 1)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    rw [e]
    calc _ ≤ t ^ (ν.re + 1) * (K * t ^ (-(1 / 2) : ℝ)) * t ^ (2 * -(μ.re + 1)) := by
          gcongr
          · exact hK t (le_of_lt ht)
          · exact (one_add_sq_rpow_le hm ht0).2
      _ = _ := by ring

/-- The integrand of 10.22.46 at `a = 1`. -/
noncomputable def lorentzJ (μ ν c : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (ν + 1) * besselJ ν t * ((t : ℂ) ^ 2 + c ^ 2) ^ (-(μ + 1))

theorem continuousOn_lorentzJ (μ ν : ℂ) {c : ℂ} (hc : 0 < c.re) :
    ContinuousOn (lorentzJ μ ν c) (Ioi 0) :=
  (continuousOn_cpow_mul_besselJ (ν + 1) ν).mul (continuous_lorentz_cpow hc _).continuousOn

theorem exists_lorentzJ_dom {μ ν c₀ : ℂ} (hν : -1 < ν.re) (hμ : ν.re < 2 * μ.re + 1 / 2)
    (hc : 0 < c₀.re) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ c ∈ Metric.closedBall c₀ (c₀.re / 2), ∀ t : ℝ, ‖lorentzJ μ ν c t‖ ≤ g t := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_lorentz_cpow_le hc (-(μ + 1))
  refine ⟨_, (integrableOn_besselJ_lorentz_dom hν hμ).const_mul C, fun c hcb t => ?_⟩
  have h := hC c hcb t
  rw [neg_re, add_re, one_re] at h
  rw [lorentzJ, norm_mul]
  calc _ ≤ ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ * (C * (1 + t ^ 2) ^ (-(μ.re + 1))) := by gcongr
    _ = _ := by ring

theorem integrableOn_lorentzJ {μ ν c : ℂ} (hν : -1 < ν.re) (hμ : ν.re < 2 * μ.re + 1 / 2)
    (hc : 0 < c.re) : IntegrableOn (lorentzJ μ ν c) (Ioi 0) := by
  obtain ⟨g, hg, hgb⟩ := exists_lorentzJ_dom hν hμ hc
  exact Integrable.mono' hg ((continuousOn_lorentzJ μ ν hc).aestronglyMeasurable measurableSet_Ioi)
    (Eventually.of_forall fun t => hgb c (Metric.mem_closedBall_self (by positivity)) t)

/-! ### Real `c`, by Fubini -/

theorem integral_lorentzJ_real {μ ν : ℂ} (hν : -1 < ν.re) (hμ : ν.re < 2 * μ.re + 1 / 2) {c : ℝ}
    (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), lorentzJ μ ν c t =
      (c : ℂ) ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) * besselK (ν - μ) c := by
  have hμ1 : 0 < (μ + 1).re := by simp; linarith
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  set f : ℝ → ℝ → ℂ := fun t u => (t : ℂ) ^ (ν + 1) * besselJ ν t *
    ((u : ℂ) ^ (μ + 1 - 1) * cexp (-(((t : ℂ) ^ 2 + (c : ℂ) ^ 2) * u))) with hf
  have hq : ∀ t : ℝ, (t : ℂ) ^ 2 + (c : ℂ) ^ 2 = ((t ^ 2 + c ^ 2 : ℝ) : ℂ) := fun t => by push_cast; rfl
  have hq0 : ∀ t : ℝ, 0 < t ^ 2 + c ^ 2 := fun t => by positivity
  have hnorm : ∀ t : ℝ, ∀ u ∈ Ioi (0 : ℝ), ‖f t u‖ = ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ *
      (u ^ ((μ + 1).re - 1) * Real.exp (-((t ^ 2 + c ^ 2) * u))) := fun t u hu => by
    simp only [hf]
    rw [hq, norm_mul, norm_mul ((u : ℂ) ^ (μ + 1 - 1)), norm_cpow_ofReal_pos hu, norm_exp,
      ← ofReal_mul, ← ofReal_neg, ofReal_re, sub_re, one_re]
  have hu1 : ∀ t : ℝ, IntegrableOn (fun u : ℝ =>
      u ^ ((μ + 1).re - 1) * Real.exp (-((t ^ 2 + c ^ 2) * u))) (Ioi 0) := fun t => by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (μ + 1).re - 1) (by linarith)
      one_pos (hq0 t)
    simpa only [Real.rpow_one, neg_mul] using this
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (ν + 1) * besselJ ν p.1)
          (Ioi 0 ×ˢ Ioi 0) :=
        (continuousOn_cpow_mul_besselJ (ν + 1) ν).comp continuousOn_fst fun p hp => hp.1
      have c2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (μ + 1 - 1)) (Ioi 0 ×ˢ Ioi 0) :=
        ContinuousOn.comp (g := fun u : ℝ => (u : ℂ) ^ (μ + 1 - 1)) (t := Ioi 0)
          (fun u hu => (hasDerivAt_cpow_ofReal (μ + 1 - 1) hu).continuousAt.continuousWithinAt)
          continuousOn_snd fun p hp => hp.2
      exact c1.mul (c2.mul (by fun_prop))
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine Integrable.mono' ((hu1 t).const_mul ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖) ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
        exact (continuousAt_const.mul ((hasDerivAt_cpow_ofReal (μ + 1 - 1) hu).continuousAt.mul
          (by fun_prop : ContinuousAt (fun u : ℝ =>
            cexp (-(((t : ℂ) ^ 2 + (c : ℂ) ^ 2) * u))) u))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Function.uncurry_apply_pair, hnorm t u hu]
    · refine ((integrableOn_lorentzJ hν hμ (c := (c : ℂ)) (by simpa using hc)).norm.const_mul
        (Real.Gamma (μ + 1).re)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have e : ∫ u in Ioi (0 : ℝ), ‖Function.uncurry f (t, u)‖ =
          ∫ u in Ioi (0 : ℝ), ‖(t : ℂ) ^ (ν + 1) * besselJ ν t‖ *
            (u ^ ((μ + 1).re - 1) * Real.exp (-((t ^ 2 + c ^ 2) * u))) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu => hnorm t u hu
      rw [e, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hμ1 (hq0 t), lorentzJ, hq,
        norm_mul, norm_cpow_ofReal_pos (hq0 t), neg_re, Real.rpow_neg (hq0 t).le, one_div,
        Real.inv_rpow (hq0 t).le]
      ring
  have hswap := integral_integral_swap hfi
  have hL : ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f t u =
      Gamma (μ + 1) * ∫ t in Ioi (0 : ℝ), lorentzJ μ ν c t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hf]
    rw [integral_const_mul, integral_cpow_mul_cexp_neg hμ1 (by rw [hq, ofReal_re]; exact hq0 t),
      lorentzJ]
    ring
  have hc2 : 0 < 1 / (2 * c) := by positivity
  have hR : ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f t u =
      ((2 : ℂ) ^ (ν + 1))⁻¹ * (2 * ((1 / (2 * c) : ℝ) : ℂ) ^ (μ - ν) * besselK (μ - ν) c) := by
    have e : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f t u = ((2 : ℂ) ^ (ν + 1))⁻¹ *
        ((u : ℂ) ^ (μ - ν - 1) * cexp (-((c : ℂ) / 2 * (u / ((1 / (2 * c) : ℝ) : ℂ) +
          ((1 / (2 * c) : ℝ) : ℂ) / u)))) := fun u hu => by
      have hp : ((√u : ℝ) : ℂ) ^ 2 = u := by rw [← ofReal_pow, Real.sq_sqrt (le_of_lt hu)]
      have h51 := dlmf_10_22_51 (p := ((√u : ℝ) : ℂ)) hν (by rw [hp, ofReal_re]; exact hu) 1
      rw [hp] at h51
      have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hu)
      have hexp : cexp (-(1 ^ 2 / (4 * (u : ℂ)))) * cexp (-((c : ℂ) ^ 2 * u)) =
          cexp (-((c : ℂ) / 2 * (u / ((1 / (2 * c) : ℝ) : ℂ) + ((1 / (2 * c) : ℝ) : ℂ) / u))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
      calc _ = ∫ t in Ioi (0 : ℝ), (u : ℂ) ^ (μ + 1 - 1) * cexp (-((c : ℂ) ^ 2 * u)) *
            (besselJ ν (1 * t) * cexp (-(u * (t : ℂ) ^ 2)) * (t : ℂ) ^ (ν + 1)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            simp only [hf]
            rw [one_mul, show -(((t : ℂ) ^ 2 + (c : ℂ) ^ 2) * u) =
              -((c : ℂ) ^ 2 * u) + -(u * (t : ℂ) ^ 2) by ring, Complex.exp_add]; ring
        _ = _ := by
            rw [integral_const_mul, h51, one_cpow, ← hexp,
              show (2 : ℂ) * u = ((2 : ℝ) : ℂ) * u by push_cast; rfl, ofReal_pos_mul_cpow two_pos,
              show μ - ν - 1 = (μ + 1 - 1) - (ν + 1) by ring,
              cpow_sub (μ + 1 - 1) (ν + 1) hu0]
            push_cast
            field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_cpow_mul_exp_add_inv hc hc2]
  rw [hL, hR] at hswap
  have hG := Gamma_ne_zero_of_re_pos hμ1
  have h2 : ∀ e : ℂ, (2 : ℂ) ^ e ≠ 0 := fun e => by simp [cpow_eq_zero_iff]
  have hpow : ((1 / (2 * c) : ℝ) : ℂ) ^ (μ - ν) = (c : ℂ) ^ (ν - μ) * (2 : ℂ) ^ (ν - μ) := by
    have : ((1 / (2 * c) : ℝ) : ℂ) = ((c * 2 : ℝ) : ℂ)⁻¹ := by
      push_cast; rw [one_div, mul_comm]
    rw [this, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne),
      ← cpow_neg, neg_sub, ofReal_mul, ofReal_pos_mul_cpow hc]
    push_cast; rfl
  have hK : besselK (μ - ν) c = besselK (ν - μ) c := by
    rw [← besselK_neg (ν - μ) (by simpa using hc), neg_sub]
  rw [hpow, hK] at hswap
  have h22 : (2 : ℂ) ^ (ν - μ) * 2 * 2 ^ μ = 2 ^ (ν + 1) := by
    rw [cpow_sub _ _ two_ne_zero, cpow_add _ _ two_ne_zero, cpow_one]
    have := h2 μ
    field_simp
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (h2 μ) hG)]
  have h3 := h2 (ν + 1)
  calc _ = 2 ^ μ * (Gamma (μ + 1) * ∫ t in Ioi (0 : ℝ), lorentzJ μ ν c t) := by ring
    _ = ((2 : ℂ) ^ (ν + 1))⁻¹ * ((2 : ℂ) ^ (ν - μ) * 2 * 2 ^ μ) *
        ((c : ℂ) ^ (ν - μ) * besselK (ν - μ) c) := by rw [hswap]; ring
    _ = _ := by rw [h22, inv_mul_cancel₀ h3, one_mul]

/-! ### Complex `c` -/

theorem integral_lorentzJ {μ ν c : ℂ} (hν : -1 < ν.re) (hμ : ν.re < 2 * μ.re + 1 / 2)
    (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), lorentzJ μ ν c t =
      c ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) * besselK (ν - μ) c := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : DifferentiableOn ℂ (fun c => ∫ t in Ioi (0 : ℝ), lorentzJ μ ν c t) U := by
    refine differentiableOn_integral_of_holo (F := fun c (t : ℝ) => lorentzJ μ ν c t)
      (F' := fun c (t : ℝ) => (t : ℂ) ^ (ν + 1) * besselJ ν t *
        (-(μ + 1) * ((t : ℂ) ^ 2 + c ^ 2) ^ (-(μ + 1) - 1) * (2 * c)))
      (fun c hc => (continuousOn_lorentzJ μ ν hc).aestronglyMeasurable measurableSet_Ioi)
      (fun c hc => ((continuousOn_cpow_mul_besselJ (ν + 1) ν).mul ((continuousOn_const.mul
        (continuous_lorentz_cpow hc _).continuousOn).mul
          continuousOn_const)).aestronglyMeasurable measurableSet_Ioi) ?_
    intro c₀ hc₀
    have hc₀' : 0 < c₀.re := hc₀
    obtain ⟨g, hg, hgb⟩ := exists_lorentzJ_dom hν hμ hc₀'
    have hre : ∀ c ∈ Metric.closedBall c₀ (c₀.re / 2), 0 < c.re := fun c hcb => by
      have h1 := (abs_le.1 (abs_re_le_norm (c - c₀))).1
      rw [mem_closedBall_iff_norm] at hcb
      rw [sub_re] at h1; linarith
    have hr : 2 * (c₀.re / 4) = c₀.re / 2 := by ring
    refine ⟨c₀.re / 4, by positivity, fun c hcb => hre c (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hcb), g, hg, ?_, ?_⟩
    · rw [hr]
      filter_upwards with t c hcb
      have h1 : HasDerivAt (fun c : ℂ => (t : ℂ) ^ 2 + c ^ 2) (2 * c) c := by
        simpa using (hasDerivAt_pow 2 c).const_add ((t : ℂ) ^ 2)
      exact (h1.cpow_const (c := -(μ + 1)) (lorentz_mem_slitPlane (hre c hcb) t)).const_mul _
    · rw [hr]; exact Eventually.of_forall fun t c hcb => hgb c hcb t
  have hR : DifferentiableOn ℂ (fun c => c ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) *
      besselK (ν - μ) c) U := by
    refine DifferentiableOn.mul (fun c hc => ?_) (differentiableOn_besselK _)
    have : c ∈ slitPlane := by rw [mem_slitPlane_iff]; left; exact hc
    exact ((differentiableAt_id.cpow_const this).div_const _).differentiableWithinAt
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hUo)
    (hR.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [hU])
    (frequently_real_near_one fun x hx => integral_lorentzJ_real hν hμ hx) hc

/-! ### Conditional convergence -/

theorem intervalIntegrable_lorentzJ (μ : ℂ) {ν c : ℂ} (hν : -1 < ν.re) (hc : 0 < c.re) {R : ℝ}
    (hR : 0 ≤ R) : IntervalIntegrable (lorentzJ μ ν c) volume 0 R :=
  (intervalIntegrable_cpow_mul_besselJ (μ := ν + 1) (ρ := ν) (by simp; linarith)
    hR).mul_continuousOn (continuous_lorentz_cpow hc _).continuousOn

theorem integral_lorentzJ_by_parts (μ : ℂ) {ν c : ℂ} (hν : -1 < ν.re) (hc : 0 < c.re) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, lorentzJ μ ν c t =
      (R : ℂ) ^ (ν + 1) * besselJ (ν + 1) R * ((R : ℂ) ^ 2 + c ^ 2) ^ (-(μ + 1)) +
        2 * (μ + 1) * ∫ t in (0 : ℝ)..R, lorentzJ (μ + 1) (ν + 1) c t := by
  have h1 : 0 < ((ν + 1) + (ν + 1)).re := by simp; linarith
  have hd : ∀ t ∈ Ioo 0 R, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (ν + 1) * besselJ (ν + 1) t *
      ((t : ℂ) ^ 2 + c ^ 2) ^ (-(μ + 1)))
      (lorentzJ μ ν c t - 2 * (μ + 1) * lorentzJ (μ + 1) (ν + 1) c t) t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have hs := lorentz_mem_slitPlane hc t
    have hq0 := slitPlane_ne_zero hs
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2 + c ^ 2) (2 * (t : ℂ)) (t : ℂ) := by
      simpa using (hasDerivAt_pow 2 (t : ℂ)).add_const (c ^ 2)
    have h3 := (h2.cpow_const (c := -(μ + 1)) hs).comp_ofReal
    refine (((hasDerivAt_cpow_ofReal (ν + 1) ht.1).mul
      (hasDerivAt_besselJ_ofReal_sub (ν + 1) ht.1)).mul h3).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [lorentzJ, lorentzJ, add_sub_cancel_right,
      show -(μ + 1 + 1) = -(μ + 1) - 1 by ring, cpow_add (ν + 1) 1 ht0, cpow_one,
      cpow_add ν 1 ht0, cpow_one]
    field_simp
    ring
  have i1 := intervalIntegrable_lorentzJ μ hν hc hR
  have i2 := (intervalIntegrable_lorentzJ (μ + 1) (ν := ν + 1) (by simp; linarith) hc hR).const_mul
    (2 * (μ + 1))
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ν + 1) * besselJ (ν + 1) t *
      ((t : ℂ) ^ 2 + c ^ 2) ^ (-(μ + 1))) (Icc 0 R) :=
    (continuousOn_cpow_mul_besselJ_Icc h1 R).mul (continuous_lorentz_cpow hc _).continuousOn
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, ofReal_zero,
    cpow_mul_besselJ_zero h1, zero_mul, sub_zero] at this
  linear_combination this

theorem tendsto_integral_lorentzJ {μ ν c : ℂ} (hν : -1 < ν.re) (hμ : ν.re < 2 * μ.re + 3 / 2)
    (hc : 0 < c.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, lorentzJ μ ν c t) atTop
      (𝓝 (c ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) * besselK (ν - μ) c)) := by
  have hν1 : -1 < (ν + 1).re := by simp; linarith
  have hμ1 : (ν + 1).re < 2 * (μ + 1).re + 1 / 2 := by simp; linarith
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_lorentzJ hν1 hμ1 hc) tendsto_id
  rw [integral_lorentzJ hν1 hμ1 hc, show ν + 1 - (μ + 1) = ν - μ by ring] at h1
  -- the boundary term
  have h2 : Tendsto (fun R : ℝ => (R : ℂ) ^ (ν + 1) * besselJ (ν + 1) R *
      ((R : ℂ) ^ 2 + c ^ 2) ^ (-(μ + 1))) atTop (𝓝 0) := by
    obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow (ν + 1)
    obtain ⟨C, hC0, hC⟩ := exists_norm_lorentz_cpow_le hc (-(μ + 1))
    have hexp : 0 < 2 * μ.re + 3 / 2 - ν.re := by linarith
    obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t →
        (1 + t ^ 2) ^ (-(μ + 1)).re ≤ A * t ^ (2 * (-(μ + 1)).re) := by
      refine ⟨1 + 2 ^ (-(μ + 1)).re, by positivity, fun t ht => ?_⟩
      have ht0 : 0 < t := one_pos.trans_le ht
      have p : 0 < t ^ (2 * (-(μ + 1)).re) := by positivity
      rcases le_total (-(μ + 1)).re 0 with h | h
      · have := (one_add_sq_rpow_le h ht0).2
        have p2 : 0 < (2 : ℝ) ^ (-(μ + 1)).re := by positivity
        nlinarith
      · have h3 : (1 + t ^ 2) ^ (-(μ + 1)).re ≤ (2 * t ^ 2) ^ (-(μ + 1)).re :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) h
        rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_two, ← Real.rpow_mul ht0.le] at h3
        rw [Real.rpow_two] at h3
        nlinarith
    refine squeeze_zero_norm' (a := fun t : ℝ => K * C * A * t ^ (-(2 * μ.re + 3 / 2 - ν.re))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : 0 < t := one_pos.trans_le ht
      rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, add_re, one_re]
      have e : t ^ (-(2 * μ.re + 3 / 2 - ν.re)) =
          t ^ (ν.re + 1) * t ^ (-(1 / 2) : ℝ) * t ^ (2 * (-(μ + 1)).re) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; simp; ring
      rw [e]
      calc _ ≤ t ^ (ν.re + 1) * (K * t ^ (-(1 / 2) : ℝ)) *
            (C * (A * t ^ (2 * (-(μ + 1)).re))) := by
            gcongr
            · exact hK t ht
            · exact (hC c (Metric.mem_closedBall_self (by positivity)) t).trans
                (mul_le_mul_of_nonneg_left (hA t ht) hC0)
        _ = _ := by ring
    · simpa using (tendsto_rpow_neg_atTop hexp).const_mul (K * C * A)
  have h3 := h2.add (h1.const_mul (2 * (μ + 1)))
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (μ + 1)
  have hval : 0 + 2 * (μ + 1) * (c ^ (ν - μ) / (2 ^ (μ + 1) * Gamma (μ + 1 + 1)) *
      besselK (ν - μ) c) = c ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) * besselK (ν - μ) c := by
    have e' : ∀ x y w : ℂ, x / (y * w) = x * (y⁻¹ * w⁻¹) := fun x y w => by
      rw [div_eq_mul_inv, mul_inv]
    rw [e', e', hG, cpow_add _ _ two_ne_zero, cpow_one, mul_inv]
    ring
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact (integral_lorentzJ_by_parts μ hν hc hR).symm

/-! ### DLMF 10.22.46 -/

/-- **DLMF 10.22.46**: for `a > 0`, `ℜb > 0`, `−1 < ℜν < 2ℜμ + 3/2`,
`∫₀^∞ t^{ν+1}J_ν(at)/(t² + b²)^{μ+1}dt = a^μb^{ν−μ}/(2^μΓ(μ + 1))·K_{ν−μ}(ab)`
(the limit of `∫₀^R`). -/
theorem dlmf_10_22_46 {μ ν b : ℂ} {a : ℝ} (ha : 0 < a) (hb : 0 < b.re) (hν : -1 < ν.re)
    (hμ : ν.re < 2 * μ.re + 3 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (ν + 1) * besselJ ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2) ^ (μ + 1)) atTop
      (𝓝 ((a : ℂ) ^ μ * b ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) * besselK (ν - μ) (a * b))) := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hab : 0 < ((a : ℂ) * b).re := by rw [re_ofReal_mul]; positivity
  have h := ((tendsto_integral_lorentzJ hν hμ hab).comp (tendsto_id.const_mul_atTop ha)).const_mul
    ((a : ℂ) ^ (2 * μ - ν))
  have hval : (a : ℂ) ^ (2 * μ - ν) * (((a : ℂ) * b) ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) *
      besselK (ν - μ) (a * b)) =
      (a : ℂ) ^ μ * b ^ (ν - μ) / (2 ^ μ * Gamma (μ + 1)) * besselK (ν - μ) (a * b) := by
    rw [ofReal_pos_mul_cpow ha, show (a : ℂ) ^ μ = (a : ℂ) ^ (2 * μ - ν) * (a : ℂ) ^ (ν - μ) by
      rw [← cpow_add _ _ hac]; congr 1; ring]
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
    (fun s : ℝ => lorentzJ μ ν (a * b) s) ha.ne'
  rw [mul_zero] at hsub
  simp only [Function.comp, id]
  have e : ∀ t ∈ uIoc 0 R, lorentzJ μ ν (a * b) (a * t) = (a : ℂ) ^ (ν + 1 - 2 * (μ + 1)) *
      ((t : ℂ) ^ (ν + 1) * besselJ ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2) ^ (μ + 1)) := fun t ht => by
    rw [uIoc_of_le hR] at ht
    have ha2 : 0 < a ^ 2 := by positivity
    have e2 : (((a * t : ℝ) : ℂ)) ^ 2 + ((a : ℂ) * b) ^ 2 =
        ((a ^ 2 : ℝ) : ℂ) * ((t : ℂ) ^ 2 + b ^ 2) := by push_cast; ring
    have e3 : ((a ^ 2 : ℝ) : ℂ) ^ (-(μ + 1)) = (a : ℂ) ^ (-(2 * (μ + 1))) := by
      push_cast; rw [sq_cpow (by simpa using ha)]; congr 1; ring
    rw [lorentzJ, e2, ofReal_pos_mul_cpow ha2, e3, ofReal_mul, ofReal_pos_mul_cpow ha,
      cpow_neg ((t : ℂ) ^ 2 + b ^ 2), show ν + 1 - 2 * (μ + 1) = (ν + 1) + -(2 * (μ + 1)) by ring,
      cpow_add (ν + 1) (-(2 * (μ + 1))) hac]
    ring
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall e),
    intervalIntegral.integral_const_mul, real_smul] at hsub
  have hpow : (a : ℂ) ^ (2 * μ - ν) * ((a : ℂ) * (a : ℂ) ^ (ν + 1 - 2 * (μ + 1))) = 1 := by
    have h1 : (a : ℂ) * (a : ℂ) ^ (ν + 1 - 2 * (μ + 1)) = (a : ℂ) ^ (ν - 2 * μ) := by
      rw [show ν - 2 * μ = 1 + (ν + 1 - 2 * (μ + 1)) by ring, cpow_add _ _ hac, cpow_one]
    rw [h1, ← cpow_add _ _ hac, show 2 * μ - ν + (ν - 2 * μ) = 0 by ring, cpow_zero]
  have h4 : ∫ s in (0 : ℝ)..(a * R), lorentzJ μ ν (a * b) s = (a : ℂ) *
      ((a : ℂ) ^ (ν + 1 - 2 * (μ + 1)) * ∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (ν + 1) * besselJ ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2) ^ (μ + 1)) := by
    rw [hsub]; push_cast; field_simp
  rw [h4]
  linear_combination (∫ t in (0 : ℝ)..R,
        (t : ℂ) ^ (ν + 1) * besselJ ν (a * t) / ((t : ℂ) ^ 2 + b ^ 2) ^ (μ + 1)) * hpow

end Azurite.DLMF
