/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter5.Section12Holo
public import Azurite.Texts.DLMF.Chapter1.Section10
public import Azurite.Texts.DLMF.Chapter8.Section15

@[expose] public section

/-!
# Olver's hypergeometric function `𝐅(a, b; c; z)` on the cut plane

`𝐅(a, b; c; z) = ∑ (a)_n(b)_n z^n/(Γ(c + n)n!)` for `|z| < 1` (DLMF 15.2.2), and by analytic
continuation on `ℂ ∖ [1, ∞)` (`hyp2F1Reg`). The continuation exists for all parameters
(`exists_hyp2F1Reg`): Euler's integral 15.6.1 for `ℜc > ℜb > 0`, then
`𝐅(c) = c𝐅(c + 1) + z𝐅′(c + 1)` and
`(c − b − 1)𝐅(b) = z(1 − z)𝐅′(b + 1) + (c − b − 1 − az)𝐅(b + 1)` lower `c` and `b`.
`pfaff_near_zero` is Pfaff's transformation 15.8.1 for small `z`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The series -/

theorem hasSum_of_eq {f g : ℕ → ℂ} {s t : ℂ} (h : HasSum f s) (hfg : ∀ n, g n = f n)
    (hst : t = s) : HasSum g t := by rw [hst]; exact h.congr_fun hfg

/-- `(a)_n(b)_n/(n! Γ(c + n))`. -/
noncomputable def hypRegCoeff (a b c : ℂ) (n : ℕ) : ℂ :=
  riseProd a n * riseProd b n / (n ! * Gamma (c + n))

/-- **DLMF 15.2.2**: `𝐅(a, b; c; z)` as a series, `|z| < 1`. -/
noncomputable def hypRegSeries (a b c z : ℂ) : ℂ := ∑' n : ℕ, hypRegCoeff a b c n * z ^ n

theorem hypRegCoeff_succ (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (c + n) * hypRegCoeff a b c (n + 1) =
      (a + n) * (b + n) * hypRegCoeff a b c n := by
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + n)
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have e : ∀ x y z : ℂ, x / (y * z) = x * (y⁻¹ * z⁻¹) := fun x y z => by
    rw [div_eq_mul_inv, mul_inv]
  rw [hypRegCoeff, hypRegCoeff, e, e, hG, riseProd_succ, riseProd_succ, Nat.factorial_succ,
    show c + ((n + 1 : ℕ) : ℂ) = c + n + 1 by push_cast; ring]
  push_cast
  field_simp

theorem summable_norm_hypReg (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖hypRegCoeff a b c n * z ^ n‖ := by
  have t1 : ∀ x y : ℂ, Tendsto (fun n : ℕ => (x + n) / (y + n)) atTop (𝓝 1) := fun x y => by
    have := tendsto_add_mul_div_add_mul_atTop_nhds x y (1 : ℂ) (d := (1 : ℂ)) one_ne_zero
    simpa using this
  have t2 : Tendsto (fun n : ℕ => ‖(a + n) / (1 + n) * ((b + n) / (c + n)) * z‖) atTop (𝓝 ‖z‖) := by
    have := (((t1 a 1).mul (t1 b c)).mul_const z).norm
    simpa using this
  obtain ⟨r, hr1, hr2⟩ := exists_between hz
  have hne : ∀ᶠ n : ℕ in atTop, c + n ≠ 0 := by
    filter_upwards [eventually_gt_atTop ⌈‖c‖⌉₊] with n hn h0
    have h1 : c = -(n : ℂ) := by linear_combination h0
    have h2 : ‖c‖ = n := by rw [h1, norm_neg, Complex.norm_natCast]
    have := (Nat.le_ceil ‖c‖)
    rw [h2] at this
    have h3 : (⌈(n : ℝ)⌉₊ : ℕ) = n := Nat.ceil_natCast n
    rw [h2, h3] at hn; exact lt_irrefl _ hn
  refine (summable_of_ratio_norm_eventually_le (f := fun n => hypRegCoeff a b c n * z ^ n) hr2
    ?_).norm
  filter_upwards [t2.eventually_le_const hr1, hne] with n hn hcn
  have hn1 : (1 : ℂ) + n ≠ 0 := by rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n
  have hrec := hypRegCoeff_succ a b c n
  have e : hypRegCoeff a b c (n + 1) * z ^ (n + 1) =
      ((a + n) / (1 + n) * ((b + n) / (c + n)) * z) * (hypRegCoeff a b c n * z ^ n) := by
    have : hypRegCoeff a b c (n + 1) = (a + n) * (b + n) * hypRegCoeff a b c n /
        ((1 + n) * (c + n)) := by
      rw [eq_div_iff (mul_ne_zero hn1 hcn), ← hrec]; ring
    rw [this, pow_succ]; field_simp
  rw [e, norm_mul]
  gcongr

theorem hasSum_hypRegSeries (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => hypRegCoeff a b c n * z ^ n) (hypRegSeries a b c z) :=
  (summable_norm_hypReg a b c hz).of_norm.hasSum

theorem riseProd_succ_left (a : ℂ) (n : ℕ) : riseProd a (n + 1) = a * riseProd (a + 1) n := by
  have := riseProd_add a 1 n
  rw [add_comm 1 n] at this
  rw [this]; simp [riseProd]

theorem nat_mul_hypRegCoeff (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * hypRegCoeff a b c (n + 1) = a * b * hypRegCoeff (a + 1) (b + 1) (c + 1) n := by
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [hypRegCoeff, hypRegCoeff, riseProd_succ_left, riseProd_succ_left, Nat.factorial_succ,
    show c + ((n + 1 : ℕ) : ℂ) = c + 1 + n by push_cast; ring]
  push_cast
  rw [mul_div_assoc', mul_assoc ((n : ℂ) + 1), mul_div_mul_left _ _ hn1]; ring

/-- `𝐅′(a, b; c; z) = ab𝐅(a + 1, b + 1; c + 1; z)` for `|z| < 1`. -/
theorem hasDerivAt_hypRegSeries (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (hypRegSeries a b c) (a * b * hypRegSeries (a + 1) (b + 1) (c + 1) z) z := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hr1.le
  have hsr := summable_norm_hypReg (a + 1) (b + 1) (c + 1) (z := (r : ℂ))
    (by rwa [norm_real, Real.norm_of_nonneg hr0])
  have hu : Summable fun n : ℕ => ‖(n : ℂ) * hypRegCoeff a b c n‖ * r ^ (n - 1) := by
    refine (summable_nat_add_iff 1).1 ((hsr.mul_left ‖a * b‖).congr fun n => ?_)
    rw [Nat.cast_succ, nat_mul_hypRegCoeff, Nat.add_sub_cancel, norm_mul (a * b),
      norm_mul (hypRegCoeff _ _ _ n), norm_pow, norm_real, Real.norm_of_nonneg hr0]; ring
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (g := fun n w => hypRegCoeff a b c n * w ^ n)
    (g' := fun n w => hypRegCoeff a b c n * ((n : ℂ) * w ^ (n - 1)))
    (fun n w _ => (hasDerivAt_pow n w).const_mul _) (fun n w hw => by
      rw [show hypRegCoeff a b c n * ((n : ℂ) * w ^ (n - 1)) =
        ((n : ℂ) * hypRegCoeff a b c n) * w ^ (n - 1) by ring, norm_mul, norm_pow]
      gcongr
      exact (mem_ball_zero_iff.1 hw).le)
    (mem_ball_zero_iff.2 hr1) (summable_norm_hypReg a b c hz).of_norm (mem_ball_zero_iff.2 hr1)
  refine h.congr_deriv ?_
  have hs : Summable fun n : ℕ => hypRegCoeff a b c n * ((n : ℂ) * z ^ (n - 1)) := by
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [show hypRegCoeff a b c n * ((n : ℂ) * z ^ (n - 1)) =
      ((n : ℂ) * hypRegCoeff a b c n) * z ^ (n - 1) by ring, norm_mul, norm_pow]
    gcongr
  rw [hs.tsum_eq_zero_add, hypRegSeries, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun n => ?_
  have := nat_mul_hypRegCoeff a b c n
  push_cast
  linear_combination z ^ n * this

/-- `z𝐅′(z) = ∑ n h_n z^n`. -/
theorem hasSum_nat_mul_hypReg (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (n : ℂ) * hypRegCoeff a b c n * z ^ n)
      (z * deriv (hypRegSeries a b c) z) := by
  rw [(hasDerivAt_hypRegSeries a b c hz).deriv, ← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hasSum_of_eq ((hasSum_hypRegSeries (a + 1) (b + 1) (c + 1) hz).mul_left (z * (a * b)))
    (fun n => ?_) ?_
  · have := nat_mul_hypRegCoeff a b c n
    rw [pow_succ]; push_cast
    linear_combination z ^ n * z * this
  · ring

/-! ### Analytic continuation -/

/-- The cut plane `ℂ ∖ [1, ∞)`. -/
def cutOne : Set ℂ := {z | 1 - z ∈ slitPlane}

theorem isOpen_cutOne : IsOpen cutOne := isOpen_slitPlane.preimage (by fun_prop)

theorem mem_cutOne_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : z ∈ cutOne := by
  change 1 - z ∈ slitPlane
  rw [mem_slitPlane_iff]; left
  rw [sub_re, one_re]; linarith [(abs_le.1 (abs_re_le_norm z)).2]

theorem mul_mem_cutOne {z : ℂ} (hz : z ∈ cutOne) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    z * t ∈ cutOne := by
  change 1 - z * t ∈ slitPlane
  change 1 - z ∈ slitPlane at hz
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, re_mul_ofReal, im_mul_ofReal, ne_eq,
    neg_eq_zero, mul_eq_zero] at hz ⊢
  rcases eq_or_lt_of_le h0 with rfl | ht
  · left; simp
  · rcases hz with h | h
    · left; nlinarith
    · right; push Not; exact ⟨h, ht.ne'⟩

theorem isPreconnected_cutOne : IsPreconnected cutOne := by
  have h : StarConvex ℝ (0 : ℂ) cutOne := by
    intro z hz a b ha hb hab
    have := mul_mem_cutOne hz hb (by linarith)
    rw [smul_zero, zero_add, real_smul, mul_comm]; exact this
  exact (h.isPathConnected (mem_cutOne_of_norm_lt (by simp))).isConnected.isPreconnected

/-- `F` continues the series `𝐅(a, b; c; ·)` analytically to the cut plane. -/
def IsHypRegCont (a b c : ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F cutOne ∧ ∀ z, ‖z‖ < 1 → F z = hypRegSeries a b c z

theorem IsHypRegCont.unique {a b c : ℂ} {F G : ℂ → ℂ} (hF : IsHypRegCont a b c F)
    (hG : IsHypRegCont a b c G) : EqOn F G cutOne := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hF.1.analyticOnNhd isOpen_cutOne)
    (hG.1.analyticOnNhd isOpen_cutOne) isPreconnected_cutOne
    (mem_cutOne_of_norm_lt (z := 0) (by simp)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  rw [hF.2 z hz', hG.2 z hz']

theorem IsHypRegCont.deriv_eq {a b c : ℂ} {F : ℂ → ℂ} (hF : IsHypRegCont a b c F) {z : ℂ}
    (hz : ‖z‖ < 1) : deriv F z = deriv (hypRegSeries a b c) z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
  exact hF.2 w (mem_ball_zero_iff.1 hw)

theorem IsHypRegCont.deriv_differentiableOn {a b c : ℂ} {F : ℂ → ℂ} (hF : IsHypRegCont a b c F) :
    DifferentiableOn ℂ (deriv F) cutOne := hF.1.deriv isOpen_cutOne

/-- Lowering `c`: `𝐅(a, b; c) = c𝐅(a, b; c + 1) + z𝐅′(a, b; c + 1)`. -/
theorem IsHypRegCont.lower_c {a b c : ℂ} {F : ℂ → ℂ} (hF : IsHypRegCont a b (c + 1) F) :
    IsHypRegCont a b c fun z => c * F z + z * deriv F z := by
  refine ⟨(hF.1.const_mul c).add (differentiableOn_id.mul hF.deriv_differentiableOn),
    fun z hz => ?_⟩
  simp only
  rw [hF.2 z hz, hF.deriv_eq hz]
  refine ((((hasSum_hypRegSeries a b (c + 1) hz).mul_left c).add
    (hasSum_nat_mul_hypReg a b (c + 1) hz)).congr_fun fun n => ?_).tsum_eq.symm
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + n)
  have e : ∀ x y z : ℂ, x / (y * z) = x * (y⁻¹ * z⁻¹) := fun x y z => by
    rw [div_eq_mul_inv, mul_inv]
  rw [hypRegCoeff, hypRegCoeff, e, e, hG, show c + 1 + (n : ℂ) = c + n + 1 by ring]
  ring

theorem hypRegCoeff_lower_b (a b c : ℂ) (n : ℕ) :
    (c - b - 1) * hypRegCoeff a b c (n + 1) =
      ((n : ℂ) + c - b) * hypRegCoeff a (b + 1) c (n + 1) -
        (a + n) * hypRegCoeff a (b + 1) c n := by
  have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c + n)
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have e : ∀ x y z : ℂ, x / (y * z) = x * (y⁻¹ * z⁻¹) := fun x y z => by
    rw [div_eq_mul_inv, mul_inv]
  rw [hypRegCoeff, hypRegCoeff, hypRegCoeff, e, e, e, hG, riseProd_succ a, riseProd_succ (b + 1),
    riseProd_succ_left b, Nat.factorial_succ,
    show c + ((n + 1 : ℕ) : ℂ) = c + n + 1 by push_cast; ring]
  push_cast
  field_simp
  ring

/-- Lowering `b`: `(c − b − 1)𝐅(b) = z(1 − z)𝐅′(b + 1) + (c − b − 1 − az)𝐅(b + 1)`. -/
theorem IsHypRegCont.lower_b {a b c : ℂ} {F : ℂ → ℂ} (hF : IsHypRegCont a (b + 1) c F)
    (hc : c - b - 1 ≠ 0) :
    IsHypRegCont a b c fun z =>
      (z * (1 - z) * deriv F z + (c - b - 1 - a * z) * F z) / (c - b - 1) := by
  refine ⟨((((by fun_prop : Differentiable ℂ fun z : ℂ => z * (1 - z)).differentiableOn.mul
    hF.deriv_differentiableOn).add ((by fun_prop : Differentiable ℂ fun z : ℂ =>
      c - b - 1 - a * z).differentiableOn.mul hF.1)).div_const _), fun z hz => ?_⟩
  simp only
  rw [hF.2 z hz, hF.deriv_eq hz, div_eq_iff hc]
  have h1 := hasSum_nat_mul_hypReg a (b + 1) c hz
  have h2 := hasSum_hypRegSeries a (b + 1) c hz
  have h3 := (hasSum_hypRegSeries a b c hz).mul_right (c - b - 1)
  refine HasSum.unique ?_ h3
  rw [← hasSum_nat_add_iff' 1]
  have h4 := (hasSum_nat_add_iff' 1).2 (h1.add (h2.mul_left (c - b - 1)))
  have h5 := (h1.add (h2.mul_left a)).mul_left z
  refine hasSum_of_eq (h4.sub h5) (fun n => ?_) ?_
  · have := hypRegCoeff_lower_b a b c n
    rw [pow_succ]; push_cast
    linear_combination z ^ n * z * this
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
    have e : hypRegCoeff a (b + 1) c 0 = hypRegCoeff a b c 0 := by simp [hypRegCoeff, riseProd]
    rw [e]; ring

/-! ### Euler's integral -/

theorem ascPochhammer_eval_eq_riseProd (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval a = riseProd a n := by
  induction n with
  | zero => simp [riseProd]
  | succ n ih => rw [ascPochhammer_succ_eval, ih, riseProd_succ]

theorem riseProd_one (n : ℕ) : riseProd 1 n = (n ! : ℂ) := by
  have := Gamma_add_nat_eq_riseProd (s := 1) (by simp) n
  rw [Gamma_one, one_mul, add_comm, Complex.Gamma_nat_eq_factorial] at this
  exact this.symm

theorem hypRegCoeff_one_one (a : ℂ) (n : ℕ) : hypRegCoeff a 1 1 n = riseProd a n / n ! := by
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hypRegCoeff, riseProd_one, add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial]
  field_simp

/-- The binomial series `(1 − z)^{−a} = ∑ (a)_n z^n/n!`. -/
theorem hasSum_one_sub_cpow (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => riseProd a n / n ! * z ^ n) ((1 - z) ^ (-a)) :=
  (dlmf_1_10_4 a hz).1.congr_fun fun n => by rw [ascPochhammer_eval_eq_riseProd]

/-- The weight `t^{b−1}(1 − t)^{d−1}` of Euler's integral. -/
noncomputable def eulerWeight (b d : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (d - 1)

theorem integrableOn_eulerWeight {b d : ℂ} (hb : 0 < b.re) (hd : 0 < d.re) :
    IntegrableOn (eulerWeight b d) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (betaIntegral_convergent hb hd)

/-- **DLMF 15.6.1** (Euler's integral), `ℜc > ℜb > 0`. -/
theorem isHypRegCont_euler {a b c : ℂ} (hb : 0 < b.re) (hc : b.re < c.re) :
    IsHypRegCont a b c fun z => (Gamma b * Gamma (c - b))⁻¹ * ∫ t in Ioo (0 : ℝ) 1,
      eulerWeight b (c - b) t * (1 - z * t) ^ (-a) := by
  set d := c - b with hdd
  have hd : 0 < d.re := by rw [hdd, sub_re]; linarith
  have hw := integrableOn_eulerWeight hb hd
  have hpow : ∀ (e : ℂ), ∀ z ∈ cutOne, ContinuousOn (fun t : ℝ => (1 - z * (t : ℂ)) ^ e)
      (Ioo 0 1) := fun e z hz t ht =>
    ((by fun_prop : ContinuousAt (fun t : ℝ => 1 - z * (t : ℂ)) t).cpow continuousAt_const
      (mul_mem_cutOne hz ht.1.le ht.2.le)).continuousWithinAt
  refine ⟨?_, fun z hz => ?_⟩
  · refine DifferentiableOn.const_mul ?_ _
    refine differentiableOn_integral_of_holo
      (F' := fun z t => eulerWeight b d t * (-a * (1 - z * t) ^ (-a - 1) * -(t : ℂ)))
      (fun z hz => hw.aestronglyMeasurable.mul
        ((hpow (-a) z hz).aestronglyMeasurable measurableSet_Ioo))
      (fun z hz => hw.aestronglyMeasurable.mul (((continuousOn_const.mul
        (hpow (-a - 1) z hz)).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioo)) ?_
    intro z₀ hz₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_cutOne z₀ hz₀
    have hsub : Metric.closedBall z₀ (2 * (ε / 4)) ⊆ cutOne :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hcomp : IsCompact (Metric.closedBall z₀ (2 * (ε / 4)) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (f := fun p : ℂ × ℝ => (1 - p.1 * (p.2 : ℂ)) ^ (-a)) (fun p hp =>
        ((by fun_prop : ContinuousAt (fun p : ℂ × ℝ => 1 - p.1 * (p.2 : ℂ)) p).cpow continuousAt_const
          (mul_mem_cutOne (hsub hp.1) hp.2.1 hp.2.2)).continuousWithinAt)
    refine ⟨ε / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball,
      fun t => ‖eulerWeight b d t‖ * M, hw.norm.mul_const M, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      have h1 : HasDerivAt (fun z : ℂ => 1 - z * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).const_sub 1
      exact (h1.cpow_const (c := -a) (mul_mem_cutOne (hsub hz) ht.1.le ht.2.le)).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (z, t) ⟨hz, ht.1.le, ht.2.le⟩) (norm_nonneg _)
  · -- the series
    set G : ℕ → ℝ → ℂ := fun n t => eulerWeight b d t * (riseProd a n / n ! * (z * t) ^ n) with hG
    have hzt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖z * (t : ℂ)‖ ≤ ‖z‖ := fun t ht => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) ht.2.le
    have hGn : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖G n t‖ ≤ ‖hypRegCoeff a 1 1 n * z ^ n‖ *
        ‖eulerWeight b d t‖ := fun n t ht => by
      simp only [hG]
      rw [hypRegCoeff_one_one, norm_mul, norm_mul _ ((z * (t : ℂ)) ^ n), norm_mul _ (z ^ n),
        norm_pow, norm_pow, mul_comm]
      gcongr
      exact hzt t ht
    have hGi : ∀ n, Integrable (G n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n =>
      (hw.norm.const_mul ‖hypRegCoeff a 1 1 n * z ^ n‖).mono' (hw.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ => riseProd a n / n ! * (z * (t : ℂ)) ^ n
          ).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => hGn n t ht)
    have hsum : Summable fun n => ∫ t in Ioo (0 : ℝ) 1, ‖G n t‖ := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) ((summable_norm_hypReg a 1 1 hz).mul_right
          (∫ t in Ioo (0 : ℝ) 1, ‖eulerWeight b d t‖))
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hGi n).norm (hw.norm.const_mul _) measurableSet_Ioo
        fun t ht => hGn n t ht
    have h1 := hasSum_integral_of_summable_integral_norm hGi hsum
    have h2 : ∫ t in Ioo (0 : ℝ) 1, ∑' n, G n t =
        ∫ t in Ioo (0 : ℝ) 1, eulerWeight b d t * (1 - z * t) ^ (-a) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        ((hasSum_one_sub_cpow a ((hzt t ht).trans_lt hz)).mul_left _).tsum_eq
    rw [h2] at h1
    beta_reduce
    rw [← (h1.mul_left (Gamma b * Gamma d)⁻¹).tsum_eq, hypRegSeries]
    refine tsum_congr fun n => ?_
    have hbn : 0 < (b + n).re := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp; linarith
    have hB := Gamma_mul_Gamma_eq_betaIntegral hbn hd
    have hGv : ∫ t in Ioo (0 : ℝ) 1, G n t =
        riseProd a n / n ! * z ^ n * betaIntegral (b + n) d := by
      rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
      simp only [hG, eulerWeight]
      rw [show b + (n : ℂ) - 1 = b - 1 + n by ring, cpow_add _ _ ht0, cpow_natCast, mul_pow]; ring
    have g1 := Gamma_ne_zero_of_re_pos hb
    have g2 := Gamma_ne_zero_of_re_pos hd
    have hcn : b + n + d = c + n := by rw [hdd]; ring
    have g3 : Gamma (c + n) ≠ 0 := by
      rw [← hcn]; exact Gamma_ne_zero_of_re_pos (by rw [add_re]; linarith)
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [hcn, Gamma_add_nat_eq_riseProd hb] at hB
    rw [hGv, hypRegCoeff]
    have hB' : betaIntegral (b + n) d = Gamma b * riseProd b n * Gamma d / Gamma (c + n) := by
      rw [hB]; field_simp
    rw [hB']; field_simp

theorem exists_isHypRegCont_of_re_pos (a : ℂ) {b : ℂ} (hb : 0 < b.re) (c : ℂ) :
    ∃ F, IsHypRegCont a b c F := by
  have key : ∀ N : ℕ, ∀ c : ℂ, b.re < c.re + N → ∃ F, IsHypRegCont a b c F := by
    intro N
    induction N with
    | zero => intro c hc; exact ⟨_, isHypRegCont_euler hb (by simpa using hc)⟩
    | succ N ih =>
      intro c hc
      obtain ⟨F, hF⟩ := ih (c + 1) (by push_cast at hc; simp; linarith)
      exact ⟨_, hF.lower_c⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (b.re - c.re)
  exact key N c (by linarith)

/-- The analytic continuation of `𝐅(a, b; c; ·)` to `ℂ ∖ [1, ∞)` exists for all parameters. -/
theorem exists_isHypRegCont (a b c : ℂ) : ∃ F, IsHypRegCont a b c F := by
  have key : ∀ N : ℕ, ∀ b c : ℂ, 0 < b.re + N → ∃ F, IsHypRegCont a b c F := by
    intro N
    induction N with
    | zero => intro b c hb; exact exists_isHypRegCont_of_re_pos a (by simpa using hb) c
    | succ N ih =>
      intro b c hb
      have hb1 : 0 < (b + 1).re + N := by push_cast at hb; simp; linarith
      by_cases hc : c - b - 1 = 0
      · obtain ⟨F, hF⟩ := ih (b + 1) (c + 1) hb1
        have hc' : c + 1 - b - 1 ≠ 0 := by
          rw [show c + 1 - b - 1 = (c - b - 1) + 1 by ring, hc, zero_add]; exact one_ne_zero
        exact ⟨_, (hF.lower_b hc').lower_c⟩
      · obtain ⟨F, hF⟩ := ih (b + 1) c hb1
        exact ⟨_, hF.lower_b hc⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (-b.re)
  exact key N b c (by linarith)

/-- **DLMF 15.2.2**: Olver's hypergeometric function `𝐅(a, b; c; z)`, the principal branch: the
analytic continuation of the series to `ℂ ∖ [1, ∞)`. (Its values on `[1, ∞)` are not specified.) -/
noncomputable def hyp2F1Reg (a b c : ℂ) : ℂ → ℂ := Classical.choose (exists_isHypRegCont a b c)

theorem isHypRegCont_hyp2F1Reg (a b c : ℂ) : IsHypRegCont a b c (hyp2F1Reg a b c) :=
  Classical.choose_spec (exists_isHypRegCont a b c)

theorem hyp2F1Reg_eq_series (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    hyp2F1Reg a b c z = hypRegSeries a b c z := (isHypRegCont_hyp2F1Reg a b c).2 z hz

theorem differentiableOn_hyp2F1Reg (a b c : ℂ) : DifferentiableOn ℂ (hyp2F1Reg a b c) cutOne :=
  (isHypRegCont_hyp2F1Reg a b c).1

/-! ### Pfaff's transformation near `0` -/

/-- **DLMF 15.8.1** (first form) for small `z`:
`𝐅(a, b; c; z) = (1 − z)^{−a}𝐅(a, c − b; c; z/(z − 1))`. -/
theorem pfaff_near_zero (a b c : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∀ z : ℂ, ‖z‖ < ρ →
    hypRegSeries a b c z = (1 - z) ^ (-a) * hypRegSeries a (c - b) c (z / (z - 1)) := by
  set M := max 1 ‖a‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by positivity
  -- `(c − b)_k/Γ(c + k)` grows at most geometrically
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ k : ℕ, ‖riseProd (c - b) k / Gamma (c + k)‖ ≤ D * 2 ^ k := by
    have hs := summable_norm_hypReg 1 (c - b) c (z := ((1 / 2 : ℝ) : ℂ))
      (by rw [norm_real]; norm_num)
    set T := ∑' k, ‖hypRegCoeff 1 (c - b) c k * ((1 / 2 : ℝ) : ℂ) ^ k‖
    refine ⟨T, fun k => ?_⟩
    have h1 : ‖hypRegCoeff 1 (c - b) c k * ((1 / 2 : ℝ) : ℂ) ^ k‖ ≤ T :=
      hs.le_tsum k (fun _ _ => norm_nonneg _)
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have e : hypRegCoeff 1 (c - b) c k = riseProd (c - b) k / Gamma (c + k) := by
      rw [hypRegCoeff, riseProd_one, mul_div_mul_left _ _ hk]
    rw [e, norm_mul, norm_pow, norm_real, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, one_div, inv_pow,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
    exact h1
  have hD0 : 0 ≤ D := by have := (norm_nonneg _).trans (hD 0); simpa using this
  refine ⟨1 / (8 * M), by positivity, by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith, fun z hz => ?_⟩
  have hzM : 8 * M * ‖z‖ < 1 := by rw [lt_div_iff₀ (by positivity)] at hz; linarith
  have hz4 : ‖z‖ < 1 / 4 := by nlinarith [norm_nonneg z]
  have hz1 : ‖z‖ < 1 := by linarith
  have h1z : 1 - z ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this, norm_one] at hz1; exact lt_irrefl _ hz1
  have h1z' : z - 1 ≠ 0 := fun h => h1z (by linear_combination -h)
  have hq : ‖z / (z - 1)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h1z')]
    have := norm_sub_norm_le 1 z
    rw [norm_one, norm_sub_rev] at this
    linarith
  set G : ℕ × ℕ → ℂ := fun p => hypRegCoeff a (c - b) c p.1 * (-z) ^ p.1 *
    (riseProd (a + p.1) p.2 / p.2 ! * z ^ p.2) with hG
  have hGs : Summable G := by
    have s1 : Summable fun k : ℕ => (4 * M * ‖z‖) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg z])
    have s2 : Summable fun k : ℕ => (2 * M * ‖z‖) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg z])
    refine Summable.of_norm_bounded ((s1.mul_of_nonneg s2 (fun _ => by positivity)
      (fun _ => by positivity)).mul_left D) fun p => ?_
    obtain ⟨k, j⟩ := p
    have hkf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hjf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    have e : G (k, j) = riseProd a (k + j) / (k ! * j !) *
        (riseProd (c - b) k / Gamma (c + k)) * ((-z) ^ k * z ^ j) := by
      simp only [hG]; rw [hypRegCoeff, riseProd_add]
      have e' : ∀ x y w : ℂ, x / (y * w) = x * (y⁻¹ * w⁻¹) := fun x y w => by
        rw [div_eq_mul_inv, mul_inv]
      rw [e', e', div_eq_mul_inv, div_eq_mul_inv]; ring
    have h2 : ‖riseProd a (k + j) / (k ! * j ! : ℂ)‖ ≤ (2 * M) ^ (k + j) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (by positivity)]
      have hch : ((k + j)! : ℝ) ≤ 2 ^ (k + j) * (k ! * j !) := by
        have h3 := Nat.add_choose_mul_factorial_mul_factorial k j
        have h4 : (k + j).choose j ≤ 2 ^ (k + j) := Nat.choose_le_two_pow _ _
        have h5 : (k + j)! ≤ 2 ^ (k + j) * (k ! * j !) := by
          rw [← h3, mul_assoc]; exact Nat.mul_le_mul_right _ h4
        exact_mod_cast h5
      calc _ ≤ M ^ (k + j) * (k + j)! := norm_riseProd_le a (k + j)
        _ ≤ M ^ (k + j) * (2 ^ (k + j) * (k ! * j !)) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
    calc _ ≤ (2 * M) ^ (k + j) * (D * 2 ^ k) * (‖z‖ ^ k * ‖z‖ ^ j) := by gcongr; exact hD k
      _ = _ := by
        simp only
        rw [pow_add, show 4 * M * ‖z‖ = 2 * M * 2 * ‖z‖ by ring, mul_pow (2 * M * 2),
          mul_pow (2 * M) 2, mul_pow (2 * M) ‖z‖]; ring
  have hR : (1 - z) ^ (-a) * hypRegSeries a (c - b) c (z / (z - 1)) =
      ∑' k, ∑' j, G (k, j) := by
    rw [hypRegSeries, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hG]
    rw [tsum_mul_left, (hasSum_one_sub_cpow (a + k) hz1).tsum_eq,
      show -(a + (k : ℂ)) = -a - k by ring, cpow_sub _ _ h1z, cpow_natCast,
      show z / (z - 1) = -z / (1 - z) by rw [div_eq_div_iff h1z' h1z]; ring, div_pow]
    ring
  rw [hR, tsum_tsum_eq_tsum_antidiagonal hGs, hypRegSeries]
  refine tsum_congr fun n => ?_
  have hcv := chu_vandermonde (c - b) c n
  rw [show c - (c - b) = b by ring] at hcv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hypRegCoeff, ← hcv, Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hGi := inv_Gamma_eq_riseProd (c + k) j
  rw [show c + (k : ℂ) + (j : ℂ) = c + ((k + j : ℕ) : ℂ) by push_cast; ring] at hGi
  have hch : ((k + j).choose k : ℂ) = (k + j)! / (k ! * j !) := by
    rw [Nat.cast_choose ℂ hkn, Nat.add_sub_cancel_left]
  have hn : ((k + j)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + j)
  have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hj0 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have e' : ∀ x y w : ℂ, x / (y * w) = x * (y⁻¹ * w⁻¹) := fun x y w => by
    rw [div_eq_mul_inv, mul_inv]
  simp only [hG, Nat.add_sub_cancel_left]
  rw [hypRegCoeff, hch, e' _ _ (Gamma _), e' _ _ (Gamma _), hGi, riseProd_add a k j, pow_add,
    neg_pow z k]
  field_simp

end Azurite.DLMF
