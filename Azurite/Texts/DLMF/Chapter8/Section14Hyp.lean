/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section14
public import Azurite.Texts.DLMF.Chapter1.Section10
public import Azurite.Texts.DLMF.Chapter2.Section11Terminant
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-!
# DLMF §8.14: the integrals 8.14.5 and 8.14.6 with Gauss's hypergeometric function

`F(a, b; c; z)` is Mathlib's `₂F₁` (the series 15.2.1 in `|z| < 1`).

* `eulerHypF β α z = β ∫₀¹ v^{β−1} (1 − z(1 − v))^{−α} dv` (Euler's integral 15.6.1);
  `eulerHypF_eq`: `= F(1, α; 1 + β; z)` for `|z| < 1` (termwise, binomial series + Beta integral);
  `differentiableOn_eulerHypF`: holomorphic in `ℜz < 1` (differentiation under the integral);
* `hyp_one_contiguous`: `F(1, α; 1 + b; z) = 1 + (αz/(1 + b)) F(1, α + 1; 2 + b; z)`;
* **`dlmf_8_14_5`** (all `b ≠ 0, −1, −2, …`, with `γ(b, x) = Γ(b) − Γ(b, x)`; by induction with
  `γ(b + 1, x) = bγ(b, x) − x^b e^{−x}` from the case `ℜb > 0`, `dlmf_8_14_5_pos`);
* **`dlmf_8_14_6`** on the full range `ℜs > −1`, where `s/(1 + s)` may leave the unit disk: for
  every `F` holomorphic in `ℜz < 1` that agrees with `₂F₁` on the disk (identity theorem;
  `exists_hyp_continuation`); `dlmf_8_14_6_series` for `ℜs > −1/2`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Euler's integral for `F(1, α; 1 + β; z)` -/

/-- Euler's integral (DLMF 15.6.1 with `(a, b, c) = (α, 1, 1 + β)`, after `t = 1 − v`):
`β ∫₀¹ v^{β−1} (1 − z(1 − v))^{−α} dv`. -/
noncomputable def eulerHypF (β α z : ℂ) : ℂ :=
  β * ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (β - 1) * (1 - z * (1 - v)) ^ (-α)

theorem norm_mul_one_sub_lt {z : ℂ} (hz : ‖z‖ < 1) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ‖z * (1 - (v : ℂ))‖ < 1 := by
  rw [norm_mul, show (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith [hv.2])]
  nlinarith [norm_nonneg z, hv.1]

theorem integral_Ioo_cpow_mul_one_sub_pow {β : ℂ} (hβ : 0 < β.re) (n : ℕ) :
    ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (β - 1) * (1 - (v : ℂ)) ^ n =
      Gamma β * n ! / Gamma (β + 1 + n) := by
  have hB := Gamma_mul_Gamma_eq_betaIntegral hβ (t := (n : ℂ) + 1) (by simp; positivity)
  have hG : Gamma (β + ((n : ℂ) + 1)) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; positivity)
  rw [integral_Ioo_eq_interval, show Gamma β * n ! / Gamma (β + 1 + n) =
    Complex.betaIntegral β ((n : ℂ) + 1) by
      rw [show (n ! : ℂ) = Gamma ((n : ℂ) + 1) by rw [Gamma_nat_eq_factorial],
        show β + 1 + n = β + ((n : ℂ) + 1) by ring, hB]
      field_simp, Complex.betaIntegral]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [add_sub_cancel_right, cpow_natCast]

/-- **Euler's integral = the series** (`ℜβ > 0`, `|z| < 1`):
`β ∫₀¹ v^{β−1} (1 − z(1 − v))^{−α} dv = F(1, α; 1 + β; z)`. -/
theorem eulerHypF_eq {β α z : ℂ} (hβ : 0 < β.re) (hz : ‖z‖ < 1) :
    eulerHypF β α z = ₂F₁ 1 α (1 + β) z := by
  set c : ℕ → ℂ := fun n => (ascPochhammer ℂ n).eval α / n ! with hc
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff,
      ← NNReal.coe_lt_coe]
    simpa using hz
  have hP := one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α
  have hsum : Summable fun n => ‖c n * z ^ n‖ := by
    have := FormalMultilinearSeries.summable_norm_apply _
      (Metric.eball_subset_eball hP.r_le hmem)
    refine this.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, ringChoose_eq_ascPochhammer, smul_eq_mul]
  set G : ℕ → ℝ → ℂ := fun n v => (v : ℂ) ^ (β - 1) * (c n * (z * (1 - v)) ^ n) with hG
  have hpow : IntegrableOn (fun v : ℝ => v ^ (β.re - 1)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  have hnorm : ∀ n, ∀ v ∈ Ioo (0 : ℝ) 1, ‖G n v‖ ≤ ‖c n * z ^ n‖ * v ^ (β.re - 1) := by
    intro n v hv
    have hzv : ‖z * (1 - (v : ℂ))‖ ≤ ‖z‖ := by
      rw [norm_mul, show (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [hv.2])]
      nlinarith [norm_nonneg z, hv.1]
    have h2 : 0 ≤ v ^ (β.re - 1) := Real.rpow_nonneg hv.1.le _
    calc ‖G n v‖ = v ^ (β.re - 1) * (‖c n‖ * ‖z * (1 - (v : ℂ))‖ ^ n) := by
          simp only [G]
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hv.1, norm_mul (c n), norm_pow]
          simp
      _ ≤ v ^ (β.re - 1) * (‖c n‖ * ‖z‖ ^ n) := by gcongr
      _ = ‖c n * z ^ n‖ * v ^ (β.re - 1) := by rw [norm_mul, norm_pow]; ring
  have hmeasG : ∀ n, AEStronglyMeasurable (G n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n =>
    ((measurable_ofReal.pow_const _).mul (measurable_const.mul
      ((measurable_const.mul (measurable_const.sub measurable_ofReal)).pow_const n))).aestronglyMeasurable
  have hGint : ∀ n, Integrable (G n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n =>
    (hpow.const_mul ‖c n * z ^ n‖).mono' (hmeasG n)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => hnorm n v hv)
  have hint1 : ∫ v in Ioo (0 : ℝ) 1, v ^ (β.re - 1) = 1 / β.re := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hβ.ne']
    simp
  have hsum2 : Summable fun n => ∫ v in Ioo (0 : ℝ) 1, ‖G n v‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hsum.mul_right (1 / β.re))
    rw [← hint1, ← integral_const_mul]
    exact setIntegral_mono_on (hGint n).norm (hpow.const_mul _) measurableSet_Ioo
      (fun v hv => hnorm n v hv)
  have h1 := integral_tsum_of_summable_integral_norm hGint hsum2
  have hpt : ∀ v ∈ Ioo (0 : ℝ) 1, ∑' n, G n v = (v : ℂ) ^ (β - 1) * (1 - z * (1 - v)) ^ (-α) :=
    fun v hv => ((dlmf_1_10_4 α (norm_mul_one_sub_lt hz hv)).1.mul_left _).tsum_eq
  have hGval : ∀ n, ∫ v in Ioo (0 : ℝ) 1, G n v = c n * z ^ n * (Gamma β * n ! / Gamma (β + 1 + n)) := by
    intro n
    rw [← integral_Ioo_cpow_mul_one_sub_pow hβ n, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    simp only [G]; rw [mul_pow]; ring
  rw [eulerHypF, ← setIntegral_congr_fun measurableSet_Ioo hpt, ← h1,
    ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [hGval, smul_eq_mul, ascPochhammer_eval_one]
  have hp : ∀ m : ℕ, 1 + β ≠ -m := fun m h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hβ0 : β ≠ 0 := fun h => by simp [h] at hβ
  rw [ascPochhammer_eval_eq_Gamma hp n, show 1 + β + n = β + 1 + n by ring,
    show (1 + β) = β + 1 by ring, Gamma_add_one β hβ0]
  have hG : Gamma (β + 1 + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hGb : Gamma β ≠ 0 := Gamma_ne_zero_of_re_pos hβ
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [hc]
  field_simp

/-! ### A contiguous relation -/

theorem summable_hyp {a b c z : ℂ} (habc : ∀ k : ℕ, (k : ℂ) ≠ -a ∧ (k : ℂ) ≠ -b ∧ (k : ℂ) ≠ -c)
    (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ((n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval a *
      (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval c)⁻¹) • z ^ n := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius := by
    rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c habc, Metric.mem_eball, edist_zero_right,
      eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
    simpa using hz
  refine (FormalMultilinearSeries.summable_norm_apply _ hmem).of_norm.congr fun n => ?_
  rw [ordinaryHypergeometricSeries_apply_eq]

theorem natCast_ne_neg_of_re_pos {x : ℂ} (hx : 0 < x.re) (k : ℕ) : (k : ℂ) ≠ -x := fun h => by
  have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- `F(1, α; 1 + b; z) = 1 + (αz/(1 + b)) F(1, α + 1; 2 + b; z)` (`|z| < 1`). -/
theorem hyp_one_contiguous {α b z : ℂ} (hα : ∀ k : ℕ, α ≠ -k) (hb : ∀ k : ℕ, b ≠ -k)
    (hz : ‖z‖ < 1) :
    ₂F₁ 1 α (1 + b) z = 1 + α * z / (1 + b) * ₂F₁ 1 (α + 1) (2 + b) z := by
  have hnot : ∀ (x : ℂ), (∀ k : ℕ, x ≠ -k) → ∀ k : ℕ, (k : ℂ) ≠ -x := fun x hx k h =>
    hx k (by linear_combination h)
  have h1 : ∀ k : ℕ, (k : ℂ) ≠ -1 := natCast_ne_neg_of_re_pos (by simp)
  have h1b : ∀ k : ℕ, 1 + b ≠ -k := fun k h => hb (k + 1) (by push_cast; linear_combination h)
  have h2b : ∀ k : ℕ, 2 + b ≠ -k := fun k h => hb (k + 2) (by push_cast; linear_combination h)
  have hα1 : ∀ k : ℕ, α + 1 ≠ -k := fun k h => hα (k + 1) (by push_cast; linear_combination h)
  have hS := summable_hyp (a := 1) (b := α) (c := 1 + b)
    (fun k => ⟨h1 k, hnot α hα k, hnot _ h1b k⟩) hz
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]
  simp only
  rw [hS.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    mul_one, pow_zero, smul_eq_mul]
  congr 1
  refine tsum_congr fun n => ?_
  rw [ascPochhammer_eval_one, ascPochhammer_eval_one, ascPochhammer_succ_eval_left α,
    ascPochhammer_succ_eval_left (1 + b), show 1 + b + 1 = 2 + b by ring]
  have hP : (ascPochhammer ℂ n).eval (2 + b) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact h2b k (by linear_combination hk)
  have hb1 : 1 + b ≠ 0 := by simpa using h1b 0
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hf1 : ((n + 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-! ### 8.14.5 -/

theorem mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (r : ℂ) :
    (x * y) ^ r = x ^ r * y ^ r := by
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  exact mul_cpow ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩ r

theorem re_one_sub_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  simp only [sub_re, one_re]; linarith [re_le_norm w]

theorem norm_one_div_one_add_lt {s : ℂ} (hs : 0 < s.re) : ‖1 / (1 + s)‖ < 1 := by
  have : 1 < ‖1 + s‖ := by
    have := re_le_norm (1 + s); simp at this; linarith
  rw [norm_div, norm_one, div_lt_one (by linarith)]; exact this

/-- **DLMF 8.14.5** for `ℜb > 0`, with integrability. -/
theorem dlmf_8_14_5_pos {a b s : ℂ} (hs : 0 < s.re) (hab : 0 < (a + b).re) (hb : 0 < b.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLower b x)
        (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLower b x =
        Gamma (a + b) / (b * (1 + s) ^ (a + b)) * ₂F₁ 1 (a + b) (1 + b) (1 / (1 + s)) := by
  obtain ⟨hI, hV⟩ := mellin_incGammaLower hb hab hs.le (Or.inl hs)
  refine ⟨hI, ?_⟩
  set z := 1 / (1 + s) with hzdef
  have hz := norm_one_div_one_add_lt hs
  have h1s : 0 < (1 + s).re := by simp; linarith
  have h1s0 : 1 + s ≠ 0 := fun h => by simp [h] at h1s
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  rw [hV, ← eulerHypF_eq hb hz, eulerHypF, ← integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioc (g := fun u : ℝ => (1 + s) ^ (-(a + b)) *
      ((u : ℂ) ^ (b - 1) * (1 - z * (1 - u)) ^ (-(a + b)))) (fun u hu => by
        have hzu : ‖z * (1 - (u : ℂ))‖ < 1 := by
          rw [norm_mul, show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2])]
          nlinarith [norm_nonneg z, hu.1]
        simp only
        rw [show s + (u : ℂ) = (1 + s) * (1 - z * (1 - u)) by rw [hzdef]; field_simp; ring,
          mul_cpow_of_re_pos h1s (re_one_sub_pos hzu)]
        ring),
    integral_const_mul, cpow_neg]
  have : (1 + s) ^ (a + b) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h; simp [h] at hab)).2 h1s0
  generalize (∫ u in Ioc (0 : ℝ) 1, (u : ℂ) ^ (b - 1) * (1 - z * (1 - u)) ^ (-(a + b))) = I
  field_simp

theorem incGammaLowerCont_add_one {b : ℂ} (hb0 : b ≠ 0) {x : ℝ} (hx : 0 < x) :
    incGammaLowerCont (b + 1) x = b * incGammaLowerCont b x - (x : ℂ) ^ b * cexp (-(x : ℂ)) := by
  rw [incGammaLowerCont, incGammaLowerCont, Gamma_add_one b hb0,
    incGammaUpper_add_one b (ofReal_mem_slitPlane.2 hx)]
  ring

/-- **DLMF 8.14.5**: `∫₀^∞ x^{a−1} e^{−sx} γ(b, x) dx = Γ(a + b)/(b(1 + s)^{a+b})
F(1, a + b; 1 + b; 1/(1 + s))`, `ℜs > 0`, `ℜ(a + b) > 0`; `γ(b, x)` is the continuation
`Γ(b) − Γ(b, x)` (`b ≠ 0, −1, −2, …`). -/
theorem dlmf_8_14_5 {a b s : ℂ} (hs : 0 < s.re) (hab : 0 < (a + b).re) (hb : ∀ n : ℕ, b ≠ -n) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLowerCont b x =
      Gamma (a + b) / (b * (1 + s) ^ (a + b)) * ₂F₁ 1 (a + b) (1 + b) (1 / (1 + s)) := by
  have h1s : 0 < (1 + s).re := by simp; linarith
  have h1s0 : 1 + s ≠ 0 := fun h => by simp [h] at h1s
  have hz := norm_one_div_one_add_lt hs
  have key : ∀ m : ℕ, ∀ b : ℂ, -(m : ℝ) < b.re → (∀ n : ℕ, b ≠ -n) → 0 < (a + b).re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLowerCont b x)
        (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLowerCont b x =
        Gamma (a + b) / (b * (1 + s) ^ (a + b)) * ₂F₁ 1 (a + b) (1 + b) (1 / (1 + s)) := by
    intro m
    induction m with
    | zero =>
      intro b hbm _ hab
      have hb : 0 < b.re := by simpa using hbm
      have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLower b x)
          (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLowerCont b x) (Ioi 0) :=
        fun x hx => by
          simp only; rw [incGammaLowerCont_eq hb (ofReal_mem_slitPlane.2 hx)]
      obtain ⟨hI, hV⟩ := dlmf_8_14_5_pos hs hab hb
      exact ⟨hI.congr_fun heq measurableSet_Ioi,
        by rw [← setIntegral_congr_fun measurableSet_Ioi heq, hV]⟩
    | succ m ih =>
      intro b hbm hb hab
      have hb0 : b ≠ 0 := by simpa using hb 0
      have hb1 : ∀ n : ℕ, b + 1 ≠ -n := fun n h => hb (n + 1) (by push_cast; linear_combination h)
      obtain ⟨hI, hV⟩ := ih (b + 1) (by
        have : -((m : ℝ) + 1) < b.re := by exact_mod_cast hbm
        simp only [add_re, one_re]; linarith) hb1
        (by simp; have := add_re a b; linarith)
      have hJ := integrableOn_cpow_mul_cexp_neg hab h1s
      have heq : EqOn (fun x : ℝ => b⁻¹ * ((x : ℂ) ^ (a - 1) * cexp (-(s * x)) *
          incGammaLowerCont (b + 1) x + (x : ℂ) ^ (a + b - 1) * cexp (-((1 + s) * x))))
          (fun x : ℝ => (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaLowerCont b x) (Ioi 0) :=
        fun x hx => by
          have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
          simp only
          rw [incGammaLowerCont_add_one hb0 hx, show a + b - 1 = (a - 1) + b by ring,
            cpow_add _ _ hx0, show -((1 + s) * (x : ℂ)) = -(s * x) + -(x : ℂ) by ring, exp_add]
          field_simp
          ring
      refine ⟨((hI.add hJ).const_mul b⁻¹).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => heq hx), ?_⟩
      rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_add hI hJ, hV, integral_cpow_mul_cexp_neg hab h1s,
        hyp_one_contiguous (α := a + b) (fun k h => by
          rw [h] at hab; simp at hab; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hb hz,
        show a + (b + 1) = (a + b) + 1 by ring, show 1 + (b + 1) = 2 + b by ring,
        Gamma_add_one _ (fun h => by simp [h] at hab), cpow_add _ _ h1s0, cpow_one, cpow_neg]
      have : (1 + s) ^ (a + b) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h; simp [h] at hab)).2 h1s0
      have hb1' : b + 1 ≠ 0 := by simpa using hb1 0
      have hb1'' : 1 + b ≠ 0 := by rw [add_comm]; exact hb1'
      field_simp
      ring
  obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
  exact (key m b (by linarith) hb hab).2

/-! ### Euler's integral is holomorphic in `ℜz < 1` -/

theorem norm_cpow_le_of_re_ge_norm_le {w c : ℂ} {δ R : ℝ} (hδ : 0 < δ) (hw : δ ≤ w.re) (hR : ‖w‖ ≤ R) :
    ‖w ^ c‖ ≤ (δ ^ c.re + R ^ c.re) * Real.exp (π * |c.im|) := by
  have hn : δ ≤ ‖w‖ := hw.trans (re_le_norm w)
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hn; linarith
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hR
  rw [norm_cpow_of_ne_zero hw0, div_eq_mul_inv, ← Real.exp_neg]
  have h1 : ‖w‖ ^ c.re ≤ δ ^ c.re + R ^ c.re := by
    rcases le_or_gt 0 c.re with h | h
    · have := Real.rpow_le_rpow (norm_nonneg _) hR h
      linarith [Real.rpow_nonneg hδ.le c.re]
    · have := Real.rpow_le_rpow_of_nonpos hδ hn h.le
      linarith [Real.rpow_nonneg hR0 c.re]
  have h2 : -(w.arg * c.im) ≤ π * |c.im| := by
    calc -(w.arg * c.im) ≤ |w.arg * c.im| := neg_le_abs _
      _ = |w.arg| * |c.im| := abs_mul _ _
      _ ≤ π * |c.im| := by gcongr; exact abs_arg_le_pi w
  exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
    (add_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hR0 _))

/-- Euler's integral `eulerHypF β α` is holomorphic in the half-plane `ℜz < 1` (`ℜβ > 0`): it
is the analytic continuation of `F(1, α; 1 + β; z)` there. -/
theorem differentiableOn_eulerHypF {β α : ℂ} (hβ : 0 < β.re) :
    DifferentiableOn ℂ (eulerHypF β α) {z | z.re < 1} := by
  intro z₀ hz₀
  have hz₀' : z₀.re < 1 := hz₀
  set ε := (1 - z₀.re) / 2 with hε
  have hε0 : 0 < ε := by linarith
  set δ := min 1 ε with hδdef
  have hδ : 0 < δ := lt_min one_pos hε0
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  set R := 1 + (‖z₀‖ + ε) with hR
  have hball : ∀ z ∈ Metric.ball z₀ ε, ‖z - z₀‖ < ε := fun z hz => by
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hre : ∀ z ∈ Metric.ball z₀ ε, ∀ v ∈ Ioo (0 : ℝ) 1, δ ≤ (1 - z * (1 - (v : ℂ))).re := by
    intro z hz v hv
    have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).2
    have h2 := hball z hz
    simp only [sub_re] at h1
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, one_im,
      sub_im]
    have hzr : ε < 1 - z.re := by linarith
    nlinarith [hv.1, hv.2]
  have hnorm : ∀ z ∈ Metric.ball z₀ ε, ∀ v ∈ Ioo (0 : ℝ) 1, ‖1 - z * (1 - (v : ℂ))‖ ≤ R := by
    intro z hz v hv
    have h1 : ‖(1 - (v : ℂ))‖ ≤ 1 := by
      rw [show (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [hv.2])]
      linarith [hv.1]
    have h2 : ‖z‖ ≤ ‖z₀‖ + ε := by
      have := norm_sub_norm_le z z₀; linarith [hball z hz]
    calc ‖1 - z * (1 - (v : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ * ‖(1 - (v : ℂ))‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 + (‖z₀‖ + ε) * 1 := by
          rw [norm_one]; gcongr
      _ = R := by ring
  set K : ℂ → ℝ := fun c => (δ ^ c.re + R ^ c.re) * Real.exp (π * |c.im|) with hK
  have hKb : ∀ c : ℂ, ∀ z ∈ Metric.ball z₀ ε, ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖(1 - z * (1 - (v : ℂ))) ^ c‖ ≤ K c := fun c z hz v hv =>
    norm_cpow_le_of_re_ge_norm_le hδ (hre z hz v hv) (hnorm z hz v hv)
  have hpow : IntegrableOn (fun v : ℝ => v ^ (β.re - 1)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  have hnv : ∀ v ∈ Ioo (0 : ℝ) 1, ‖(v : ℂ) ^ (β - 1)‖ = v ^ (β.re - 1) := fun v hv => by
    rw [norm_cpow_eq_rpow_re_of_pos hv.1]; simp
  set F : ℂ → ℝ → ℂ := fun z v => (v : ℂ) ^ (β - 1) * (1 - z * (1 - v)) ^ (-α) with hF
  set F' : ℂ → ℝ → ℂ := fun z v =>
    (v : ℂ) ^ (β - 1) * (α * (1 - (v : ℂ)) * (1 - z * (1 - v)) ^ (-α - 1)) with hF'
  have hFm : ∀ z, Measurable (F z) := fun z =>
    (measurable_ofReal.pow_const _).mul ((measurable_const.sub (measurable_const.mul
      (measurable_const.sub measurable_ofReal))).pow_const _)
  have hF'm : ∀ z, Measurable (F' z) := fun z =>
    (measurable_ofReal.pow_const _).mul ((measurable_const.mul (measurable_const.sub
      measurable_ofReal)).mul ((measurable_const.sub (measurable_const.mul
      (measurable_const.sub measurable_ofReal))).pow_const _))
  have hz₀b : z₀ ∈ Metric.ball z₀ ε := Metric.mem_ball_self hε0
  have hFint : Integrable (F z₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hpow.const_mul (K (-α))).mono' (hFm z₀).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_)
    simp only [F]
    rw [norm_mul, hnv v hv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hKb _ z₀ hz₀b v hv) (Real.rpow_nonneg hv.1.le _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := z₀) (bound := fun v => (‖α‖ * K (-α - 1)) * v ^ (β.re - 1))
    (Metric.ball_mem_nhds z₀ hε0)
    (Filter.Eventually.of_forall fun z => (hFm z).aestronglyMeasurable) hFint
    (hF'm z₀).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv z hz => by
      have h1 : ‖(1 - (v : ℂ))‖ ≤ 1 := by
        rw [show (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith [hv.2])]
        linarith [hv.1]
      simp only [F']
      rw [norm_mul, hnv v hv, norm_mul, norm_mul]
      have hk := hKb (-α - 1) z hz v hv
      have h0 : 0 ≤ v ^ (β.re - 1) := Real.rpow_nonneg hv.1.le _
      calc v ^ (β.re - 1) * (‖α‖ * ‖(1 - (v : ℂ))‖ * ‖(1 - z * (1 - (v : ℂ))) ^ (-α - 1)‖)
          ≤ v ^ (β.re - 1) * (‖α‖ * 1 * K (-α - 1)) := by gcongr
        _ = _ := by ring)
    (hpow.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv z hz => by
      have hmem : 1 - z * (1 - (v : ℂ)) ∈ slitPlane :=
        mem_slitPlane_of_re_pos (lt_of_lt_of_le hδ (hre z hz v hv))
      have hw := ((((hasDerivAt_id z).mul_const (1 - (v : ℂ))).const_sub 1).cpow_const
        (c := -α) hmem).const_mul ((v : ℂ) ^ (β - 1))
      refine hw.congr_deriv ?_
      simp only [id]
      ring)
  exact ((h.2.const_mul β).differentiableAt).differentiableWithinAt

/-! ### 8.14.6 -/

theorem re_one_sub_div_pos {s : ℂ} (hs : -1 < s.re) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < (1 - s / (1 + s) * (1 - (v : ℂ))).re := by
  have h1s : 0 < (1 + s).re := by simp; linarith
  have h1s0 : 1 + s ≠ 0 := fun h => by simp [h] at h1s
  rw [show 1 - s / (1 + s) * (1 - (v : ℂ)) = (1 + s * v) / (1 + s) by field_simp; ring, div_re]
  have hn : 0 < normSq (1 + s) := normSq_pos.2 h1s0
  have hx : 0 < (1 + s * (v : ℂ)).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rcases le_or_gt 0 s.re with h | h
    · nlinarith [hv.1]
    · nlinarith [hv.1, hv.2]
  have : 0 ≤ (1 + s * (v : ℂ)).im * (1 + s).im := by
    simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    nlinarith [sq_nonneg s.im, hv.1]
  rw [← add_div]
  exact div_pos (by nlinarith) hn

/-- `∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b)/(a(1 + s)^{a+b}) · eulerHypF a (a + b) (s/(1 + s))`
for `ℜs > −1`, `ℜ(a + b) > 0`, `ℜa > 0`. -/
theorem mellin_incGammaUpper_eq_eulerHypF {a b s : ℂ} (ha : 0 < a.re) (hab : 0 < (a + b).re)
    (hs : -1 < s.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaUpper b x =
      Gamma (a + b) / (a * (1 + s) ^ (a + b)) * eulerHypF a (a + b) (s / (1 + s)) := by
  have h1s : 0 < (1 + s).re := by simp; linarith
  have h1s0 : 1 + s ≠ 0 := fun h => by simp [h] at h1s
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  rw [(mellin_incGammaUpper ha hab hs).2, eulerHypF,
    setIntegral_congr_fun measurableSet_Ioo (g := fun v : ℝ => (1 + s) ^ (-(a + b)) *
      ((v : ℂ) ^ (a - 1) * (1 - s / (1 + s) * (1 - v)) ^ (-(a + b)))) (fun v hv => by
        simp only
        rw [show 1 + s * (v : ℂ) = (1 + s) * (1 - s / (1 + s) * (1 - v)) by field_simp; ring,
          mul_cpow_of_re_pos h1s (re_one_sub_div_pos hs hv)]
        ring),
    integral_const_mul, cpow_neg]
  have : (1 + s) ^ (a + b) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by
    intro h; simp [h] at hab)).2 h1s0
  generalize (∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (a - 1) *
    (1 - s / (1 + s) * (1 - (v : ℂ))) ^ (-(a + b))) = I
  field_simp

theorem re_div_one_add_lt_one {s : ℂ} (hs : -1 < s.re) : (s / (1 + s)).re < 1 := by
  have h1s : 0 < (1 + s).re := by simp; linarith
  have h1s0 : 1 + s ≠ 0 := fun h => by simp [h] at h1s
  rw [show s / (1 + s) = 1 - 1 / (1 + s) by field_simp; ring, sub_re, one_re, one_div, inv_re]
  have := normSq_pos.2 h1s0
  have : 0 < (1 + s).re / normSq (1 + s) := div_pos h1s this
  linarith

/-- **DLMF 8.14.6**: `∫₀^∞ x^{a−1} e^{−sx} Γ(b, x) dx = Γ(a + b)/(a(1 + s)^{a+b})
F(1, a + b; 1 + a; s/(1 + s))`, `ℜs > −1`, `ℜ(a + b) > 0`, `ℜa > 0`.  For `ℜs ≤ −1/2` the point
`s/(1 + s)` leaves the unit disk, and `F` is the analytic continuation of the series 15.2.1:
here any `F` holomorphic in `ℜz < 1` that agrees with `₂F₁` on the unit disk (such an `F` exists,
`exists_hyp_continuation`). -/
theorem dlmf_8_14_6 {a b s : ℂ} (hs : -1 < s.re) (hab : 0 < (a + b).re) (ha : 0 < a.re)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | z.re < 1})
    (hF1 : ∀ z, ‖z‖ < 1 → F z = ₂F₁ 1 (a + b) (1 + a) z) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaUpper b x =
      Gamma (a + b) / (a * (1 + s) ^ (a + b)) * F (s / (1 + s)) := by
  rw [mellin_incGammaUpper_eq_eulerHypF ha hab hs]
  congr 1
  have hU : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
  have hE := differentiableOn_eulerHypF (α := a + b) ha
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd hU)
    (hF.analyticOnNhd hU) (convex_halfSpace_re_lt 1).isPreconnected (z₀ := 0) (by simp) ?_)
    (re_div_one_add_lt_one hs)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  rw [eulerHypF_eq ha hz', hF1 z hz']

/-- The continuation in `dlmf_8_14_6` exists: Euler's integral (`ℜβ > 0`). -/
theorem exists_hyp_continuation {α β : ℂ} (hβ : 0 < β.re) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | z.re < 1} ∧
      ∀ z, ‖z‖ < 1 → F z = ₂F₁ 1 α (1 + β) z :=
  ⟨eulerHypF β α, differentiableOn_eulerHypF hβ, fun _ hz => eulerHypF_eq hβ hz⟩

/-- **DLMF 8.14.6** with the series `₂F₁` itself, for `ℜs > −1/2` (`|s/(1 + s)| < 1`). -/
theorem dlmf_8_14_6_series {a b s : ℂ} (hs : -1 / 2 < s.re) (hab : 0 < (a + b).re)
    (ha : 0 < a.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * cexp (-(s * x)) * incGammaUpper b x =
      Gamma (a + b) / (a * (1 + s) ^ (a + b)) * ₂F₁ 1 (a + b) (1 + a) (s / (1 + s)) := by
  have hs' : -1 < s.re := by linarith
  have h1s0 : 1 + s ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hz : ‖s / (1 + s)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h1s0)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith
  rw [mellin_incGammaUpper_eq_eulerHypF ha hab hs', eulerHypF_eq ha hz]

end Azurite.DLMF
