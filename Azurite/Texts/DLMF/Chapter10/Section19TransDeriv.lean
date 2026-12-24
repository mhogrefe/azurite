/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransH2

@[expose] public section

/-!
# The derivatives in the transition region: local expansion

With `w = ν^{1/3}`, `ε = w⁻²`, `sinh(s/w) = w⁻¹ ∑_m ε^m s^{2m+1}/(2m+1)!` (`transSh_sinh`), so the
derivative integrand `sinh t · e^{x sinh t − νt}` at `t = s/w` is `w⁻¹ e^{s³/6+as} D(ε)` with
`D = transSh · e^G` (`transFD`), whose Taylor coefficients are `e′_k = transED k`
(`iteratedDeriv_transFD`); Cauchy estimates bound the remainder (`transFD_expansion_bound`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The series `∑ s^{2m+1} ε^m/(2m+1)!` -/

/-- `s^{2m+1}/(2m+1)!`. -/
noncomputable def transShC (s : ℂ) (m : ℕ) : ℂ := s ^ (2 * m + 1) / ((2 * m + 1)! : ℂ)

noncomputable def transShP (s : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (transShC s)

/-- `∑_m s^{2m+1} ε^m/(2m+1)!`. -/
noncomputable def transSh (s ε : ℂ) : ℂ := (transShP s).sum ε

theorem norm_transShC_le (s : ℂ) (m : ℕ) : ‖transShC s m‖ ≤ ‖s‖ * (‖s‖ ^ 2) ^ m / m ! := by
  have hf : (m ! : ℝ) ≤ (2 * m + 1)! := by exact_mod_cast Nat.factorial_le (by omega)
  have hpos : (0 : ℝ) < m ! := by positivity
  rw [transShC, norm_div, norm_pow, Complex.norm_natCast, ← pow_mul, pow_succ, mul_comm (‖s‖ ^ (2 * m))]
  exact div_le_div_of_nonneg_left (by positivity) hpos hf

theorem transShP_radius (s : ℂ) : (transShP s).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  have hsum : Summable fun n : ℕ => ‖s‖ * (‖s‖ ^ 2 * r) ^ n / n ! :=
    ((Real.summable_pow_div_factorial (‖s‖ ^ 2 * r)).mul_left ‖s‖).congr fun n => by ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  rw [transShP, FormalMultilinearSeries.ofScalars_norm]
  calc ‖transShC s n‖ * (r : ℝ) ^ n ≤ ‖s‖ * (‖s‖ ^ 2) ^ n / n ! * (r : ℝ) ^ n := by
        gcongr; exact norm_transShC_le s n
    _ = _ := by rw [mul_pow]; ring

theorem transSh_hasFPowerSeriesOnBall (s : ℂ) :
    HasFPowerSeriesOnBall (transSh s) (transShP s) 0 ⊤ := by
  have h := (transShP s).hasFPowerSeriesOnBall (by rw [transShP_radius]; exact WithTop.top_pos)
  rwa [transShP_radius] at h

theorem transSh_eq_tsum (s ε : ℂ) : transSh s ε = ∑' n, transShC s n * ε ^ n := by
  simp only [transSh, FormalMultilinearSeries.sum, transShP,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem transSh_analyticAt (s z : ℂ) : AnalyticAt ℂ (transSh s) z :=
  (transSh_hasFPowerSeriesOnBall s).analyticAt_of_mem (by simp)

theorem transSh_differentiable (s : ℂ) : Differentiable ℂ (transSh s) := fun z =>
  (transSh_analyticAt s z).differentiableAt

theorem transSh_contDiff (s : ℂ) : ContDiff ℂ ⊤ (transSh s) :=
  contDiff_iff_contDiffAt.2 fun z => (transSh_analyticAt s z).contDiffAt

theorem iteratedDeriv_transSh (s : ℂ) (n : ℕ) :
    iteratedDeriv n (transSh s) 0 = n ! * transShC s n := by
  have h := (transSh_hasFPowerSeriesOnBall s).factorial_smul (y := (1 : ℂ)) n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, transShP, FormalMultilinearSeries.ofScalars_apply_eq]
  simp [nsmul_eq_mul]

/-- `w⁻¹ ∑_m s^{2m+1} w^{−2m}/(2m+1)! = sinh(s/w)`. -/
theorem transSh_sinh (s : ℂ) {w : ℂ} (hw : w ≠ 0) :
    w⁻¹ * transSh s (w⁻¹ ^ 2) = Complex.sinh (s / w) := by
  have h := (Complex.hasSum_sinh (s / w)).mul_left w
  have h' : HasSum (fun n => transShC s n * (w⁻¹ ^ 2) ^ n) (w * Complex.sinh (s / w)) := by
    convert h using 1
    funext n
    simp only [transShC]
    rw [div_pow, ← pow_mul, inv_pow]
    field_simp
    ring
  rw [transSh_eq_tsum, h'.tsum_eq]
  field_simp

theorem norm_transSh_le (s z : ℂ) : ‖transSh s z‖ ≤ ‖s‖ * Real.exp (‖s‖ ^ 2 * ‖z‖) := by
  rw [transSh_eq_tsum]
  have hsum : HasSum (fun n : ℕ => ‖s‖ * ((‖s‖ ^ 2 * ‖z‖) ^ n / n !))
      (‖s‖ * Real.exp (‖s‖ ^ 2 * ‖z‖)) := (hasSum_pow_div_factorial _).mul_left _
  have hb : ∀ n, ‖transShC s n * z ^ n‖ ≤ ‖s‖ * ((‖s‖ ^ 2 * ‖z‖) ^ n / n !) := fun n => by
    rw [norm_mul, norm_pow]
    calc ‖transShC s n‖ * ‖z‖ ^ n ≤ ‖s‖ * (‖s‖ ^ 2) ^ n / n ! * ‖z‖ ^ n := by
          gcongr; exact norm_transShC_le s n
      _ = _ := by rw [mul_pow]; ring
  have hs : Summable fun n => transShC s n * z ^ n := Summable.of_norm_bounded hsum.summable hb
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  exact (hs.norm.tsum_le_tsum hb hsum.summable).trans hsum.tsum_eq.le

/-! ### `D = transSh · e^G` and its Taylor coefficients -/

/-- `D(ε) = (∑_m s^{2m+1}ε^m/(2m+1)!) e^{G(ε)}`. -/
noncomputable def transFD (a s ε : ℂ) : ℂ := transSh s ε * transF a s ε

theorem transFD_differentiable (a s : ℂ) : Differentiable ℂ (transFD a s) :=
  (transSh_differentiable s).mul (transF_differentiable a s)

theorem bEval_transED (k : ℕ) (a s : ℂ) :
    bEval (transED k) a s =
      ∑ m ∈ Finset.range (k + 1), transShC s m * bEval (transE (k - m)) a s := by
  rw [transED, bEval_foldr_add, List.map_map, list_sum_map_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, bEval_mul, bEval_mono, tlEval_cons, tlEval_nil, mul_zero,
    add_zero, transShC]
  push_cast
  ring

/-- **`D⁽ᵏ⁾(0) = k! e′_k`**. -/
theorem iteratedDeriv_transFD (a s : ℂ) (k : ℕ) :
    iteratedDeriv k (transFD a s) 0 = k ! * bEval (transED k) a s := by
  have hfun : transFD a s = transSh s * transF a s := rfl
  rw [hfun, iteratedDeriv_mul ((transSh_contDiff s).contDiffAt.of_le le_top)
    ((transF_contDiff a s).contDiffAt.of_le le_top), bEval_transED, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [iteratedDeriv_transSh, iteratedDeriv_transF]
  have hc := Nat.choose_mul_factorial_mul_factorial (show i ≤ k by omega)
  have hc' : ((k.choose i : ℕ) : ℂ) * (i ! : ℂ) * ((k - i)! : ℂ) = (k ! : ℂ) := by
    exact_mod_cast hc
  linear_combination transShC s i * bEval (transE (k - i)) a s * hc'

/-! ### The Cauchy remainder for an entire function -/

/-- If `f` is entire with `f⁽ⁿ⁾(0) = n! cₙ`, `|f| ≤ M` on `|z| = R` and `|ε| ≤ R/2`, then
`|f(ε) − ∑_{k<N} c_k εᵏ| ≤ 2M(|ε|/R)^N`. -/
theorem taylor_remainder_of_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℕ → ℂ)
    (hc : ∀ n, iteratedDeriv n f 0 = n ! * c n) (ε : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (hε : ‖ε‖ ≤ R / 2) (N : ℕ) :
    ‖f ε - ∑ k ∈ Finset.range N, c k * ε ^ k‖ ≤ 2 * M * (‖ε‖ / R) ^ N := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM R (by simp [abs_of_pos hR]))
  have hcoef : ∀ n, ‖c n‖ ≤ M / R ^ n := fun n => by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf.diffContOnCl hM
    rw [hc, norm_mul, Complex.norm_natCast] at h
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [mul_div_assoc] at h
    exact le_of_mul_le_mul_left h hf
  have hsum : HasSum (fun n => c n * ε ^ n) (f ε) := by
    have h := Complex.hasSum_taylorSeries_on_ball (f := f) (c := 0) (r := ‖ε‖ + 1)
      hf.differentiableOn (z := ε) (by simp)
    convert h using 1
    funext n
    rw [hc, sub_zero, smul_eq_mul, smul_eq_mul]
    have : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  set q := ‖ε‖ / R
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have htail := (hasSum_nat_add_iff' N).2 hsum
  have hgeo : HasSum (fun n : ℕ => M * q ^ N * q ^ n) (M * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hb := htail.norm_le_of_bounded hgeo fun n => by
    rw [norm_mul, norm_pow]
    calc ‖c (n + N)‖ * ‖ε‖ ^ (n + N) ≤ M / R ^ (n + N) * ‖ε‖ ^ (n + N) := by
          gcongr; exact hcoef _
      _ = M * q ^ N * q ^ n := by
          simp only [q, div_pow]; rw [pow_add, pow_add]; field_simp
  refine hb.trans ?_
  have : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc M * q ^ N * (1 - q)⁻¹ ≤ M * q ^ N * 2 := by gcongr
    _ = 2 * M * q ^ N := by ring

/-- **The local expansion bound for `D`**: for `0 < λ ≤ 1` and `2|ε|(1 + |s|²) ≤ λ`,
`|D(ε) − ∑_{k<N} e′_k εᵏ| ≤ 6|s| exp(3λ(|s|³ + |a||s|)) (|ε|(1 + |s|²)/λ)^N`. -/
theorem transFD_expansion_bound (a s ε : ℂ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hε : 2 * ‖ε‖ * (1 + ‖s‖ ^ 2) ≤ lam) (N : ℕ) :
    ‖transFD a s ε - ∑ k ∈ Finset.range N, bEval (transED k) a s * ε ^ k‖ ≤
      6 * ‖s‖ * Real.exp (3 * lam * (‖s‖ ^ 3 + ‖a‖ * ‖s‖)) * (‖ε‖ * (1 + ‖s‖ ^ 2) / lam) ^ N := by
  set R := lam / (1 + ‖s‖ ^ 2)
  have h1s : 0 < 1 + ‖s‖ ^ 2 := by positivity
  have hR : 0 < R := div_pos hl0 h1s
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖transFD a s z‖ ≤
      3 * ‖s‖ * Real.exp (3 * lam * (‖s‖ ^ 3 + ‖a‖ * ‖s‖)) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have hu : ‖s‖ ^ 2 * ‖z‖ ≤ lam := by
      rw [hz]; simp only [R]
      rw [mul_div_assoc', div_le_iff₀ h1s]; nlinarith [sq_nonneg ‖s‖]
    have hF : ‖transF a s z‖ ≤ Real.exp (3 * lam * (‖s‖ ^ 3 + ‖a‖ * ‖s‖)) := by
      rw [transF, Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_transG_le a s z).trans ?_))
      have := exp_sub_one_le_three_mul (by positivity) (hu.trans hl1)
      have hpos : 0 ≤ ‖s‖ ^ 3 + ‖a‖ * ‖s‖ := by positivity
      calc (‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (Real.exp (‖s‖ ^ 2 * ‖z‖) - 1)
          ≤ (‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (3 * lam) := by gcongr; linarith
        _ = _ := by ring
    have hS : ‖transSh s z‖ ≤ 3 * ‖s‖ := by
      refine (norm_transSh_le s z).trans ?_
      have : Real.exp (‖s‖ ^ 2 * ‖z‖) ≤ 3 :=
        (Real.exp_le_exp.2 (hu.trans hl1)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      nlinarith [norm_nonneg s]
    rw [transFD, norm_mul]
    calc ‖transSh s z‖ * ‖transF a s z‖ ≤ (3 * ‖s‖) * Real.exp (3 * lam * (‖s‖ ^ 3 + ‖a‖ * ‖s‖)) :=
          mul_le_mul hS hF (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hεR : ‖ε‖ ≤ R / 2 := by
    simp only [R]; rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have h := taylor_remainder_of_coeff (transFD_differentiable a s) (fun k => bEval (transED k) a s)
    (iteratedDeriv_transFD a s) ε hR hM hεR N
  refine h.trans (le_of_eq ?_)
  simp only [R]; field_simp; ring

/-! ### The far part for the derivative -/

/-- `sinh t · e^{x sinh t − νt}`. -/
noncomputable def transIntD (ν a t : ℂ) : ℂ := Complex.sinh t * transInt ν a t

/-- `e^{x sinh t − (ν − σ)t}`, the integrand of 10.9.18 for `H⁽¹⁾_{ν−σ}(x)`. -/
noncomputable def transIntS (ν a σ t : ℂ) : ℂ := cexp (transX ν a * Complex.sinh t - (ν - σ) * t)

theorem transIntS_eq (ν a σ t : ℂ) : transIntS ν a σ t = cexp (σ * t) * transInt ν a t := by
  rw [transIntS, transInt, ← Complex.exp_add]; congr 1; ring

theorem continuous_transIntD (ν a : ℂ) : Continuous (transIntD ν a) :=
  Complex.continuous_sinh.mul (continuous_transInt ν a)

theorem differentiable_transIntS (ν a σ : ℂ) : Differentiable ℂ (transIntS ν a σ) := by
  unfold transIntS; fun_prop

theorem abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  rw [← Real.cosh_abs]
  exact (Real.self_le_sinh_iff.2 (abs_nonneg x)).trans (Real.sinh_lt_cosh _).le

theorem norm_transIntS_le {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (ν a t : ℂ) :
    ‖transIntS ν a σ t‖ ≤ Real.exp (‖ν‖ * transE0 (arg ν) t +
      (‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) + 1) * Real.cosh t.re) := by
  rw [transIntS_eq, norm_mul, Complex.norm_exp]
  have h1 : (σ * t).re ≤ Real.cosh t.re := by
    rcases hσ with rfl | rfl
    · simpa using (le_abs_self t.re).trans (abs_le_cosh t.re)
    · simpa using (neg_le_abs t.re).trans (abs_le_cosh t.re)
  calc Real.exp (σ * t).re * ‖transInt ν a t‖ ≤ Real.exp (Real.cosh t.re) *
        Real.exp (‖ν‖ * transE0 (arg ν) t + ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) * Real.cosh t.re) :=
        mul_le_mul (Real.exp_le_exp.2 h1) (norm_transInt_le ν a t) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem integral_transIntS_sub (ν a : ℂ) {p : ℝ → ℂ} (hp : Continuous p) (c : ℂ) (ρ : ℝ) :
    (∫ u in (0 : ℝ)..ρ, transIntS ν a 1 (p u) * c) - (∫ u in (0 : ℝ)..ρ, transIntS ν a (-1) (p u) * c) =
      2 * ∫ u in (0 : ℝ)..ρ, transIntD ν a (p u) * c := by
  have c1 : Continuous fun u => transIntS ν a 1 (p u) * c :=
    ((differentiable_transIntS ν a 1).continuous.comp hp).mul continuous_const
  have c2 : Continuous fun u => transIntS ν a (-1) (p u) * c :=
    ((differentiable_transIntS ν a (-1)).continuous.comp hp).mul continuous_const
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable 0 ρ) (c2.intervalIntegrable 0 ρ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [transIntS_eq, transIntD, one_mul, neg_one_mul]
  have := Complex.two_sinh (p u)
  linear_combination -(transInt ν a (p u) * c * this)

/-- The local integrals of the derivative integrand. -/
noncomputable def transLocLD (ν a : ℂ) (ρ : ℝ) : ℂ := ∫ u in (0 : ℝ)..ρ, transIntD ν a (-(u : ℂ))

noncomputable def transLocRD (ν a : ℂ) (ρ : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..ρ, transIntD ν a (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I)

/-- **The far part for the derivative**: `πi (H⁽¹⁾_{ν−1} − H⁽¹⁾_{ν+1})(x)/2` equals the local
integrals of `sinh t · e^{x sinh t − νt}` up to `O(e^{−c|ν|})`. -/
theorem transH1D_far_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA0 : 0 ≤ A) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C c R : ℝ, 0 < c ∧ ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) -
          (transLocLD ν a ρ + transLocRD ν a ρ)‖ ≤ C * Real.exp (-(c * ‖ν‖)) := by
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  set cm := transCm δ ρ
  have hcm : 0 < cm := transCm_pos hδ0 hδ hρ0
  set K := Real.cosh (transU δ)
  have hK0 : 0 ≤ K := (Real.cosh_pos _).le
  obtain ⟨Rx, hRx⟩ := re_transX_pos_unif hδ0 hδ hA0
  refine ⟨transCf δ, cm / 2,
    max (max 1 Rx) (max ((A * K / (cm / 4)) ^ 3) (K / (cm / 4))), by positivity,
    fun a ha ν hφ hR => ?_⟩
  have hn : 1 ≤ ‖ν‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hx := hRx a ha ν hφ ((le_max_right _ _).trans ((le_max_left _ _).trans hR))
  have hA1 : ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) * K ≤ cm / 4 * ‖ν‖ := by
    have := cbrt_small (K := A * K) (k := cm / 4) (by positivity) (by positivity) hn
      ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
    have h2 : ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) * K ≤ A * ‖ν‖ ^ (1 / 3 : ℝ) * K := by gcongr
    linarith
  have hA2 : K ≤ cm / 4 * ‖ν‖ := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
    rw [div_le_iff₀ (by positivity)] at h; linarith
  have hA : (‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) + 1) * K ≤ transCm δ ρ * ‖ν‖ / 2 := by
    simp only [cm] at hA1 hA2; linarith
  have hfar := fun (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) =>
    trans_far_generic (differentiable_transIntS ν a σ) (norm_transIntS_le hσ ν a) (by positivity)
      hδ0 hδ hρ0 hρ1 hφ hn hA
  have hrep : ∀ σ : ℂ, π * I * hankelH1 (ν - σ) (transX ν a) =
      (∫ u in Iic (0 : ℝ), transIntS ν a σ u) + ((I * ∫ y in (0 : ℝ)..π, transIntS ν a σ (y * I)) +
        ∫ u in Ioi (0 : ℝ), transIntS ν a σ (u + π * I)) := fun σ => by
    rw [dlmf_10_9_18_H1 (ν - σ) hx]
    have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    simp only [transIntS]
    field_simp
    ring
  have h₁ := hfar 1 (Or.inl rfl)
  have h₂ := hfar (-1) (Or.inr rfl)
  rw [← hrep] at h₁ h₂
  rw [sub_neg_eq_add] at h₂
  have hL := integral_transIntS_sub ν a (p := fun u : ℝ => -(u : ℂ)) (by fun_prop) 1 ρ
  have hRr := integral_transIntS_sub ν a (p := fun u : ℝ => (u : ℂ) * cexp (transPsi ν * I))
    (by fun_prop) (cexp (transPsi ν * I)) ρ
  simp only [mul_one] at hL
  have hkey : π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) -
      (transLocLD ν a ρ + transLocRD ν a ρ) =
      ((π * I * hankelH1 (ν - 1) (transX ν a) - ((∫ u in (0 : ℝ)..ρ, transIntS ν a 1 (-(u : ℂ))) +
          ∫ u in (0 : ℝ)..ρ, transIntS ν a 1 (u * cexp (transPsi ν * I)) * cexp (transPsi ν * I))) -
        (π * I * hankelH1 (ν + 1) (transX ν a) - ((∫ u in (0 : ℝ)..ρ, transIntS ν a (-1) (-(u : ℂ))) +
          ∫ u in (0 : ℝ)..ρ, transIntS ν a (-1) (u * cexp (transPsi ν * I)) *
            cexp (transPsi ν * I)))) / 2 := by
    rw [transLocLD, transLocRD]
    linear_combination (1 / 2 : ℂ) * hL + (1 / 2 : ℂ) * hRr
  rw [hkey, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have hexp : Real.exp (-(transCm δ ρ / 2 * ‖ν‖)) = Real.exp (-(cm / 2 * ‖ν‖)) := rfl
  linarith

theorem transH1D_far {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ C c R : ℝ, 0 < c ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) -
          (transLocLD ν a ρ + transLocRD ν a ρ)‖ ≤ C * Real.exp (-(c * ‖ν‖)) := by
  obtain ⟨C, c, R, hc, h⟩ := transH1D_far_unif hδ0 hδ (norm_nonneg a) hρ0 hρ1
  exact ⟨C, c, R, hc, h a le_rfl⟩

/-! ### The rays for the derivative -/

/-- `sinh(s/w) e^{x sinh(s/w) − νs/w} = w⁻¹ e^{s³/6 + as} D(w⁻²)`. -/
theorem transIntD_div_cbrt {ν : ℂ} (hν : ν ≠ 0) (a s : ℂ) :
    transIntD ν a (s / ν ^ (1 / 3 : ℂ)) =
      (ν ^ (1 / 3 : ℂ))⁻¹ * (cubE a s * transFD a s ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2)) := by
  rw [transIntD, transInt_div_cbrt hν, ← transSh_sinh s (cbrt_ne_zero hν), transFD]
  ring

/-- **The truncated expansion on `[0, R]` for the derivative integrand**. -/
theorem transJD_sub_sum {θ κ lam : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hθ : Real.cos (3 * θ) ≤ -κ)
    (hl0 : 0 < lam) (hl : lam ≤ κ / 36) (a : ℂ) (N : ℕ) {ν : ℂ} (hν : ν ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) (hε : 2 * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ * (1 + R ^ 2) ≤ lam) :
    ‖ν ^ (1 / 3 : ℂ) * transJg ν (transIntD ν a) θ R -
        ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
          ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r‖ ≤
      ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ ^ N * (6 / lam ^ N * ∫ r in Ioi (0 : ℝ),
        (1 + r ^ 2) ^ (N + 1) * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r)) := by
  set w := ν ^ (1 / 3 : ℂ)
  have hw : w ≠ 0 := cbrt_ne_zero hν
  set ε := w⁻¹ ^ 2
  have hl1 : lam ≤ 1 := by linarith
  have hc1 : Continuous fun r : ℝ => w * (trDir θ * transIntD ν a ((r : ℂ) * trDir θ / w)) :=
    continuous_const.mul (continuous_const.mul ((continuous_transIntD ν a).comp (by fun_prop)))
  have hc2 : ∀ k, Continuous fun r : ℝ => ε ^ k * trRayFB θ 0 (transED k) a r := fun k =>
    continuous_const.mul (continuous_trRayFB θ _ 0 a)
  have hsum : ∑ k ∈ Finset.range N, ε ^ k * ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r =
      ∫ r in (0 : ℝ)..R, ∑ k ∈ Finset.range N, ε ^ k * trRayFB θ 0 (transED k) a r := by
    rw [intervalIntegral.integral_finsetSum fun k _ => (hc2 k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm
  have hpt : ∀ r : ℝ, w * (trDir θ * transIntD ν a ((r : ℂ) * trDir θ / w)) -
      ∑ k ∈ Finset.range N, ε ^ k * trRayFB θ 0 (transED k) a r =
      trDir θ * cubE a (r * trDir θ) * (transFD a (r * trDir θ) ε -
        ∑ k ∈ Finset.range N, bEval (transED k) a (r * trDir θ) * ε ^ k) := fun r => by
    rw [transIntD_div_cbrt hν, mul_sub, Finset.mul_sum]
    congr 1
    · rw [mul_left_comm, mul_inv_cancel_left₀ hw]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [trRayFB_eq]
      ring
  have hW := integrableOn_weight (by positivity : 0 < κ / 12) (2 * ‖a‖) (N + 1)
  rw [hsum, transJg, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun k _ => hc2 k).intervalIntegrable _ _)]
  set g : ℝ → ℝ := fun r => ‖ε‖ ^ N * (6 / lam ^ N *
    ((1 + r ^ 2) ^ (N + 1) * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r)))
  have hg : IntegrableOn g (Ioi 0) := (hW.const_mul _).const_mul _
  have hgn : ∀ r, 0 ≤ r → 0 ≤ g r := fun r _ => by simp only [g]; positivity
  have hbd : ∀ r ∈ Ioc (0 : ℝ) R, ‖w * (trDir θ * transIntD ν a ((r : ℂ) * trDir θ / w)) -
      ∑ k ∈ Finset.range N, ε ^ k * trRayFB θ 0 (transED k) a r‖ ≤ g r := fun r hr => by
    have hr0 : 0 ≤ r := le_of_lt hr.1
    have hs : ‖(r : ℂ) * trDir θ‖ = r := by
      rw [norm_mul, norm_trDir, Complex.norm_real, Real.norm_of_nonneg hr0, mul_one]
    have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hr.2 2
    have hF := transFD_expansion_bound a ((r : ℂ) * trDir θ) ε hl0 hl1 (by
      rw [hs]; refine le_trans ?_ hε; gcongr) N
    rw [hs] at hF
    have hE := norm_cubE_ray_le hθ a hr0
    have hexp : Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) * Real.exp (3 * lam * (r ^ 3 + ‖a‖ * r)) ≤
        Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (by linarith : 0 ≤ κ / 12 - 3 * lam) (pow_nonneg hr0 3),
        mul_nonneg (by linarith : 0 ≤ 1 - 3 * lam) (mul_nonneg (norm_nonneg a) hr0)]
    rw [hpt, norm_mul, norm_mul, norm_trDir, one_mul]
    have hq : 0 ≤ (‖ε‖ * (1 + r ^ 2) / lam) ^ N := by positivity
    have hr1 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
    calc ‖cubE a (r * trDir θ)‖ * ‖transFD a (r * trDir θ) ε -
          ∑ k ∈ Finset.range N, bEval (transED k) a (r * trDir θ) * ε ^ k‖
        ≤ Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) *
          (6 * r * Real.exp (3 * lam * (r ^ 3 + ‖a‖ * r)) * (‖ε‖ * (1 + r ^ 2) / lam) ^ N) := by
          gcongr
      _ = 6 * r * (Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) * Real.exp (3 * lam * (r ^ 3 + ‖a‖ * r))) *
          (‖ε‖ * (1 + r ^ 2) / lam) ^ N := by ring
      _ ≤ 6 * r * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) * (‖ε‖ * (1 + r ^ 2) / lam) ^ N := by
          gcongr
      _ = 6 * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) * (‖ε‖ ^ N / lam ^ N) *
          (r * (1 + r ^ 2) ^ N) := by rw [div_pow, mul_pow]; ring
      _ ≤ 6 * Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) * (‖ε‖ ^ N / lam ^ N) *
          (1 + r ^ 2) ^ (N + 1) := by
          gcongr
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = g r := by simp only [g]; ring
  calc _ ≤ ∫ r in (0 : ℝ)..R, g r :=
        intervalIntegral.norm_integral_le_of_norm_le hR (Eventually.of_forall fun r hr => hbd r hr)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hg.mono_set Ioc_subset_Ioi_self))
    _ ≤ ∫ r in Ioi (0 : ℝ), g r := by
        rw [intervalIntegral.integral_of_le hR]
        exact setIntegral_mono_set hg ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun r hr => hgn r (le_of_lt hr))) (ae_of_all _ Ioc_subset_Ioi_self)
    _ = _ := by simp only [g]; rw [integral_const_mul, integral_const_mul]

theorem transJD_expand_unif {κ lam : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl0 : 0 < lam)
    (hl : lam ≤ κ / 36) {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ a : ℂ, ‖a‖ ≤ A → ∀ θ : ℝ, Real.cos (3 * θ) ≤ -κ →
      ∀ ν : ℂ, ν ≠ 0 → ∀ R : ℝ, 0 ≤ R → 2 * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ * (1 + R ^ 2) ≤ lam →
      ‖ν ^ (1 / 3 : ℂ) * transJg ν (transIntD ν a) θ R - ∑ k ∈ Finset.range N,
          ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k * trRayIB θ 0 (transED k) a‖ ≤
        C₁ * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ ^ N + C₂ * Real.exp (-(κ / 12 * R ^ 3)) := by
  have hW := integrableOn_weight (by positivity : 0 < κ / 12) (2 * A) (N + 1)
  refine ⟨6 / lam ^ N * ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ (N + 1) *
      Real.exp (-(κ / 12 * r ^ 3) + 2 * A * r),
    ∑ k ∈ Finset.range N, ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transED k) r,
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r _ => by positivity),
    Finset.sum_nonneg fun k _ => setIntegral_nonneg measurableSet_Ioi fun r hr =>
      trBU_nonneg κ hA _ 0 (le_of_lt hr),
    fun a ha θ hθ ν hν R hR hε => ?_⟩
  set ε := (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2
  have hε1 : ‖ε‖ ≤ 1 := by nlinarith [norm_nonneg ε, sq_nonneg R]
  have h1 := transJD_sub_sum hκ hκ1 hθ hl0 hl a N hν hR hε
  have hWa := integrableOn_weight (by positivity : 0 < κ / 12) (2 * ‖a‖) (N + 1)
  have hmono : ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ (N + 1) *
        Real.exp (-(κ / 12 * r ^ 3) + 2 * ‖a‖ * r) ≤
      ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ (N + 1) * Real.exp (-(κ / 12 * r ^ 3) + 2 * A * r) := by
    refine setIntegral_mono_on hWa hW measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := le_of_lt hr
    gcongr
  have h1' : ‖ν ^ (1 / 3 : ℂ) * transJg ν (transIntD ν a) θ R - ∑ k ∈ Finset.range N, ε ^ k *
      ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r‖ ≤
      ‖ε‖ ^ N * (6 / lam ^ N * ∫ r in Ioi (0 : ℝ),
        (1 + r ^ 2) ^ (N + 1) * Real.exp (-(κ / 12 * r ^ 3) + 2 * A * r)) :=
    h1.trans (by gcongr)
  have h2 : ‖(∑ k ∈ Finset.range N, ε ^ k * ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r) -
      ∑ k ∈ Finset.range N, ε ^ k * trRayIB θ 0 (transED k) a‖ ≤
      Real.exp (-(κ / 12 * R ^ 3)) * ∑ k ∈ Finset.range N,
        ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transED k) r := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, norm_mul, norm_pow, norm_sub_rev]
    have hBU : ∫ r in Ioi (0 : ℝ), trB κ 0 (transED k) a r ≤
        ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transED k) r :=
      setIntegral_mono_on (trB_integrable hκ _ 0 a) (trBU_integrable hκ A _ 0) measurableSet_Ioi
        fun r hr => trB_le_trBU κ _ 0 ha (le_of_lt hr)
    calc ‖ε‖ ^ k * ‖trRayIB θ 0 (transED k) a - ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r‖
        ≤ 1 * (Real.exp (-(κ / 12 * R ^ 3)) * ∫ r in Ioi (0 : ℝ), trBU κ A 0 (transED k) r) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hε1
          · exact (trRayFB_tail hκ hθ _ a hR).trans (by gcongr)
      _ = _ := one_mul _
  calc _ = ‖(ν ^ (1 / 3 : ℂ) * transJg ν (transIntD ν a) θ R - ∑ k ∈ Finset.range N, ε ^ k *
          ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r) +
        ((∑ k ∈ Finset.range N, ε ^ k * ∫ r in (0 : ℝ)..R, trRayFB θ 0 (transED k) a r) -
          ∑ k ∈ Finset.range N, ε ^ k * trRayIB θ 0 (transED k) a)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1' h2)
    _ = _ := by ring

theorem transJD_expand {κ lam : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl0 : 0 < lam) (hl : lam ≤ κ / 36)
    (a : ℂ) (N : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ θ : ℝ, Real.cos (3 * θ) ≤ -κ → ∀ ν : ℂ, ν ≠ 0 → ∀ R : ℝ,
      0 ≤ R → 2 * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ * (1 + R ^ 2) ≤ lam →
      ‖ν ^ (1 / 3 : ℂ) * transJg ν (transIntD ν a) θ R - ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
          trRayIB θ 0 (transED k) a‖ ≤
        C₁ * ‖(ν ^ (1 / 3 : ℂ))⁻¹ ^ 2‖ ^ N + C₂ * Real.exp (-(κ / 12 * R ^ 3)) := by
  obtain ⟨C₁, C₂, h1, h2, h⟩ := transJD_expand_unif hκ hκ1 hl0 hl (norm_nonneg a) N
  exact ⟨C₁, C₂, h1, h2, h a le_rfl⟩

/-! ### Assembly for the derivative -/

/-- **The raw expansion of `H⁽¹⁾′`**: `πi H⁽¹⁾′ = w⁻² ∑_{k<N} ε^k (I_{π/3} − I_π)[e′_k] + O(|w|^{−(2N+2)})`. -/
theorem transH1D_raw_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) - (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 *
          ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
            (trRayIB (π / 3) 0 (transED k) a - trRayIB π 0 (transED k) a)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * N + 2) := by
  set κ := Real.sin δ
  have hκ : 0 < κ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hκ1 : κ ≤ 1 := Real.sin_le_one δ
  set lam := κ / 36
  have hl0 : 0 < lam := by positivity
  set ρ := lam / 2
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by simp only [ρ, lam]; linarith
  obtain ⟨Cf, cf, Rf, hcf, hfar⟩ := transH1D_far_unif hδ0 hδ hA hρ0 hρ1
  obtain ⟨C₁, C₂, hC₁, hC₂, hJ⟩ := transJD_expand_unif hκ hκ1 hl0 le_rfl hA N
  set M := 2 * N + 2
  set m0 := max 1 (4 / lam)
  set c₂ := κ / 12 * ρ ^ 3
  have hc₂ : 0 < c₂ := by positivity
  set Af := (M.factorial : ℝ) / cf ^ M
  set B := (M.factorial : ℝ) / c₂ ^ M
  have hAf : 0 ≤ Af := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨|Cf| * Af + 2 * (C₁ + C₂ * B), max Rf (m0 ^ 3), fun a ha ν hφ hR => ?_⟩
  have hR2 : m0 ^ 3 ≤ ‖ν‖ := (le_max_right _ _).trans hR
  have hn0 : 0 < ‖ν‖ := lt_of_lt_of_le (by positivity) hR2
  have hν : ν ≠ 0 := norm_pos_iff.1 hn0
  set w := ν ^ (1 / 3 : ℂ)
  set m := ‖w‖
  have hm3 : m ^ 3 = ‖ν‖ := by simp only [m, w]; rw [← norm_pow, cbrt_cube]
  have hm0 : 0 < m := norm_cbrt_pos hν
  have hmm0 : m0 ≤ m := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hm0.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hmm0
  have hml : 4 / lam ≤ m := (le_max_right _ _).trans hmm0
  have hmi : m⁻¹ ≤ lam / 4 := by
    rw [inv_le_comm₀ hm0 (by positivity), inv_div]; exact hml
  have hmi0 : 0 ≤ m⁻¹ := inv_nonneg.2 hm0.le
  have hmi1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  set ε := w⁻¹ ^ 2
  have hεn : ‖ε‖ = m⁻¹ ^ 2 := by simp only [ε, norm_pow, norm_inv, m]
  have hε : 2 * ‖ε‖ * (1 + (ρ * m) ^ 2) ≤ lam := by
    rw [hεn]
    have h2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one hmi0 hmi1 two_ne_zero
    calc 2 * m⁻¹ ^ 2 * (1 + (ρ * m) ^ 2) = 2 * m⁻¹ ^ 2 + 2 * ρ ^ 2 := by field_simp
      _ ≤ 2 * (lam / 4) + 2 * ρ ^ 2 := by linarith
      _ ≤ lam := by
          have : lam ≤ 1 := by simp only [lam]; linarith
          simp only [ρ]; nlinarith
  have hφ1 : -(π / 2 - δ) ≤ arg ν := by linarith [neg_abs_le (arg ν)]
  have hφ2 : arg ν ≤ π / 2 - δ := (le_abs_self _).trans hφ
  have hθR : Real.cos (3 * (π / 3)) ≤ -κ := by
    rw [show 3 * (π / 3) = π by ring, Real.cos_pi]; linarith
  have hθL : Real.cos (3 * (π + arg ν / 3)) ≤ -κ := by
    rw [show 3 * (π + arg ν / 3) = arg ν + π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_pi]
    linarith [cos_ge_sin_delta hδ0.le hδ hφ1 hφ2]
  have hρm : 0 ≤ ρ * m := by positivity
  have hJR := hJ a ha _ hθR ν hν (ρ * m) hρm hε
  have hJL := hJ a ha _ hθL ν hν (ρ * m) hρm hε
  have hfar' := hfar a ha ν hφ ((le_max_left _ _).trans hR)
  -- exponentials against powers
  set X := m⁻¹ ^ M
  have hX0 : 0 ≤ X := by positivity
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-(c * ‖ν‖)) ≤ (M.factorial : ℝ) / c ^ M * X :=
    fun c hc => (trans_exp_neg_le_pow hc hn0 M).trans (by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [X]
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm0.le
        (hm3 ▸ le_self_pow₀ hm1 (by norm_num)) M))
  have hE2 : Real.exp (-(κ / 12 * (ρ * m) ^ 3)) ≤ B * X := by
    rw [show κ / 12 * (ρ * m) ^ 3 = c₂ * ‖ν‖ by rw [← hm3]; ring]
    exact hexp c₂ hc₂
  have hY : m⁻¹ ^ 2 * m⁻¹ ^ (2 * N) = X := by simp only [X, M]; rw [← pow_add]; ring_nf
  have hεN : ‖ε‖ ^ N = m⁻¹ ^ (2 * N) := by rw [hεn, ← pow_mul]
  -- the decomposition
  have hS : ∑ k ∈ Finset.range N, ε ^ k *
      (trRayIB (π / 3) 0 (transED k) a - trRayIB π 0 (transED k) a) =
      (∑ k ∈ Finset.range N, ε ^ k * trRayIB (π / 3) 0 (transED k) a) -
        ∑ k ∈ Finset.range N, ε ^ k * trRayIB (π + arg ν / 3) 0 (transED k) a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trRayIB_rotate_pi (by linarith) (by linarith)]
    ring
  rw [hS]
  have hw : w ≠ 0 := cbrt_ne_zero hν
  set J₁ := transJg ν (transIntD ν a) (π / 3) (ρ * m)
  set J₂ := transJg ν (transIntD ν a) (π + arg ν / 3) (ρ * m)
  set S₁ := ∑ k ∈ Finset.range N, ε ^ k * trRayIB (π / 3) 0 (transED k) a
  set S₂ := ∑ k ∈ Finset.range N, ε ^ k * trRayIB (π + arg ν / 3) 0 (transED k) a
  have hdec : π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) - w⁻¹ ^ 2 * (S₁ - S₂) =
      (π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) - (transLocLD ν a ρ + transLocRD ν a ρ)) +
        w⁻¹ ^ 2 * ((w * J₁ - S₁) - (w * J₂ - S₂)) := by
    have hloc := transLoc_eq_gen hν (transIntD ν a) ρ
    change transLocLD ν a ρ + transLocRD ν a ρ = w⁻¹ * (J₁ - J₂) at hloc
    rw [hloc]; field_simp; ring
  have he1 : ‖w * J₁ - S₁‖ ≤ C₁ * m⁻¹ ^ (2 * N) + C₂ * (B * X) := by
    rw [← hεN]; exact hJR.trans (by gcongr)
  have he2 : ‖w * J₂ - S₂‖ ≤ C₁ * m⁻¹ ^ (2 * N) + C₂ * (B * X) := by
    rw [← hεN]; exact hJL.trans (by gcongr)
  have he0 : ‖π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) - (transLocLD ν a ρ + transLocRD ν a ρ)‖ ≤
      |Cf| * (Af * X) :=
    hfar'.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (hexp cf hcf) (abs_nonneg _)))
  have h12 : m⁻¹ ^ 2 * (‖w * J₁ - S₁‖ + ‖w * J₂ - S₂‖) ≤ 2 * (C₁ * X + C₂ * B * X) := by
    have hBX : 0 ≤ C₂ * B * X := by positivity
    calc m⁻¹ ^ 2 * (‖w * J₁ - S₁‖ + ‖w * J₂ - S₂‖)
        ≤ m⁻¹ ^ 2 * (2 * (C₁ * m⁻¹ ^ (2 * N) + C₂ * (B * X))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (C₁ * (m⁻¹ ^ 2 * m⁻¹ ^ (2 * N)) + m⁻¹ ^ 2 * (C₂ * B * X)) := by ring
      _ ≤ 2 * (C₁ * X + C₂ * B * X) := by
          rw [hY]
          have := mul_le_of_le_one_left hBX (pow_le_one₀ (n := 2) hmi0 hmi1)
          linarith
  rw [hdec]
  calc _ ≤ ‖π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) - (transLocLD ν a ρ + transLocRD ν a ρ)‖ +
        m⁻¹ ^ 2 * (‖w * J₁ - S₁‖ + ‖w * J₂ - S₂‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_pow, norm_inv]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ |Cf| * (Af * X) + 2 * (C₁ * X + C₂ * B * X) := add_le_add he0 h12
    _ = _ := by ring

/-! ### The Airy form of the derivative -/

theorem transH1D_raw {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (N : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖π * I * ((hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2) - (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 *
          ∑ k ∈ Finset.range N, ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k *
            (trRayIB (π / 3) 0 (transED k) a - trRayIB π 0 (transED k) a)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * N + 2) := by
  obtain ⟨C, R, h⟩ := transH1D_raw_unif hδ0 hδ (norm_nonneg a) N
  exact ⟨C, R, h a le_rfl⟩

theorem transReduce_transED_zero_fst (a : ℂ) : tlEval (transReduce (transED 0)).1 a = 0 := by
  rw [← tlEval_norm, show tlNorm (transReduce (transED 0)).1 = [] by decide +kernel]
  rfl

/-- The reduced ray sum of the `e′_k`:
`∑_{k ≤ n} ε^k (I_{π/3} − I_π)[e′_k] = D₁ ∑_{k ≤ n} R_k ε^k + εD₀ ∑_{k<n} S_k ε^k`. -/
theorem trRayIB_sum_eq_D (a ε : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ε ^ k *
        (trRayIB (π / 3) 0 (transED k) a - trRayIB π 0 (transED k) a) =
      (trRayI (π / 3) 1 a - trRayI π 1 a) *
          ∑ k ∈ Finset.range (n + 1), tlEval (transRq k) a * ε ^ k +
        ε * (trRayI (π / 3) 0 a - trRayI π 0 a) *
          ∑ k ∈ Finset.range n, tlEval (transSq k) a * ε ^ k := by
  simp_rw [trRayIB_sub_eq_reduce cos_three_pi_div_three_neg cos_three_pi_neg]
  have hR : ∀ k, tlEval (transReduce (transED k)).2 a = tlEval (transRq k) a := fun k => by
    rw [transRq, tlEval_norm]
  have hS : ∀ k, tlEval (transReduce (transED (k + 1))).1 a = tlEval (transSq k) a := fun k => by
    rw [transSq, tlEval_norm]
  rw [show ∑ k ∈ Finset.range (n + 1), ε ^ k *
      (tlEval (transReduce (transED k)).1 a * (trRayI (π / 3) 0 a - trRayI π 0 a) +
        tlEval (transReduce (transED k)).2 a * (trRayI (π / 3) 1 a - trRayI π 1 a)) =
      (∑ k ∈ Finset.range (n + 1), ε ^ k * (tlEval (transReduce (transED k)).1 a *
        (trRayI (π / 3) 0 a - trRayI π 0 a))) +
      ∑ k ∈ Finset.range (n + 1), ε ^ k * (tlEval (transReduce (transED k)).2 a *
        (trRayI (π / 3) 1 a - trRayI π 1 a)) by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring]
  rw [Finset.sum_range_succ' (fun k => ε ^ k * (tlEval (transReduce (transED k)).1 a *
    (trRayI (π / 3) 0 a - trRayI π 0 a))), transReduce_transED_zero_fst]
  simp_rw [hR, hS]
  set D₀ := trRayI (π / 3) 0 a - trRayI π 0 a
  set D₁ := trRayI (π / 3) 1 a - trRayI π 1 a
  simp only [zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  have e1 : ∑ k ∈ Finset.range n, ε ^ (k + 1) * (tlEval (transSq k) a * D₀) =
      ∑ k ∈ Finset.range n, ε * D₀ * (tlEval (transSq k) a * ε ^ k) :=
    Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ Finset.range (n + 1), ε ^ k * (tlEval (transRq k) a * D₁) =
      ∑ k ∈ Finset.range (n + 1), D₁ * (tlEval (transRq k) a * ε ^ k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  ring

/-- **`H⁽¹⁾′` in the transition region, Airy form** (`|ph ν| ≤ ½π − δ`, `ε = w⁻²`,
`z = −2^{1/3}a`, `H′ = (H_{ν−1} − H_{ν+1})/2`):
`H′ = −2^{2/3}ε(Ai′ − iBi′)(z) ∑_{k<n} R_k ε^k + 2^{1/3}ε²(Ai − iBi)(z) ∑_{k<n} S_k ε^k
  + O(|w|^{−(2n+2)})`. -/
theorem transH1D_airy_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖(hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2 -
          (-((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 *
              (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 *
              (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C₀, R₀, h⟩ := transH1D_raw_unif hδ0 hδ hA (n + 1)
  have hAiD : Continuous airyAiD :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyAiD z).continuousAt
  have hBiD : Continuous airyBiD :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyBiD z).continuousAt
  have hRp : Continuous (tlEval (transRq n)) :=
    continuous_iff_continuousAt.2 fun z => (tlEval_deriv_aux _ z).1.continuousAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
    (f := fun a : ℂ => -(cbrt2 ^ 2 * (π * I * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))))) *
      tlEval (transRq n) a) (by fun_prop)
  refine ⟨(|C₀| + K) / π, max 1 R₀, fun a ha ν hφ hR => ?_⟩
  set D₀ := trRayI (π / 3) 0 a - trRayI π 0 a
  set D₁ := trRayI (π / 3) 1 a - trRayI π 1 a
  set Rn := tlEval (transRq n) a
  have hn1 : 1 ≤ ‖ν‖ := (le_max_left _ _).trans hR
  have hν : ν ≠ 0 := by intro h; rw [h, norm_zero] at hn1; linarith
  have h' := h a ha ν hφ ((le_max_right _ _).trans hR)
  set w := ν ^ (1 / 3 : ℂ)
  set m := ‖w‖
  have hm0 : 0 < m := norm_cbrt_pos hν
  have hm3 : m ^ 3 = ‖ν‖ := by simp only [m, w]; rw [← norm_pow, cbrt_cube]
  have hm1 : 1 ≤ m := by
    by_contra hc; push Not at hc
    have := pow_lt_one₀ hm0.le hc (by norm_num : (3 : ℕ) ≠ 0); linarith
  have hmi0 : 0 ≤ m⁻¹ := inv_nonneg.2 hm0.le
  have hmi1 : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  set ε := w⁻¹ ^ 2
  rw [trRayIB_sum_eq_D, Finset.sum_range_succ] at h'
  set SR := ∑ k ∈ Finset.range n, tlEval (transRq k) a * ε ^ k
  set SS := ∑ k ∈ Finset.range n, tlEval (transSq k) a * ε ^ k
  have hD₀ : D₀ = cbrt2 * (π * I * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a)))) :=
    trRayI_H1 a
  have hD₁ : D₁ = -(cbrt2 ^ 2 * (π * I * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))))) :=
    trRayI_H1_one a
  set Hd := (hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2
  have hkey : (π * I : ℂ) * (Hd -
      (-((cbrt2 : ℂ) ^ 2 * ε * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) * SR) +
        (cbrt2 : ℂ) * ε ^ 2 * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) * SS)) =
      (π * I * Hd - ε * (D₁ * (SR + Rn * ε ^ n) + ε * D₀ * SS)) + ε * (D₁ * Rn) * ε ^ n := by
    rw [hD₀, hD₁]; ring
  have hnorm : ‖(π * I : ℂ)‖ = π := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hεn : ‖ε‖ = m⁻¹ ^ 2 := by simp only [ε, norm_pow, norm_inv, m]
  have hb : π * ‖Hd -
      (-((cbrt2 : ℂ) ^ 2 * ε * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) * SR) +
        (cbrt2 : ℂ) * ε ^ 2 * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) * SS)‖ ≤
      (|C₀| + ‖D₁ * Rn‖) * m⁻¹ ^ (2 * n + 2) := by
    rw [← hnorm, ← norm_mul, hkey]
    refine (norm_add_le _ _).trans ?_
    have h1 : C₀ * m⁻¹ ^ (2 * (n + 1) + 2) ≤ |C₀| * m⁻¹ ^ (2 * n + 2) :=
      mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hmi0 hmi1 (by omega)) (by positivity)
        (abs_nonneg _)
    have h2 : ‖ε * (D₁ * Rn) * ε ^ n‖ = ‖D₁ * Rn‖ * m⁻¹ ^ (2 * n + 2) := by
      have hεp : ‖ε ^ n‖ = (m⁻¹ ^ 2) ^ n := by rw [norm_pow, hεn]
      rw [norm_mul, norm_mul, hεp, hεn, ← pow_mul, pow_add]; ring
    rw [h2]
    linarith [h'.trans h1]
  have hDK : ‖D₁ * Rn‖ ≤ K := by rw [hD₁]; exact hK a (mem_closedBall_zero_iff.2 ha)
  have := mul_le_mul_of_nonneg_right (add_le_add_left hDK |C₀|) (pow_nonneg hmi0 (2 * n + 2))
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith


theorem transH1D_airy {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖(hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2 -
          (-((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 *
              (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 *
              (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C, R, h⟩ := transH1D_airy_unif hδ0 hδ (norm_nonneg a) n
  exact ⟨C, R, h a le_rfl⟩

end Azurite.DLMF
