/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransAiry
public import Azurite.Texts.DLMF.Chapter10.Section19
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# The local expansion at the saddle (transition region)

For fixed `a`, `s` the correction to the exponent `s³/6 + as` is the entire function
`G(ε) = ∑_{j≥1} c_j ε^j`, `c_j = s^{2j+3}/(2j+3)! + a s^{2j+1}/(2j+1)!` (`transG`), and the
coefficients `e_k = bEval (transE k) a s` of the generating procedure satisfy
`k e_k = ∑_{j=1}^{k} j c_j e_{k−j}` (`transE_recur`), so that they are the Taylor coefficients of
`exp G` at `0`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Evaluating bivariate lists -/

/-- `∑ⱼ eⱼ(a) sʲ`. -/
noncomputable def bEval (e : BPoly) (a s : ℂ) : ℂ := e.foldr (fun c acc => tlEval c a + s * acc) 0

@[simp] theorem bEval_nil (a s : ℂ) : bEval [] a s = 0 := rfl

@[simp] theorem bEval_cons (c : QPoly) (e : BPoly) (a s : ℂ) :
    bEval (c :: e) a s = tlEval c a + s * bEval e a s := rfl

theorem bEval_add (e f : BPoly) (a s : ℂ) : bEval (tlBAdd e f) a s = bEval e a s + bEval f a s := by
  induction e generalizing f with
  | nil => cases f <;> simp [tlBAdd]
  | cons c e ih =>
    cases f with
    | nil => simp [tlBAdd]
    | cons d f => simp only [tlBAdd, bEval_cons, ih, tlEval_add]; ring

theorem bEval_scale (c : ℚ) (e : BPoly) (a s : ℂ) : bEval (tlBScale c e) a s = c * bEval e a s := by
  induction e with
  | nil => simp [tlBScale]
  | cons d e ih =>
    simp only [tlBScale, List.map_cons, bEval_cons, tlEval_scale] at ih ⊢
    rw [ih]; ring

theorem bEval_mulq (c : QPoly) (e : BPoly) (a s : ℂ) :
    bEval (tlBMulq c e) a s = tlEval c a * bEval e a s := by
  induction e with
  | nil => simp [tlBMulq]
  | cons d e ih =>
    simp only [tlBMulq, List.map_cons, bEval_cons, tlEval_mul] at ih ⊢
    rw [ih]; ring

theorem bEval_mul (e f : BPoly) (a s : ℂ) : bEval (tlBMul e f) a s = bEval e a s * bEval f a s := by
  induction e with
  | nil => simp [tlBMul]
  | cons c e ih => simp only [tlBMul, bEval_add, bEval_mulq, bEval_cons, ih, tlEval_nil]; ring

theorem bEval_mono (c : QPoly) (j : ℕ) (a s : ℂ) : bEval (tlBMono c j) a s = tlEval c a * s ^ j := by
  induction j with
  | zero => simp [tlBMono]
  | succ j ih => simp only [tlBMono, bEval_cons, tlEval_nil, ih]; ring

theorem bEval_foldr_add (l : List BPoly) (a s : ℂ) :
    bEval (l.foldr tlBAdd []) a s = (l.map fun e => bEval e a s).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp [bEval_add, ih]

/-- `c_j = s^{2j+3}/(2j+3)! + a s^{2j+1}/(2j+1)!`. -/
noncomputable def transCC (a s : ℂ) (j : ℕ) : ℂ :=
  s ^ (2 * j + 3) / ((2 * j + 3)! : ℂ) + a * s ^ (2 * j + 1) / ((2 * j + 1)! : ℂ)

theorem bEval_transC (j : ℕ) (a s : ℂ) : bEval (transC j) a s = transCC a s j := by
  simp only [transC, bEval_add, bEval_mono, transCC]
  simp
  ring

theorem list_sum_map_range (g : ℕ → ℂ) (k : ℕ) :
    ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem bEval_transNext (l : List BPoly) (k : ℕ) (a s : ℂ) :
    bEval (transNext l k) a s = ∑ i ∈ Finset.range k,
      ((i + 1 : ℕ) : ℂ) * transCC a s (i + 1) * bEval (l.getD (k - 1 - i) []) a s := by
  rw [transNext, bEval_foldr_add, List.map_map, list_sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, bEval_scale, bEval_mul, bEval_transC]
  push_cast; ring

theorem transEList_length (k : ℕ) : (transEList k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [transEList, ih]

theorem transEList_getD (k : ℕ) : ∀ i ≤ k, (transEList k).getD i [] = transE i := by
  induction k with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · rw [show transEList (k + 1) = transEList k ++ _ from rfl,
        List.getD_append _ _ _ _ (by rw [transEList_length]; exact h), ih i (by omega)]
    · obtain rfl : i = k + 1 := by omega
      rfl

theorem transE_succ (k : ℕ) :
    transE (k + 1) = tlBScale (1 / ((k + 1 : ℕ) : ℚ)) (transNext (transEList k) (k + 1)) := by
  rw [transE, show transEList (k + 1) = transEList k ++
    [tlBScale (1 / ((k + 1 : ℕ) : ℚ)) (transNext (transEList k) (k + 1))] from rfl,
    List.getD_append_right _ _ _ _ (by rw [transEList_length])]
  simp [transEList_length]

/-- **The recursion** `(k+1) e_{k+1} = ∑_{i ≤ k} (i+1) c_{i+1} e_{k−i}`. -/
theorem transE_recur (k : ℕ) (a s : ℂ) :
    ((k + 1 : ℕ) : ℂ) * bEval (transE (k + 1)) a s = ∑ i ∈ Finset.range (k + 1),
      ((i + 1 : ℕ) : ℂ) * transCC a s (i + 1) * bEval (transE (k - i)) a s := by
  rw [transE_succ, bEval_scale, bEval_transNext]
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← mul_assoc]
  push_cast
  rw [show ((k : ℂ) + 1) * (1 / ((k : ℂ) + 1)) = 1 by field_simp, one_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [transEList_getD k (k - i) (by omega)]

theorem transE_zero (a s : ℂ) : bEval (transE 0) a s = 1 := by
  simp [transE, transEList, tlEval]

/-! ### `G` as a power series -/

/-- The coefficients of `G`: `0` at `n = 0`, `c_n` for `n ≥ 1`. -/
noncomputable def transGC (a s : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else transCC a s n

/-- The power series of `G`. -/
noncomputable def transGP (a s : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (transGC a s)

/-- `G(ε) = ∑_{j≥1} c_j εʲ`. -/
noncomputable def transG (a s : ℂ) (ε : ℂ) : ℂ := (transGP a s).sum ε

theorem norm_transGC_le (a s : ℂ) (n : ℕ) :
    ‖transGC a s n‖ ≤ ‖s‖ ^ 3 * (‖s‖ ^ 2) ^ n / n ! + ‖a‖ * ‖s‖ * (‖s‖ ^ 2) ^ n / n ! := by
  unfold transGC
  split_ifs with h
  · simp only [norm_zero]; positivity
  · unfold transCC
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_pow, Complex.norm_natCast, ← pow_mul,
        show ‖s‖ ^ (2 * n + 3) = ‖s‖ ^ 3 * ‖s‖ ^ (2 * n) by ring]
      gcongr
      · omega
    · rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, ← pow_mul,
        show ‖a‖ * ‖s‖ ^ (2 * n + 1) = ‖a‖ * ‖s‖ * ‖s‖ ^ (2 * n) by ring]
      gcongr
      · omega

theorem transGP_radius (a s : ℂ) : (transGP a s).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  have hsum : Summable fun n : ℕ => (‖s‖ ^ 3 * (‖s‖ ^ 2 * r) ^ n / n ! +
      ‖a‖ * ‖s‖ * (‖s‖ ^ 2 * r) ^ n / n !) :=
    ((Real.summable_pow_div_factorial (‖s‖ ^ 2 * r)).mul_left (‖s‖ ^ 3)).add
      ((Real.summable_pow_div_factorial (‖s‖ ^ 2 * r)).mul_left (‖a‖ * ‖s‖)) |>.congr
        fun n => by ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  have hp : ‖transGP a s n‖ ≤ ‖transGC a s n‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [transGP, transGC, FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero]
    · exact FormalMultilinearSeries.ofScalars_norm_le ℂ (transGC a s) n hn
  calc ‖transGP a s n‖ * (r : ℝ) ^ n ≤ ‖transGC a s n‖ * (r : ℝ) ^ n := by gcongr
    _ ≤ (‖s‖ ^ 3 * (‖s‖ ^ 2) ^ n / n ! + ‖a‖ * ‖s‖ * (‖s‖ ^ 2) ^ n / n !) * (r : ℝ) ^ n := by
        gcongr; exact norm_transGC_le a s n
    _ = _ := by rw [mul_pow]; ring

theorem transG_hasFPowerSeriesOnBall (a s : ℂ) :
    HasFPowerSeriesOnBall (transG a s) (transGP a s) 0 ⊤ := by
  have h := (transGP a s).hasFPowerSeriesOnBall (by rw [transGP_radius]; exact WithTop.top_pos)
  rwa [transGP_radius] at h

theorem transG_eq_tsum (a s ε : ℂ) : transG a s ε = ∑' n, transGC a s n * ε ^ n := by
  simp only [transG, FormalMultilinearSeries.sum, transGP,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem transG_analyticAt (a s z : ℂ) : AnalyticAt ℂ (transG a s) z :=
  (transG_hasFPowerSeriesOnBall a s).analyticAt_of_mem (by simp)

theorem transG_differentiable (a s : ℂ) : Differentiable ℂ (transG a s) := fun z =>
  (transG_analyticAt a s z).differentiableAt

theorem transG_contDiff (a s : ℂ) : ContDiff ℂ ⊤ (transG a s) :=
  contDiff_iff_contDiffAt.2 fun z => (transG_analyticAt a s z).contDiffAt

/-- `G⁽ⁿ⁾(0) = n! c_n`. -/
theorem iteratedDeriv_transG (a s : ℂ) (n : ℕ) :
    iteratedDeriv n (transG a s) 0 = n ! * transGC a s n := by
  have h := (transG_hasFPowerSeriesOnBall a s).factorial_smul (y := (1 : ℂ)) n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, transGP, FormalMultilinearSeries.ofScalars_apply_eq]
  simp [nsmul_eq_mul]

theorem transG_zero (a s : ℂ) : transG a s 0 = 0 := by
  have := iteratedDeriv_transG a s 0
  simpa [transGC] using this

/-! ### Taylor coefficients of `exp G` -/

/-- `f = exp ∘ G`. -/
noncomputable def transF (a s : ℂ) (ε : ℂ) : ℂ := cexp (transG a s ε)

theorem transF_contDiff (a s : ℂ) : ContDiff ℂ ⊤ (transF a s) :=
  Complex.contDiff_exp.comp (transG_contDiff a s)

theorem deriv_transF (a s : ℂ) :
    deriv (transF a s) = transF a s * deriv (transG a s) := by
  funext z
  exact ((transG_differentiable a s z).hasDerivAt.cexp).deriv

/-- **`f⁽ᵏ⁾(0) = k! e_k`**. -/
theorem iteratedDeriv_transF (a s : ℂ) (k : ℕ) :
    iteratedDeriv k (transF a s) 0 = k ! * bEval (transE k) a s := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [transF, transG_zero, transE_zero]
    · have hd : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (transG a s)) := by
        simpa using ((transG_contDiff a s).of_le le_top).iterate_deriv 1
      rw [iteratedDeriv_succ', deriv_transF,
        iteratedDeriv_mul ((transF_contDiff a s).contDiffAt.of_le le_top)
          (hd.contDiffAt.of_le (mod_cast le_top))]
      have hG : ∀ m, iteratedDeriv m (deriv (transG a s)) 0 = (m + 1)! * transGC a s (m + 1) := by
        intro m; rw [← iteratedDeriv_succ', iteratedDeriv_transG]
      simp only [hG]
      rw [show (k + 1)! * bEval (transE (k + 1)) a s =
        k ! * (((k + 1 : ℕ) : ℂ) * bEval (transE (k + 1)) a s) by push_cast [Nat.factorial_succ]; ring,
        transE_recur, Finset.mul_sum]
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ih j (by omega), show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
      simp only [transGC, show k - j + 1 ≠ 0 by omega, ite_false]
      have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega)
      have hc' : ((k.choose j : ℕ) : ℂ) * (j ! : ℂ) * ((k - j)! : ℂ) = (k ! : ℂ) := by
        exact_mod_cast hc
      rw [Nat.factorial_succ (k - j)]
      push_cast
      linear_combination ((k - j : ℕ) + 1 : ℂ) * transCC a s (k - j + 1) * bEval (transE j) a s * hc'

/-! ### The Taylor remainder (Cauchy estimates) -/

theorem transF_differentiable (a s : ℂ) : Differentiable ℂ (transF a s) :=
  fun z => ((transG_differentiable a s z).hasDerivAt.cexp).differentiableAt

theorem transF_hasSum (a s ε : ℂ) :
    HasSum (fun n => bEval (transE n) a s * ε ^ n) (transF a s ε) := by
  have h := Complex.hasSum_taylorSeries_on_ball (f := transF a s) (c := 0) (r := ‖ε‖ + 1)
    (transF_differentiable a s).differentiableOn (z := ε) (by simp)
  convert h using 1
  funext n
  rw [iteratedDeriv_transF, sub_zero, smul_eq_mul, smul_eq_mul]
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-- **Cauchy remainder**: if `|f| ≤ M` on `|z| = R` and `|ε| ≤ R/2`, then
`|f(ε) − ∑_{k<N} e_k εᵏ| ≤ 2M(|ε|/R)^N`. -/
theorem transF_taylor_bound (a s ε : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖transF a s z‖ ≤ M) (hε : ‖ε‖ ≤ R / 2) (N : ℕ) :
    ‖transF a s ε - ∑ k ∈ Finset.range N, bEval (transE k) a s * ε ^ k‖ ≤ 2 * M * (‖ε‖ / R) ^ N := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM R (by simp [abs_of_pos hR]))
  have hcoef : ∀ n, ‖bEval (transE n) a s‖ ≤ M / R ^ n := fun n => by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      (transF_differentiable a s).diffContOnCl hM
    rw [iteratedDeriv_transF, norm_mul, Complex.norm_natCast] at h
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [mul_div_assoc] at h
    exact le_of_mul_le_mul_left h hf
  set q := ‖ε‖ / R
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  have htail := (hasSum_nat_add_iff' N).2 (transF_hasSum a s ε)
  have hgeo : HasSum (fun n : ℕ => M * q ^ N * q ^ n) (M * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hb := htail.norm_le_of_bounded hgeo fun n => by
    rw [norm_mul, norm_pow]
    calc ‖bEval (transE (n + N)) a s‖ * ‖ε‖ ^ (n + N) ≤ M / R ^ (n + N) * ‖ε‖ ^ (n + N) := by
          gcongr; exact hcoef _
      _ = M * q ^ N * q ^ n := by
          simp only [q, div_pow]; rw [pow_add, pow_add]; field_simp
  refine hb.trans ?_
  have : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc M * q ^ N * (1 - q)⁻¹ ≤ M * q ^ N * 2 := by gcongr
    _ = 2 * M * q ^ N := by ring

/-- `‖G(z)‖ ≤ ∑ |c_n| |z|ⁿ ≤ (eᵘ − 1)(|s|³ + |a||s|)`, `u = |s|²|z|`. -/
theorem norm_transG_le (a s z : ℂ) :
    ‖transG a s z‖ ≤ (‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (Real.exp (‖s‖ ^ 2 * ‖z‖) - 1) := by
  rw [transG_eq_tsum]
  have hsum : HasSum (fun n : ℕ => (‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (if n = 0 then 0 else
      (‖s‖ ^ 2 * ‖z‖) ^ n / n !)) ((‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (Real.exp (‖s‖ ^ 2 * ‖z‖) - 1)) := by
    refine HasSum.mul_left _ ?_
    have h := (hasSum_nat_add_iff' 1).2 (hasSum_pow_div_factorial (‖s‖ ^ 2 * ‖z‖))
    refine (hasSum_nat_add_iff' 1).1 ?_
    convert h using 1
    · funext n; simp
    · simp
  have hs : Summable fun n => transGC a s n * z ^ n := by
    refine Summable.of_norm_bounded hsum.summable fun n => ?_
    rw [norm_mul, norm_pow]
    split_ifs with h
    · simp [transGC, h]
    · calc ‖transGC a s n‖ * ‖z‖ ^ n ≤ (‖s‖ ^ 3 * (‖s‖ ^ 2) ^ n / n ! +
            ‖a‖ * ‖s‖ * (‖s‖ ^ 2) ^ n / n !) * ‖z‖ ^ n := by gcongr; exact norm_transGC_le a s n
        _ = _ := by rw [mul_pow]; ring
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine (hs.norm.tsum_le_tsum (fun n => ?_) hsum.summable).trans hsum.tsum_eq.le
  rw [norm_mul, norm_pow]
  split_ifs with h
  · simp [transGC, h]
  · calc ‖transGC a s n‖ * ‖z‖ ^ n ≤ (‖s‖ ^ 3 * (‖s‖ ^ 2) ^ n / n ! +
          ‖a‖ * ‖s‖ * (‖s‖ ^ 2) ^ n / n !) * ‖z‖ ^ n := by gcongr; exact norm_transGC_le a s n
      _ = _ := by rw [mul_pow]; ring

theorem exp_sub_one_le_three_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1) : Real.exp u - 1 ≤ 3 * u := by
  have h1 := Real.add_one_le_exp (-u)
  have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp u ≤ 3 := (Real.exp_le_exp.2 hu).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  nlinarith [Real.exp_pos u]

/-- **The local expansion bound**: for `0 < λ ≤ 1` and `2|ε|(1 + |s|²) ≤ λ`,
`|e^{G(ε)} − ∑_{k<N} e_k εᵏ| ≤ 2 exp(3λ(|s|³ + |a||s|)) (|ε|(1 + |s|²)/λ)^N`. -/
theorem transF_expansion_bound (a s ε : ℂ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hε : 2 * ‖ε‖ * (1 + ‖s‖ ^ 2) ≤ lam) (N : ℕ) :
    ‖transF a s ε - ∑ k ∈ Finset.range N, bEval (transE k) a s * ε ^ k‖ ≤
      2 * Real.exp (3 * lam * (‖s‖ ^ 3 + ‖a‖ * ‖s‖)) * (‖ε‖ * (1 + ‖s‖ ^ 2) / lam) ^ N := by
  set R := lam / (1 + ‖s‖ ^ 2)
  have h1s : 0 < 1 + ‖s‖ ^ 2 := by positivity
  have hR : 0 < R := div_pos hl0 h1s
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖transF a s z‖ ≤
      Real.exp (3 * lam * (‖s‖ ^ 3 + ‖a‖ * ‖s‖)) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [transF, Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_transG_le a s z).trans ?_))
    have hu : ‖s‖ ^ 2 * ‖z‖ ≤ lam := by
      rw [hz]; simp only [R]
      rw [mul_div_assoc', div_le_iff₀ h1s]; nlinarith [sq_nonneg ‖s‖]
    have := exp_sub_one_le_three_mul (by positivity) (hu.trans hl1)
    have hpos : 0 ≤ ‖s‖ ^ 3 + ‖a‖ * ‖s‖ := by positivity
    calc (‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (Real.exp (‖s‖ ^ 2 * ‖z‖) - 1)
        ≤ (‖s‖ ^ 3 + ‖a‖ * ‖s‖) * (3 * lam) := by gcongr; linarith
      _ = _ := by ring
  have hεR : ‖ε‖ ≤ R / 2 := by
    simp only [R]; rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have h := transF_taylor_bound a s ε hR hM hεR N
  refine h.trans (le_of_eq ?_)
  simp only [R]; field_simp

/-! ### The exponent -/

/-- **The exponent at the saddle**: for `w ≠ 0` and `t = s/w`,
`w³(sinh t − t) + aw sinh t = s³/6 + as + G(w⁻²)`. -/
theorem transG_exponent (a s : ℂ) {w : ℂ} (hw : w ≠ 0) :
    w ^ 3 * (Complex.sinh (s / w) - s / w) + a * w * Complex.sinh (s / w) =
      s ^ 3 / 6 + a * s + transG a s (w⁻¹ ^ 2) := by
  set ε := w⁻¹ ^ 2
  have h := Complex.hasSum_sinh (s / w)
  have hA := (hasSum_nat_add_iff' 1).2 (h.mul_left (w ^ 3))
  have hB := (hasSum_nat_add_iff' 1).2 (h.mul_left (a * w))
  have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have eA : ∀ m : ℕ, w ^ 3 * ((s / w) ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1)! : ℂ)) =
      s ^ (2 * m + 3) * ε ^ m / ((2 * m + 3)! : ℂ) := fun m => by
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    simp only [ε, div_eq_mul_inv]
    linear_combination (s ^ (2 * m + 3) * w⁻¹ ^ (2 * m) * ((2 * m + 3)! : ℂ)⁻¹ *
      ((w * w⁻¹) ^ 2 + w * w⁻¹ + 1)) * hww
  have eB : ∀ m : ℕ, a * w * ((s / w) ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1)! : ℂ)) =
      a * s ^ (2 * m + 3) * ε ^ (m + 1) / ((2 * m + 3)! : ℂ) := fun m => by
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    simp only [ε, div_eq_mul_inv]
    linear_combination (a * s ^ (2 * m + 3) * w⁻¹ ^ (2 * m + 2) * ((2 * m + 3)! : ℂ)⁻¹) * hww
  simp only [eA, eB, Finset.sum_range_one, pow_one, zero_add, mul_zero, Nat.factorial_one,
    Nat.cast_one, div_one] at hA hB
  have hA' := (hasSum_nat_add_iff' 1).2 hA
  simp only [Finset.sum_range_one, pow_zero, mul_one] at hA'
  have hG : HasSum (fun n => transGC a s n * ε ^ n)
      ((w ^ 3 * Complex.sinh (s / w) - w ^ 3 * (s / w) - s ^ 3 / 6) +
        (a * w * Complex.sinh (s / w) - a * w * (s / w))) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.sum_range_one, transGC, ↓reduceIte, pow_zero, mul_one, sub_zero]
    convert hA'.add hB using 1
    · funext m
      simp only [show m + 1 ≠ 0 by omega, ite_false, transCC]
      ring_nf
    · norm_num
  rw [transG_eq_tsum, hG.tsum_eq]
  field_simp
  ring

end Azurite.DLMF
