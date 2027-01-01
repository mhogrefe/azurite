/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Hyp

@[expose] public section

/-!
# `𝐅(a, b; c; x)`, `|x| < 1`, is holomorphic in its parameters

The ratio of consecutive terms is at most `r′ < 1` from an index that depends only on a bound for
`|a|, |b|, |c|` (`exists_hypReg_uniform`), so the series converges locally uniformly in `(a, b, c)`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

theorem continuous_riseProd (n : ℕ) : Continuous fun a : ℂ => riseProd a n := by
  unfold riseProd; fun_prop

theorem differentiable_riseProd (n : ℕ) : Differentiable ℂ fun a : ℂ => riseProd a n := by
  unfold riseProd; fun_prop

theorem differentiable_inv_Gamma_add (n : ℕ) : Differentiable ℂ fun c : ℂ => (Gamma (c + n))⁻¹ :=
  Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const (n : ℂ))

theorem hypRegCoeff_eq_mul (a b c : ℂ) (n : ℕ) :
    hypRegCoeff a b c n = riseProd a n * riseProd b n * (n ! : ℂ)⁻¹ * (Gamma (c + n))⁻¹ := by
  rw [hypRegCoeff, div_eq_mul_inv, mul_inv]; ring

/-- A summable majorant of `(a)_n(b)_n x^n/(n!Γ(c + n))`, uniform for `|a|, |b|, |c| ≤ M`,
`|x| ≤ r < 1`. -/
theorem exists_hypReg_uniform (M : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ a b c : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ∀ n : ℕ,
      ‖hypRegCoeff a b c n‖ * r ^ n ≤ u n := by
  set q := (1 + r) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; linarith
  have hrq : r < q := by rw [hq]; linarith
  -- the ratio bound
  have t1 : Tendsto (fun n : ℕ => (M + 1 * (n : ℝ)) / (1 + 1 * n) *
      ((M + 1 * (n : ℝ)) / (-M + 1 * n)) * r) atTop (𝓝 r) := by
    have h1 := tendsto_add_mul_div_add_mul_atTop_nhds M 1 (1 : ℝ) (d := (1 : ℝ)) one_ne_zero
    have h2 := tendsto_add_mul_div_add_mul_atTop_nhds M (-M) (1 : ℝ) (d := (1 : ℝ)) one_ne_zero
    simpa using (h1.mul h2).mul_const r
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((t1.eventually_le_const hrq).and
    (eventually_gt_atTop ⌈M⌉₊))
  -- the first terms
  have hbd : ∀ n : ℕ, ∃ B : ℝ, ∀ a b c : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M →
      ‖hypRegCoeff a b c n‖ ≤ B := fun n => by
    have hK := (isCompact_closedBall (0 : ℂ) M).prod
      ((isCompact_closedBall (0 : ℂ) M).prod (isCompact_closedBall (0 : ℂ) M))
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (f := fun p : ℂ × ℂ × ℂ => hypRegCoeff p.1 p.2.1 p.2.2 n) (by
        simp only [hypRegCoeff_eq_mul]
        exact (((((continuous_riseProd n).comp continuous_fst).mul
          ((continuous_riseProd n).comp (continuous_fst.comp continuous_snd))).mul
            continuous_const).mul ((differentiable_inv_Gamma_add n).continuous.comp
              (continuous_snd.comp continuous_snd))).continuousOn)
    exact ⟨B, fun a b c ha hb hc => hB (a, b, c) ⟨mem_closedBall_zero_iff.2 ha,
      mem_closedBall_zero_iff.2 hb, mem_closedBall_zero_iff.2 hc⟩⟩
  choose B hB using hbd
  set S := ∑ n ∈ Finset.range (N + 1), |B n| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBS : ∀ n ≤ N, B n ≤ S := fun n hn => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun n => |B n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
  refine ⟨fun n => S / q ^ N * q ^ n, (summable_geometric_of_lt_one hq0.le hq1).mul_left _,
    fun a b c ha hb hc n => ?_⟩
  beta_reduce
  rcases le_total n N with hn | hn
  · have h1 : r ^ n ≤ q ^ n := by gcongr
    have h2 : 1 ≤ q ^ n / q ^ N := by
      rw [one_le_div (by positivity)]; exact pow_le_pow_of_le_one hq0.le hq1.le hn
    have h3 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
    calc _ ≤ S * 1 := by gcongr; exact (hB n a b c ha hb hc).trans (hBS n hn)
      _ ≤ S * (q ^ n / q ^ N) := by gcongr
      _ = _ := by ring
  · induction n, hn using Nat.le_induction with
    | base =>
      have h3 : r ^ N ≤ 1 := pow_le_one₀ hr0 hr1.le
      rw [div_mul_cancel₀ _ (by positivity)]
      calc _ ≤ S * 1 := by gcongr; exact (hB N a b c ha hb hc).trans (hBS N le_rfl)
        _ = S := mul_one S
    | succ n hn ih =>
      obtain ⟨h1, h2⟩ := hN n hn
      have hM : M < n := (Nat.le_ceil M).trans_lt (by exact_mod_cast h2)
      have hM0 : 0 ≤ M := (norm_nonneg a).trans ha
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hrec := congrArg norm (hypRegCoeff_succ a b c n)
      rw [norm_mul, norm_mul, norm_mul, norm_mul] at hrec
      have e1 : ‖(n : ℂ) + 1‖ = n + 1 := by
        rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
        push_cast; rfl
      have e2 : ‖a + n‖ ≤ M + n := (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
      have e3 : ‖b + n‖ ≤ M + n := (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
      have e4 : n - M ≤ ‖c + n‖ := by
        have := norm_sub_norm_le (n : ℂ) (-c)
        rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at this
        linarith
      rw [e1] at hrec
      have hp : 0 < (n + 1 : ℝ) * (n - M) := mul_pos (by linarith) (by linarith)
      have h5 : ‖hypRegCoeff a b c (n + 1)‖ ≤
          (M + n) * (M + n) / ((n + 1) * (n - M)) * ‖hypRegCoeff a b c n‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp]
        calc _ = (n + 1) * (n - M) * ‖hypRegCoeff a b c (n + 1)‖ := by ring
          _ ≤ (n + 1) * ‖c + n‖ * ‖hypRegCoeff a b c (n + 1)‖ := by gcongr
          _ = ‖a + n‖ * ‖b + n‖ * ‖hypRegCoeff a b c n‖ := hrec
          _ ≤ _ := by gcongr
      have h6 : (M + n) * (M + n) / ((n + 1) * (n - M)) * r ≤ q := by
        have : (M + 1 * (n : ℝ)) / (1 + 1 * n) * ((M + 1 * (n : ℝ)) / (-M + 1 * n)) =
            (M + n) * (M + n) / ((n + 1) * (n - M)) := by
          rw [div_mul_div_comm]; congr 1 <;> ring
        rwa [this] at h1
      have h7 : 0 ≤ ‖hypRegCoeff a b c n‖ * r ^ n := by positivity
      calc _ ≤ (M + n) * (M + n) / ((n + 1) * (n - M)) * ‖hypRegCoeff a b c n‖ * r ^ (n + 1) := by
            gcongr
        _ = (M + n) * (M + n) / ((n + 1) * (n - M)) * r * (‖hypRegCoeff a b c n‖ * r ^ n) := by
            rw [pow_succ]; ring
        _ ≤ q * (S / q ^ N * q ^ n) := mul_le_mul h6 ih h7 hq0.le
        _ = _ := by rw [pow_succ]; ring

/-- `z ↦ 𝐅(A(z), B(z); C(z); x)` is entire for entire `A`, `B`, `C` and `|x| < 1`. -/
theorem differentiable_hypRegSeries_param {A B C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (hC : Differentiable ℂ C) {x : ℂ} (hx : ‖x‖ < 1) :
    Differentiable ℂ fun z => hypRegSeries (A z) (B z) (C z) x := by
  intro z₀
  have hK := isCompact_closedBall z₀ 1
  obtain ⟨M1, h1⟩ := hK.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨M2, h2⟩ := hK.exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨M3, h3⟩ := hK.exists_bound_of_continuousOn hC.continuous.continuousOn
  set M := max M1 (max M2 M3)
  obtain ⟨u, hu, hub⟩ := exists_hypReg_uniform M (norm_nonneg x) hx
  have hd : DifferentiableOn ℂ (fun z => ∑' n : ℕ, hypRegCoeff (A z) (B z) (C z) n * x ^ n)
      (Metric.ball z₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) Metric.isOpen_ball
      fun n z hz => ?_
    · simp only [hypRegCoeff_eq_mul]
      exact ((((((differentiable_riseProd n).comp hA).mul ((differentiable_riseProd n).comp
        hB)).mul_const _).mul ((differentiable_inv_Gamma_add n).comp hC)).mul_const
          _).differentiableOn
    · have hz' := Metric.ball_subset_closedBall hz
      rw [norm_mul, norm_pow]
      exact hub _ _ _ ((h1 z hz').trans (le_max_left _ _))
        ((h2 z hz').trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((h3 z hz').trans ((le_max_right _ _).trans (le_max_right _ _))) n
  exact hd.differentiableAt (Metric.ball_mem_nhds z₀ one_pos)

theorem conj_riseProd (a : ℂ) (n : ℕ) :
    (starRingEnd ℂ) (riseProd ((starRingEnd ℂ) a) n) = riseProd a n := by
  simp [riseProd, map_prod]

/-- `𝐅` has real coefficients. -/
theorem conj_hypRegSeries (a b c : ℂ) (x : ℝ) :
    (starRingEnd ℂ) (hypRegSeries ((starRingEnd ℂ) a) ((starRingEnd ℂ) b) ((starRingEnd ℂ) c) x) =
      hypRegSeries a b c x := by
  rw [hypRegSeries, hypRegSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [hypRegCoeff, hypRegCoeff, map_mul, map_div₀, map_mul, map_mul, conj_riseProd, conj_riseProd,
    map_pow, conj_ofReal, map_natCast, ← Gamma_conj, map_add, conj_conj, map_natCast]

end Azurite.DLMF
