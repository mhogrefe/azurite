/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Fin

@[expose] public section

/-!
# DLMF §10.22(ii): integrals of products over `[0, x]`

**10.22.28** (`t(J_{ν−1}² − J_{ν+1}²) = 2ν(J_ν²)′`) and **10.22.29** by the fundamental theorem of
calculus; **10.22.27** by telescoping 10.22.28 and **10.22.30** by telescoping
`(J_k²)′ = J_kJ_{k−1} − J_kJ_{k+1}`, with the tails controlled by `norm_besselJ_shift_le_on`.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Nat

namespace Azurite.DLMF

/-- `m c^m/(m − N)!` is summable (`c ≥ 0`). -/
theorem summable_mul_pow_div_factorial_sub {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    Summable fun m : ℕ => (m : ℝ) * (c ^ m / (m - N)!) := by
  refine (summable_nat_add_iff (N + 1)).1 ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    ((Real.summable_pow_div_factorial c).mul_left ((N + 1) * c ^ (N + 1)))
  rw [show j + (N + 1) - N = j + 1 by omega, Nat.factorial_succ, pow_add]
  have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have hj : ((j + (N + 1) : ℕ) : ℝ) ≤ (N + 1) * (j + 1) := by push_cast; nlinarith
  push_cast
  push_cast at hj
  calc ((j : ℝ) + (N + 1)) * (c ^ j * c ^ (N + 1) / ((j + 1) * j !)) =
      ((j + (N + 1)) / (j + 1)) * (c ^ (N + 1) * (c ^ j / j !)) := by field_simp
    _ ≤ (N + 1) * (c ^ (N + 1) * (c ^ j / j !)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith
    _ = _ := by ring

/-- `t^n J_a(t)J_b(t)` is integrable on `[0, x]` when `n + ℜa + ℜb > −1`. -/
theorem intervalIntegrable_pow_besselJ_mul {a b : ℂ} (n : ℕ) (h : -1 < n + a.re + b.re) {x : ℝ}
    (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ n * besselJ a (t : ℂ) * besselJ b t) volume 0 x := by
  obtain ⟨Ca, hCa0, hCa⟩ := exists_norm_inv_Gamma_bound a
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_inv_Gamma_bound b
  set r := (n : ℝ) + a.re + b.re
  have hg : IntervalIntegrable (fun t : ℝ =>
      Ca * Cb * (1 / 2) ^ a.re * (1 / 2) ^ b.re * Real.exp (x ^ 2 / 2) * t ^ r) volume 0 x :=
    (intervalIntegrable_rpow' h).const_mul _
  refine hg.mono_fun ?_ ?_
  · rw [uIoc_of_le hx]
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
    exact (((continuous_ofReal.pow n).continuousAt.mul (continuousAt_besselJ_ofReal a ht.1)).mul
      (continuousAt_besselJ_ofReal b ht.1)).continuousWithinAt
  · rw [uIoc_of_le hx]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := norm_besselJ_ofReal_le hCa ht.1
    have h2 := norm_besselJ_ofReal_le hCb ht.1
    have ht0 := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hexp : Real.exp (t ^ 2 / 4) * Real.exp (t ^ 2 / 4) ≤ Real.exp (x ^ 2 / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [ht.2])
    have hr : t ^ (n : ℕ) * (t / 2) ^ a.re * (t / 2) ^ b.re =
        (1 / 2) ^ a.re * (1 / 2) ^ b.re * t ^ r := by
      simp only [r]
      rw [Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_natCast,
        Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 2), Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2),
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow,
        Real.one_rpow]
      field_simp
    calc t ^ n * ‖besselJ a (t : ℂ)‖ * ‖besselJ b (t : ℂ)‖ ≤
        t ^ n * (Ca * (t / 2) ^ a.re * Real.exp (t ^ 2 / 4)) *
          (Cb * (t / 2) ^ b.re * Real.exp (t ^ 2 / 4)) := by gcongr
      _ = Ca * Cb * (t ^ n * (t / 2) ^ a.re * (t / 2) ^ b.re) *
          (Real.exp (t ^ 2 / 4) * Real.exp (t ^ 2 / 4)) := by ring
      _ ≤ Ca * Cb * (t ^ n * (t / 2) ^ a.re * (t / 2) ^ b.re) * Real.exp (x ^ 2 / 2) := by
          gcongr
      _ = _ := by rw [hr]; ring

/-- **DLMF 10.22.28**: `∫_0^x t(J_{ν−1}²(t) − J_{ν+1}²(t))dt = 2νJ_ν²(x)` (`ℜν > 0`). -/
theorem dlmf_10_22_28 {ν : ℂ} (hν : 0 < ν.re) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * (besselJ (ν - 1) (t : ℂ) ^ 2 - besselJ (ν + 1) (t : ℂ) ^ 2) =
      2 * ν * besselJ ν (x : ℂ) ^ 2 := by
  have hν0 : ν ≠ 0 := by intro h; rw [h, zero_re] at hν; exact lt_irrefl _ hν
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => 2 * ν * besselJ ν (t : ℂ) ^ 2)
      ((t : ℂ) * (besselJ (ν - 1) (t : ℂ) ^ 2 - besselJ (ν + 1) (t : ℂ) ^ 2)) t := by
    intro t ht
    have hs : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    refine (((hasDerivAt_besselJ_ofReal_sub ν ht.1).pow 2).const_mul (2 * ν)).congr_deriv ?_
    have hr := besselJ_rec ν hs
    have e : besselJ (ν + 1) (t : ℂ) = 2 * ν / t * besselJ ν t - besselJ (ν - 1) t := by
      linear_combination hr
    rw [e]
    field_simp
    ring
  have hi1 := intervalIntegrable_pow_besselJ_mul (a := ν - 1) (b := ν - 1) 1 (by simp; linarith) hx
  have hi2 := intervalIntegrable_pow_besselJ_mul (a := ν + 1) (b := ν + 1) 1 (by simp; linarith) hx
  have hint : IntervalIntegrable (fun t : ℝ =>
      (t : ℂ) * (besselJ (ν - 1) (t : ℂ) ^ 2 - besselJ (ν + 1) (t : ℂ) ^ 2)) volume 0 x := by
    refine (hi1.sub hi2).congr fun t _ => ?_
    simp only [pow_one]; ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hx
    (((continuousOn_besselJ_Icc hν x).pow 2).const_smul (2 * ν)) hF hint]
  simp [besselJ_zero_arg hν0]

/-- **DLMF 10.22.29**: `∫_0^x tJ_0²(t)dt = ½x²(J_0²(x) + J_1²(x))`. -/
theorem dlmf_10_22_29 {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ 0 (t : ℂ) ^ 2 =
      1 / 2 * (x : ℂ) ^ 2 * (besselJ 0 (x : ℂ) ^ 2 + besselJ 1 (x : ℂ) ^ 2) := by
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt
      (fun t : ℝ => 1 / 2 * (t : ℂ) ^ 2 * (besselJ 0 (t : ℂ) ^ 2 + besselJ 1 (t : ℂ) ^ 2))
      ((t : ℂ) * besselJ 0 (t : ℂ) ^ 2) t := by
    intro t ht
    have hs : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have hT : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      have := (hasDerivAt_pow 2 (t : ℂ)).comp_ofReal
      simpa using this
    refine ((hT.const_mul (1 / 2 : ℂ)).mul (((hasDerivAt_besselJ_ofReal_sub 0 ht.1).pow 2).add
      ((hasDerivAt_besselJ_ofReal_sub 1 ht.1).pow 2))).congr_deriv ?_
    have hr := besselJ_rec 0 hs
    simp only [zero_sub, mul_zero, zero_div, zero_mul, zero_add, sub_self] at hr ⊢
    have e : besselJ (-1) (t : ℂ) = -besselJ 1 t := by linear_combination hr
    simp only [Pi.add_apply, Pi.pow_apply]
    rw [e]
    field_simp
    ring
  have hc0 := continuous_besselJ_zero_ofReal
  have hc1 := continuousOn_besselJ_Icc (μ := 1) (by simp) x
  have hcont : ContinuousOn (fun t : ℝ => 1 / 2 * (t : ℂ) ^ 2 *
      (besselJ 0 (t : ℂ) ^ 2 + besselJ 1 (t : ℂ) ^ 2)) (Icc 0 x) :=
    ((continuous_const.mul (continuous_ofReal.pow 2)).continuousOn).mul
      ((hc0.pow 2).continuousOn.add (hc1.pow 2))
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) * besselJ 0 (t : ℂ) ^ 2) volume 0 x :=
    (continuous_ofReal.mul (hc0.pow 2)).intervalIntegrable 0 x
  rw [integral_eq_sub_of_hasDerivAt_of_le hx hcont hF hint]
  simp

/-! ### Series: 10.22.27 and 10.22.30 -/

theorem hasSum_of_summable_of_tendsto {f : ℕ → ℂ} {L : ℂ} (hf : Summable f)
    (hL : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop (𝓝 L)) : HasSum f L := by
  rw [← tendsto_nhds_unique hf.hasSum.tendsto_sum_nat hL]; exact hf.hasSum

/-- `‖J_{ν+m}‖ ≤ Kq_m` on `(0, x]` with `q_m = (x/2)^m/(m − N)! → 0`, summable. -/
theorem besselJ_shift_control (ν : ℂ) {x : ℝ} (hx : 0 < x) : ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    (∀ m : ℕ, N ≤ m → ∀ t ∈ Ioc 0 x, ‖besselJ (ν + m) (t : ℂ)‖ ≤ K * ((x / 2) ^ m / (m - N)!)) ∧
    Summable (fun m : ℕ => (x / 2) ^ m / (m - N)!) ∧
    Summable (fun m : ℕ => (m : ℝ) * ((x / 2) ^ m / (m - N)!)) ∧
    Tendsto (fun m : ℕ => (x / 2) ^ m / (m - N)!) atTop (𝓝 0) := by
  obtain ⟨N, B, hB0, hB⟩ := norm_besselJ_shift_le_on ν hx
  refine ⟨N, B * Real.exp (x ^ 2 / 4) * (x / 2) ^ ν.re, by positivity, hB,
    summable_pow_div_factorial_sub _ N, summable_mul_pow_div_factorial_sub (by positivity) N,
    (summable_pow_div_factorial_sub _ N).tendsto_atTop_zero⟩

/-- **DLMF 10.22.27**: `∫_0^x tJ_{ν−1}²(t)dt = 2∑_{k≥0}(ν + 2k)J_{ν+2k}²(x)` (`ℜν > 0`). -/
theorem dlmf_10_22_27 {ν : ℂ} (hν : 0 < ν.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * (ν + 2 * k) * besselJ (ν + 2 * k) (x : ℂ) ^ 2)
      (∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (ν - 1) (t : ℂ) ^ 2) := by
  have hint : ∀ μ : ℂ, -1 < 1 + 2 * μ.re →
      IntervalIntegrable (fun t : ℝ => (t : ℂ) * besselJ μ (t : ℂ) ^ 2) volume 0 x := by
    intro μ hμ
    refine (intervalIntegrable_pow_besselJ_mul (a := μ) (b := μ) 1 (by simp; linarith)
      hx.le).congr fun t _ => ?_
    simp only [pow_one]; ring
  have hstep : ∀ μ : ℂ, 0 < μ.re →
      ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (μ - 1) (t : ℂ) ^ 2 = 2 * μ * besselJ μ (x : ℂ) ^ 2 +
        ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (μ + 1) (t : ℂ) ^ 2 := by
    intro μ hμ
    have h := dlmf_10_22_28 hμ hx.le
    have e : (fun t : ℝ => (t : ℂ) * (besselJ (μ - 1) (t : ℂ) ^ 2 - besselJ (μ + 1) (t : ℂ) ^ 2)) =
        fun t : ℝ => (t : ℂ) * besselJ (μ - 1) (t : ℂ) ^ 2 - (t : ℂ) * besselJ (μ + 1) (t : ℂ) ^ 2 := by
      funext t; ring
    rw [e, integral_sub (hint _ (by simp; linarith)) (hint _ (by simp; linarith))] at h
    linear_combination h
  have hpart : ∀ n : ℕ, ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (ν - 1) (t : ℂ) ^ 2 =
      ∑ k ∈ Finset.range n, 2 * (ν + 2 * k) * besselJ (ν + 2 * k) (x : ℂ) ^ 2 +
        ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (ν - 1 + (2 * n : ℕ)) (t : ℂ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ]
      have h := hstep (ν + 2 * n) (by simp; positivity)
      push_cast at h ⊢
      rw [show ν - 1 + 2 * (n : ℂ) = ν + 2 * n - 1 by ring,
        show ν - 1 + 2 * ((n : ℂ) + 1) = ν + 2 * n + 1 by ring, h]
      ring
  -- the tail
  obtain ⟨N, K, hK0, hK, hq, -, hq0⟩ := besselJ_shift_control (ν - 1) hx
  have htail : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..x,
      (t : ℂ) * besselJ (ν - 1 + (2 * n : ℕ)) (t : ℂ) ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
    have hq2 := hq0.comp h2
    refine squeeze_zero_norm' (a := fun n : ℕ => x * (x * (K * ((x / 2) ^ (2 * n) / (2 * n - N)!)) ^ 2))
      ?_ ?_
    · filter_upwards [h2.eventually (eventually_ge_atTop N)] with n hn
      have := norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t : ℝ =>
        (t : ℂ) * besselJ (ν - 1 + (2 * n : ℕ)) (t : ℂ) ^ 2)
        (C := x * (K * ((x / 2) ^ (2 * n) / (2 * n - N)!)) ^ 2) (fun t ht => by
          rw [uIoc_of_le hx.le] at ht
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          exact mul_le_mul ht.2 (pow_le_pow_left₀ (norm_nonneg _) (hK _ hn t ht) 2)
            (by positivity) hx.le)
      rw [sub_zero, abs_of_pos hx] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    · have : Tendsto (fun n : ℕ => x * (x * (K * ((x / 2) ^ (2 * n) / (2 * n - N)!)) ^ 2)) atTop
          (𝓝 (x * (x * (K * 0) ^ 2))) :=
        ((((hq2.const_mul K).pow 2).const_mul x).const_mul x)
      simpa using this
  -- summability
  obtain ⟨N', K', hK'0, hK', hq', hmq', hq'0⟩ := besselJ_shift_control ν hx
  have hsum : Summable fun k : ℕ => 2 * (ν + 2 * k) * besselJ (ν + 2 * k) (x : ℂ) ^ 2 := by
    set g : ℕ → ℝ := fun m => 2 * K' ^ 2 * (‖ν‖ * ((x / 2) ^ m / (m - N')!) +
      (m : ℝ) * ((x / 2) ^ m / (m - N')!))
    have hg : Summable g := ((hq'.mul_left ‖ν‖).add hmq').mul_left _
    have hg2 := hg.comp_injective (i := fun k : ℕ => 2 * k) (by intro a b h; simp only at h; omega)
    refine Summable.of_norm_bounded_eventually_nat hg2 ?_
    have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
    filter_upwards [h2.eventually (eventually_ge_atTop N'),
      h2.eventually (hq'0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with k hk hk1
    simp only [Function.comp_apply, g]
    have hb := hK' (2 * k) hk x ⟨hx, le_rfl⟩
    push_cast at hb
    set q := (x / 2) ^ (2 * k) / ((2 * k - N')! : ℝ)
    have hq0 : 0 ≤ q := by positivity
    have hn : ‖ν + 2 * (k : ℂ)‖ ≤ ‖ν‖ + 2 * k := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_natCast]
    rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
    calc 2 * ‖ν + 2 * (k : ℂ)‖ * ‖besselJ (ν + 2 * k) (x : ℂ)‖ ^ 2 ≤
        2 * (‖ν‖ + 2 * k) * (K' * q) ^ 2 := by gcongr
      _ = 2 * K' ^ 2 * (‖ν‖ + 2 * k) * q * q := by ring
      _ ≤ 2 * K' ^ 2 * (‖ν‖ + 2 * k) * q * 1 := by gcongr
      _ = 2 * K' ^ 2 * (‖ν‖ * q + ((2 * k : ℕ) : ℝ) * q) := by push_cast; ring
  refine hasSum_of_summable_of_tendsto hsum ?_
  have : (fun n : ℕ => ∑ k ∈ Finset.range n, 2 * (ν + 2 * k) * besselJ (ν + 2 * k) (x : ℂ) ^ 2) =
      fun n : ℕ => (∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (ν - 1) (t : ℂ) ^ 2) -
        ∫ t in (0 : ℝ)..x, (t : ℂ) * besselJ (ν - 1 + (2 * n : ℕ)) (t : ℂ) ^ 2 := by
    funext n; rw [hpart n]; ring
  rw [this]
  simpa using (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..x,
    (t : ℂ) * besselJ (ν - 1) (t : ℂ) ^ 2)).sub htail

theorem continuousOn_besselJ_nat_Icc (k : ℕ) (x : ℝ) :
    ContinuousOn (fun t : ℝ => besselJ k (t : ℂ)) (Icc 0 x) := by
  rcases k with _ | k
  · simpa using continuous_besselJ_zero_ofReal.continuousOn
  · exact continuousOn_besselJ_Icc (by rw [natCast_re]; positivity) x

theorem intervalIntegrable_besselJ_nat_mul (j k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => besselJ j (t : ℂ) * besselJ k (t : ℂ)) volume 0 x := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hx]
  exact (continuousOn_besselJ_nat_Icc j x).mul (continuousOn_besselJ_nat_Icc k x)

/-- `∫_0^x J_0J_1 = ½(1 − J_0²(x))`. -/
theorem integral_besselJ_zero_mul_one {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, besselJ 0 (t : ℂ) * besselJ 1 (t : ℂ) = 1 / 2 * (1 - besselJ 0 (x : ℂ) ^ 2) := by
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => -(1 / 2) * besselJ 0 (t : ℂ) ^ 2)
      (besselJ 0 (t : ℂ) * besselJ 1 (t : ℂ)) t := by
    intro t ht
    have hs : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    refine (((hasDerivAt_besselJ_ofReal_sub 0 ht.1).pow 2).const_mul (-(1 / 2) : ℂ)).congr_deriv ?_
    have hr := besselJ_rec 0 hs
    simp only [zero_sub, mul_zero, zero_div, zero_mul, zero_add, sub_zero] at hr ⊢
    have e : besselJ (-1) (t : ℂ) = -besselJ 1 t := by linear_combination hr
    rw [e]; ring
  have := intervalIntegrable_besselJ_nat_mul 0 1 hx
  push_cast at this
  rw [integral_eq_sub_of_hasDerivAt_of_le hx
    ((continuous_besselJ_zero_ofReal.pow 2).continuousOn.const_smul (-(1 / 2) : ℂ)) hF this]
  simp [besselJ_zero_zero]; ring

/-- `∫_0^x J_kJ_{k+1} − ∫_0^x J_{k+1}J_{k+2} = J_{k+1}²(x)`. -/
theorem integral_besselJ_mul_step (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, besselJ k (t : ℂ) * besselJ (k + 1) (t : ℂ)) -
        ∫ t in (0 : ℝ)..x, besselJ (k + 1) (t : ℂ) * besselJ (k + 2) (t : ℂ) =
      besselJ (k + 1) (x : ℂ) ^ 2 := by
  have hk : 0 < ((k : ℂ) + 1).re := by simp; positivity
  have hk0 : (k : ℂ) + 1 ≠ 0 := by intro h; rw [h, zero_re] at hk; exact lt_irrefl _ hk
  have h1 := intervalIntegrable_besselJ_nat_mul k (k + 1) hx
  have h2 := intervalIntegrable_besselJ_nat_mul (k + 1) (k + 2) hx
  push_cast at h1 h2
  rw [← integral_sub h1 h2]
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => besselJ (k + 1) (t : ℂ) ^ 2)
      (besselJ k (t : ℂ) * besselJ (k + 1) (t : ℂ) - besselJ (k + 1) (t : ℂ) * besselJ (k + 2) t) t := by
    intro t ht
    have hs : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    refine ((hasDerivAt_besselJ_ofReal_sub ((k : ℂ) + 1) ht.1).pow 2).congr_deriv ?_
    have hr := besselJ_rec ((k : ℂ) + 1) hs
    rw [show (k : ℂ) + 1 - 1 = k by ring, show (k : ℂ) + 1 + 1 = k + 2 by ring] at hr
    rw [show (k : ℂ) + 1 - 1 = k by ring]
    have e : besselJ (k + 2) (t : ℂ) = 2 * (k + 1) / t * besselJ (k + 1) t - besselJ k t := by
      linear_combination hr
    rw [e]; field_simp; ring
  have hc := continuousOn_besselJ_Icc hk x
  rw [integral_eq_sub_of_hasDerivAt_of_le hx (hc.pow 2) hF (h1.sub h2)]
  simp [besselJ_zero_arg hk0]

/-- **DLMF 10.22.30**: `∫_0^x J_n(t)J_{n+1}(t)dt = ½(1 − J_0²(x)) − ∑_{k=1}^n J_k²(x)
= ∑_{k≥n+1} J_k²(x)`. -/
theorem dlmf_10_22_30 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, besselJ n (t : ℂ) * besselJ (n + 1) (t : ℂ) =
        1 / 2 * (1 - besselJ 0 (x : ℂ) ^ 2) - ∑ k ∈ Finset.Icc 1 n, besselJ k (x : ℂ) ^ 2 ∧
      HasSum (fun k : ℕ => besselJ (n + 1 + k : ℕ) (x : ℂ) ^ 2)
        (∫ t in (0 : ℝ)..x, besselJ n (t : ℂ) * besselJ (n + 1) (t : ℂ)) := by
  set I : ℕ → ℂ := fun m => ∫ t in (0 : ℝ)..x, besselJ m (t : ℂ) * besselJ (m + 1) (t : ℂ)
  have hI : ∀ m : ℕ, I m - I (m + 1) = besselJ (m + 1) (x : ℂ) ^ 2 := by
    intro m
    have := integral_besselJ_mul_step m hx.le
    simp only [I]; push_cast
    rw [show (m : ℂ) + 1 + 1 = m + 2 by ring]
    exact this
  refine ⟨?_, ?_⟩
  · show I n = _
    induction n with
    | zero => simpa [I] using integral_besselJ_zero_mul_one hx.le
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := hI n
      push_cast at this ⊢
      linear_combination -this + ih
  · -- partial sums telescope
    have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, besselJ (n + 1 + k : ℕ) (x : ℂ) ^ 2 = I n - I (n + M) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, show n + (M + 1) = n + M + 1 by ring]
        have := hI (n + M)
        rw [show ((n + 1 + M : ℕ) : ℂ) = ((n + M : ℕ) : ℂ) + 1 by push_cast; ring]
        linear_combination -this
    obtain ⟨N, K, hK0, hK, hq, -, hq0⟩ := besselJ_shift_control 0 hx
    have htail : Tendsto (fun M : ℕ => I (n + M)) atTop (𝓝 0) := by
      have hs : Tendsto (fun M : ℕ => n + M) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM => by omega⟩
      have hs1 : Tendsto (fun M : ℕ => n + M + 1) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM => by omega⟩
      refine squeeze_zero_norm' (a := fun M : ℕ => x * ((K * ((x / 2) ^ (n + M) / (n + M - N)!)) *
        (K * ((x / 2) ^ (n + M + 1) / (n + M + 1 - N)!)))) ?_ ?_
      · filter_upwards [hs.eventually (eventually_ge_atTop N)] with M hM
        have := norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t : ℝ =>
          besselJ ((n + M : ℕ) : ℂ) (t : ℂ) * besselJ ((n + M : ℕ) + 1) (t : ℂ))
          (C := (K * ((x / 2) ^ (n + M) / (n + M - N)!)) *
            (K * ((x / 2) ^ (n + M + 1) / (n + M + 1 - N)!))) (fun t ht => by
            rw [uIoc_of_le hx.le] at ht
            have h1 := hK (n + M) hM t ht
            have h2 := hK (n + M + 1) (by omega) t ht
            simp only [zero_add] at h1 h2
            push_cast at h1 h2 ⊢
            rw [norm_mul]
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
        rw [sub_zero, abs_of_pos hx] at this
        simp only [I]
        calc _ ≤ _ := this
          _ = _ := by ring
      · have := (((hq0.comp hs).const_mul K).mul ((hq0.comp hs1).const_mul K)).const_mul x
        simpa using this
    have hsum : Summable fun k : ℕ => besselJ (n + 1 + k : ℕ) (x : ℂ) ^ 2 := by
      have hs : Tendsto (fun k : ℕ => n + 1 + k) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM => by omega⟩
      have hg := (hq.mul_left (K ^ 2)).comp_injective (i := fun k : ℕ => n + 1 + k)
        (by intro a b h; simp only at h; omega)
      refine Summable.of_norm_bounded_eventually_nat hg ?_
      filter_upwards [hs.eventually (eventually_ge_atTop N),
        hs.eventually (hq0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with k hk hk1
      simp only [Function.comp_apply] at hk1 ⊢
      have hb := hK (n + 1 + k) hk x ⟨hx, le_rfl⟩
      simp only [zero_add] at hb
      set q := (x / 2) ^ (n + 1 + k) / ((n + 1 + k - N)! : ℝ)
      have hq0' : 0 ≤ q := by positivity
      rw [norm_pow]
      calc ‖besselJ ((n + 1 + k : ℕ) : ℂ) (x : ℂ)‖ ^ 2 ≤ (K * q) ^ 2 := by gcongr
        _ = K ^ 2 * q * q := by ring
        _ ≤ K ^ 2 * q * 1 := by gcongr
        _ = K ^ 2 * q := by ring
    refine hasSum_of_summable_of_tendsto hsum ?_
    have : (fun M : ℕ => ∑ k ∈ Finset.range M, besselJ (n + 1 + k : ℕ) (x : ℂ) ^ 2) =
        fun M => I n - I (n + M) := funext hpart
    rw [this]
    simpa using (tendsto_const_nhds (x := I n)).sub htail

end Azurite.DLMF
