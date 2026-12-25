/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Pow
public import Azurite.Texts.DLMF.Chapter5.Section4
public import Azurite.Texts.DLMF.Chapter5.Section17
public import Azurite.Texts.DLMF.Chapter8.Section15

@[expose] public section

/-!
# DLMF 10.22.11: `∫_0^x (1 − J_0(t))/t dt` as a Neumann-type series

With `u = x²/4`: `∫_0^x (1 − J_0(t))/t dt = ∑_{n≥1} (−1)^{n−1}uⁿ/(2n(n!)²)` (`integral_one_sub_besselJ_zero_div`,
power series differentiated termwise, and the first equality chain of 10.22.39), and
`(x/2)^kJ_k(x) = ∑_m (−1)^m u^{k+m}/(m!(k+m)!)`; regrouping the absolutely convergent double
series along antidiagonals (`tsum_tsum_eq_tsum_antidiagonal`) reduces **10.22.11** to
`∑_{k=0}^n C(n,k)(−1)^{n−k}H_k = (−1)^{n−1}/n` (`sum_choose_neg_one_pow_harmonic`), with
`ψ(k + 1) − ψ(1) = H_k` (5.4.14).
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Regrouping a double series -/

/-! ### The harmonic identity -/

theorem harmonicC_succ (k : ℕ) : harmonicC (k + 1) = harmonicC k + 1 / ((k : ℂ) + 1) := by
  simp [harmonicC, sum_range_succ]

/-- `∑_{i=0}^{N} C(N,i)(−1)^{N−i} = 0` for `N ≥ 1`. -/
theorem sum_choose_neg_one_pow (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (N + 1), (N.choose i : ℂ) * (-1) ^ (N - i) = 0 := by
  have := (add_pow (1 : ℂ) (-1) N).symm
  rw [add_neg_cancel, zero_pow (by omega)] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by ring

/-- `∑_{j=0}^{n} C(n,j)(−1)^{n−j}/(j+1) = (−1)^n/(n+1)`. -/
theorem sum_choose_neg_one_pow_div (n : ℕ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℂ) * (-1) ^ (n - j) / ((j : ℂ) + 1) =
      (-1) ^ n / ((n : ℂ) + 1) := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hS := sum_choose_neg_one_pow (n + 1) (by omega)
  rw [sum_range_succ'] at hS
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hS
  have e : ∀ j ∈ range (n + 1), (n.choose j : ℂ) * (-1) ^ (n - j) / ((j : ℂ) + 1) =
      ((n + 1).choose (j + 1) : ℂ) * (-1) ^ (n + 1 - (j + 1)) / ((n : ℂ) + 1) := by
    intro j hj
    have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hc := Nat.add_one_mul_choose_eq n j
    have hc' : ((n + 1 : ℕ) : ℂ) * (n.choose j : ℂ) = ((n + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) := by
      exact_mod_cast hc
    rw [show n + 1 - (j + 1) = n - j by omega]
    push_cast at hc'
    field_simp
    linear_combination hc'
  rw [sum_congr rfl e, ← sum_div]
  rw [div_left_inj₀ hn1]
  linear_combination hS

/-- `∑_{k=0}^n C(n,k)(−1)^{n−k}H_k = (−1)^{n−1}/n` for `n ≥ 1`. -/
theorem sum_choose_neg_one_pow_harmonic (n : ℕ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℂ) * (-1) ^ (n + 1 - k) * harmonicC k =
      (-1) ^ n / ((n : ℂ) + 1) := by
  set T := ∑ i ∈ range (n + 1), (n.choose i : ℂ) * (-1) ^ (n - i) * harmonicC i
  set S2 := ∑ j ∈ range (n + 1), (n.choose (j + 1) : ℂ) * (-1) ^ (n - j) * harmonicC (j + 1)
  have hH0 : harmonicC 0 = 0 := by simp [harmonicC]
  have hS2 : S2 = -T := by
    simp only [S2, T]
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero,
      sum_range_succ', hH0, mul_zero, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j < n := mem_range.1 hj
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ]
    ring
  have h1 : ∑ k ∈ range (n + 2), ((n + 1).choose k : ℂ) * (-1) ^ (n + 1 - k) * harmonicC k =
      ∑ j ∈ range (n + 1), ((n.choose j : ℂ) * (-1) ^ (n - j) * harmonicC j +
        (n.choose j : ℂ) * (-1) ^ (n - j) / ((j : ℂ) + 1)) + S2 := by
    rw [sum_range_succ', hH0, mul_zero, add_zero]
    simp only [S2]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, harmonicC_succ, show n + 1 - (j + 1) = n - j by omega]
    push_cast
    ring
  rw [h1, sum_add_distrib, sum_choose_neg_one_pow_div, hS2]
  ring

/-! ### The power series of `∫_0^x (1 − J_0(t))/t dt` -/

/-- `g_n = (−1)^{n−1}/(2n(n!)²)` (`g_0 = 0`). -/
noncomputable def oneSubJ0Coeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else (-1) ^ (n - 1) / (2 * n * (n ! : ℂ) ^ 2)

theorem norm_oneSubJ0Coeff_le (n : ℕ) : ‖oneSubJ0Coeff n‖ ≤ 1 / n ! := by
  unfold oneSubJ0Coeff
  split_ifs with h
  · simp
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have hf : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem oneSubJ0Coeff_entire : IsEntireCoeff oneSubJ0Coeff := by
  intro R hR
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial R)
  calc ‖oneSubJ0Coeff n‖ * R ^ n ≤ 1 / n ! * R ^ n :=
        mul_le_mul_of_nonneg_right (norm_oneSubJ0Coeff_le n) (by positivity)
    _ = R ^ n / n ! := by ring

theorem besselC_zero_succ (k : ℕ) :
    besselC 0 (k + 1) = (-1) ^ (k + 1) / (((k + 1) ! : ℕ) : ℂ) ^ 2 := by
  unfold besselC
  rw [show (0 : ℂ) + ((k + 1 : ℕ) : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) + 1 by ring,
    Complex.Gamma_nat_eq_factorial, sq]

theorem pshift_oneSubJ0Coeff (k : ℕ) : pshift oneSubJ0Coeff k = -(1 / 2) * besselC 0 (k + 1) := by
  rw [besselC_zero_succ]
  unfold pshift oneSubJ0Coeff
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (((k + 1) ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp
  ring

theorem pseries_eq_zero_add (a : ℕ → ℂ) (ha : IsEntireCoeff a) (u : ℂ) :
    pseries a u = a 0 + u * pseries (fun k => a (k + 1)) u := by
  rw [pseries, (ha.summable u).tsum_eq_zero_add, pseries, ← tsum_mul_left]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  exact tsum_congr fun k => by ring

/-- `(1 − J_0(t))/t` is the derivative of `∑ g_n (t²/4)ⁿ`. -/
theorem qser1_oneSubJ0Coeff {t : ℂ} (ht : t ≠ 0) :
    qser1 oneSubJ0Coeff t = (1 - besselJ 0 t) / t := by
  have hJ : besselJ 0 t = pseries (besselC 0) (1 / 4 * t ^ 2) := by
    rw [besselJ_eq_mul_besselE, cpow_zero, one_mul, besselE_eq_qser, qser]
  rw [hJ, pseries_eq_zero_add _ (besselC_entire 0)]
  have hc0 : besselC 0 0 = 1 := by simp [besselC]
  rw [hc0, qser1]
  have hp : pseries (pshift oneSubJ0Coeff) (1 / 4 * t ^ 2) =
      -(1 / 2) * pseries (fun k => besselC 0 (k + 1)) (1 / 4 * t ^ 2) := by
    rw [pseries, pseries, ← tsum_mul_left]
    exact tsum_congr fun k => by rw [pshift_oneSubJ0Coeff]; ring
  rw [hp]
  field_simp
  ring

/-- **DLMF 10.22.39** (second equality): `∫_0^x (1 − J_0(t))/t dt = ∑_{k≥1}(−1)^{k−1}(½x)^{2k}/(2k(k!)²)`
(here as `∑ g_n (x²/4)ⁿ`). -/
theorem integral_one_sub_besselJ_zero_div {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t = qser oneSubJ0Coeff (x : ℂ) := by
  have hg := oneSubJ0Coeff_entire
  have hd : ∀ z : ℂ, HasDerivAt (qser oneSubJ0Coeff) (qser1 oneSubJ0Coeff z) z :=
    fun z => hg.hasDerivAt_qser z
  have hd1 : Continuous (qser1 oneSubJ0Coeff) := by
    have : ∀ z : ℂ, HasDerivAt (qser1 oneSubJ0Coeff) _ z := fun z => hg.hasDerivAt_qser1 z
    exact continuous_iff_continuousAt.2 fun z => (this z).continuousAt
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => qser oneSubJ0Coeff (t : ℂ))
      ((1 - besselJ 0 (t : ℂ)) / t) t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    exact ((hd t).comp_ofReal).congr_deriv (qser1_oneSubJ0Coeff ht0)
  have hint : IntervalIntegrable (fun t : ℝ => (1 - besselJ 0 (t : ℂ)) / t) volume 0 x := by
    refine ((hd1.comp continuous_ofReal).intervalIntegrable 0 x).congr fun t ht => ?_
    rw [uIoc_of_le hx] at ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    exact qser1_oneSubJ0Coeff ht0
  rw [integral_eq_sub_of_hasDerivAt_of_le hx
    (fun t _ => ((hd t).comp_ofReal).continuousAt.continuousWithinAt) hF hint]
  simp [qser, pseries_zero, oneSubJ0Coeff]

/-! ### DLMF 10.22.11 -/

theorem harmonicC_eq_sum_Icc (k : ℕ) : harmonicC k = ∑ j ∈ Icc 1 k, (1 / j : ℂ) := by
  induction k with
  | zero => simp [harmonicC]
  | succ k ih => rw [harmonicC_succ, ih, sum_Icc_succ_top (by omega)]; push_cast; ring

/-- `ψ(k + 1) − ψ(1) = H_k` (5.4.14). -/
theorem digamma_succ_sub_one (k : ℕ) : digamma (k + 1) - digamma 1 = harmonicC k := by
  have h1 := dlmf_5_4_14 k
  have h0 := dlmf_5_4_14 0
  simp at h0
  rw [h1, h0, harmonicC_eq_sum_Icc]
  ring

theorem norm_harmonicC_le (k : ℕ) : ‖harmonicC k‖ ≤ k := by
  unfold harmonicC
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ range k, ‖1 / ((j : ℂ) + 1)‖ ≤ ∑ _j ∈ range k, (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_div, norm_one, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.norm_natCast]
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.succ_ne_zero j))
          (by positivity)
    _ = k := by simp

/-- `(x/2)^k J_k(x) = ∑_m (−1)^m u^{k+m}/(m!(k+m)!)`, `u = x²/4`. -/
theorem hasSum_half_pow_besselJ_nat (k : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ => (-1) ^ m * (1 / 4 * z ^ 2) ^ (k + m) / ((m ! : ℂ) * ((k + m) ! : ℂ)))
      ((1 / 2 * z) ^ k * besselJ k z) := by
  have hs := ((besselC_entire (k : ℂ)).summable (1 / 4 * z ^ 2)).hasSum
  rw [besselJ_eq_mul_besselE, cpow_natCast, besselE]
  have e : (1 / 2 * z) ^ k * ((1 / 2 * z) ^ k * ∑' m, besselC k m * (1 / 4 * z ^ 2) ^ m) =
      (1 / 4 * z ^ 2) ^ k * ∑' m, besselC k m * (1 / 4 * z ^ 2) ^ m := by
    rw [← mul_assoc, ← mul_pow]; congr 2; ring
  rw [e]
  refine (hs.mul_left ((1 / 4 * z ^ 2) ^ k)).congr_fun fun m => ?_
  unfold besselC
  rw [show (k : ℂ) + m + 1 = ((k + m : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, pow_add]
  ring

/-- `∑_{k≥0} ½(H_k/k!)(½z)^kJ_k(z) = ∑_{n≥1} (−1)^{n−1}(¼z²)ⁿ/(2n(n!)²)`, `z ∈ ℂ`. -/
theorem hasSum_harmonic_half_pow_besselJ (z : ℂ) :
    HasSum (fun k : ℕ => 1 / 2 * (harmonicC k / (k ! : ℂ)) * ((1 / 2 * z) ^ k * besselJ k z))
      (qser oneSubJ0Coeff z) := by
  set u : ℂ := 1 / 4 * z ^ 2
  set T : ℕ → ℂ := fun k => 1 / 2 * (harmonicC k / (k ! : ℂ)) * ((1 / 2 * z) ^ k *
    besselJ k z)
  set F : ℕ × ℕ → ℂ := fun p => 1 / 2 * (harmonicC p.1 / (p.1 ! : ℂ)) *
    ((-1) ^ p.2 * u ^ (p.1 + p.2) / ((p.2 ! : ℂ) * ((p.1 + p.2) ! : ℂ)))
  have hT : ∀ k, HasSum (fun m => F (k, m)) (T k) := fun k =>
    (hasSum_half_pow_besselJ_nat k z).mul_left _
  -- absolute summability on `ℕ × ℕ`
  set r := ‖u‖
  have hr : 0 ≤ r := norm_nonneg _
  have hA : Summable fun k : ℕ => ((k : ℝ) + 1) * (r ^ k / k !) := by
    have h1 := summable_mul_pow_div_factorial_sub hr 0
    simp only [Nat.sub_zero] at h1
    refine (h1.add (Real.summable_pow_div_factorial r)).congr fun k => ?_
    ring
  have hFs : Summable fun p : ℕ × ℕ => ‖F p‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (hA.mul_of_nonneg (Real.summable_pow_div_factorial r) (fun _ => by positivity)
        (fun _ => by positivity))
    obtain ⟨k, m⟩ := p
    simp only [F]
    have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos _
    have hfm : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos _
    have hfkm : (1 : ℝ) ≤ (k + m) ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      one_mul, pow_add]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hH := norm_harmonicC_le k
    calc 1 / 2 * (‖harmonicC k‖ / k !) * (‖u‖ ^ k * ‖u‖ ^ m / (m ! * (k + m) !)) ≤
        1 * (((k : ℝ) + 1) / k !) * (‖u‖ ^ k * ‖u‖ ^ m / (m ! * 1)) := by
          gcongr
          · norm_num
          · linarith
      _ = ((k : ℝ) + 1) * (r ^ k / k !) * (r ^ m / m !) := by simp only [r]; field_simp
  -- the antidiagonal sums
  have hdiag : ∀ n : ℕ, ∑ p ∈ antidiagonal n, F p = oneSubJ0Coeff n * u ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have key : ∀ k ∈ range (n + 1), F (k, n - k) = 1 / 2 * u ^ n / ((n ! : ℂ) ^ 2) *
        ((n.choose k : ℂ) * (-1) ^ (n - k) * harmonicC k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hc : ((n.choose k : ℕ) : ℂ) * (k ! : ℂ) * ((n - k) ! : ℂ) = (n ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      simp only [F]
      rw [show k + (n - k) = n by omega, ← hc]
      have hfk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfm : ((n - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hcn : ((n.choose k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
      field_simp
    rw [sum_congr rfl key, ← mul_sum]
    rcases n with _ | n
    · simp [oneSubJ0Coeff, harmonicC]
    · rw [sum_choose_neg_one_pow_harmonic n]
      unfold oneSubJ0Coeff
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hf : (((n + 1) ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast
      field_simp
  -- the sum of `T`
  have htsum : ∑' k, T k = qser oneSubJ0Coeff z := by
    rw [show (fun k => T k) = fun k => ∑' m, F (k, m) from funext fun k => (hT k).tsum_eq.symm,
      tsum_tsum_eq_tsum_antidiagonal hFs.of_norm]
    simp only [hdiag, qser, pseries, u]
  have hTs : Summable T := by
    refine Summable.of_norm_bounded (hFs.prod) fun k => ?_
    rw [← (hT k).tsum_eq]
    exact norm_tsum_le_tsum_norm (hFs.comp_injective (fun a b h => by simpa using h))
  rw [← htsum]; exact hTs.hasSum

/-- **DLMF 10.22.11**: `∫_0^x (1 − J_0(t))/t dt = ½∑_{k≥1} (ψ(k+1) − ψ(1))/k! · (½x)^kJ_k(x)`. -/
theorem dlmf_10_22_11 {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 1 / 2 * ((digamma ((k + 1 : ℕ) + 1) - digamma 1) / ((k + 1) ! : ℂ)) *
        (1 / 2 * (x : ℂ)) ^ (k + 1) * besselJ ((k + 1 : ℕ) : ℂ) (x : ℂ))
      (∫ t in (0 : ℝ)..x, (1 - besselJ 0 (t : ℂ)) / t) := by
  have hHas := hasSum_harmonic_half_pow_besselJ (x : ℂ)
  rw [← integral_one_sub_besselJ_zero_div hx.le] at hHas
  -- drop the `k = 0` term and rewrite `H_k` by `ψ`
  have h1 := (hasSum_nat_add_iff' 1).2 hHas
  simp only [Finset.range_one, Finset.sum_singleton] at h1
  rw [show harmonicC 0 = 0 by simp [harmonicC], zero_div, mul_zero, zero_mul, sub_zero] at h1
  refine h1.congr_fun fun k => ?_
  rw [show ((k + 1 : ℕ) : ℂ) + 1 = (k + 1 : ℕ) + 1 by rfl, digamma_succ_sub_one]
  push_cast
  ring

end Azurite.DLMF
