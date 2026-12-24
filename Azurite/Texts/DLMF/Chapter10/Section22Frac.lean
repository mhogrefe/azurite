/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Psi

@[expose] public section

/-!
# DLMF 10.22.36: the fractional integral of `J_ν`

`Γ(α)^{−1}∫_0^x (x − t)^{α−1}J_ν(t)dt = 2^α∑_k (α)_k/k! J_{ν+α+2k}(x)`. Both sides are power series in
`x`: on the left, termwise integration (dominated convergence) with the scaled Beta integral
`∫_0^x (x − t)^{a−1}t^{b−1}dt = x^{a+b−1}B(b, a)` (`integral_sub_cpow_mul_cpow`); on the right, a
double series regrouped along antidiagonals, whose coefficients match by the Chu–Vandermonde sum
`∑_k C(n,k)(−1)^k(α)_k(c + k)_{n−k} = (c − α)_n` (`chu_vandermonde`, from the falling-factorial
Vandermonde identity `fallProdC_add`).
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Rising and falling products -/

/-- `(a)_k = a(a + 1)⋯(a + k − 1)`. -/
noncomputable def riseProd (a : ℂ) (k : ℕ) : ℂ := ∏ i ∈ range k, (a + i)

/-- `a(a − 1)⋯(a − k + 1)`. -/
noncomputable def fallProdC (a : ℂ) (k : ℕ) : ℂ := ∏ i ∈ range k, (a - i)

theorem riseProd_succ (a : ℂ) (k : ℕ) : riseProd a (k + 1) = riseProd a k * (a + k) := by
  simp [riseProd, prod_range_succ]

theorem fallProdC_succ (a : ℂ) (k : ℕ) : fallProdC a (k + 1) = fallProdC a k * (a - k) := by
  simp [fallProdC, prod_range_succ]

/-- **Vandermonde** for falling products: `(r + s)^{\underline n} = ∑ C(n,i) r^{\underline i} s^{\underline j}`. -/
theorem fallProdC_add (r s : ℂ) (n : ℕ) :
    fallProdC (r + s) n = ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℂ) * (fallProdC r ij.1 * fallProdC s ij.2) := by
  induction n with
  | zero => simp [fallProdC]
  | succ n ih =>
    rw [fallProdC_succ, ih, sum_mul,
      sum_antidiagonal_choose_succ_mul (fun i j => fallProdC r i * fallProdC s j) n, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    rw [mem_antidiagonal] at hij
    simp only at hij ⊢
    rw [fallProdC_succ, fallProdC_succ, Nat.choose_symm_of_eq_add hij.symm]
    subst hij
    push_cast
    ring

/-- `a^{\underline k}` at `a = −α`: `(−1)^k(α)_k`. -/
theorem fallProdC_neg (α : ℂ) (k : ℕ) : fallProdC (-α) k = (-1) ^ k * riseProd α k := by
  induction k with
  | zero => simp [fallProdC, riseProd]
  | succ k ih => rw [fallProdC_succ, riseProd_succ, ih, pow_succ]; ring

/-- Reflection: `(b + m − 1)^{\underline m} = (b)_m`. -/
theorem fallProdC_eq_riseProd (b : ℂ) (m : ℕ) : fallProdC (b + m - 1) m = riseProd b m := by
  unfold fallProdC riseProd
  rw [← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < m := mem_range.1 hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Chu–Vandermonde**: `∑_k C(n,k)(−1)^k(α)_k(c + k)_{n−k} = (c − α)_n`. -/
theorem chu_vandermonde (α c : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((-1) ^ k * riseProd α k * riseProd (c + k) (n - k)) =
      riseProd (c - α) n := by
  have h := fallProdC_add (-α) (c + n - 1) n
  rw [show -α + (c + n - 1) = (c - α) + n - 1 by ring, fallProdC_eq_riseProd,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [fallProdC_neg, show c + n - 1 = (c + k) + ((n - k : ℕ) : ℂ) - 1 by push_cast [Nat.cast_sub hk']; ring,
    fallProdC_eq_riseProd]

/-- `Γ(s + k) = Γ(s)(s)_k` (`ℜs > 0`). -/
theorem Gamma_add_nat_eq_riseProd {s : ℂ} (hs : 0 < s.re) (k : ℕ) : Gamma (s + k) = Gamma s * riseProd s k := by
  induction k with
  | zero => simp [riseProd]
  | succ k ih =>
    have hne : s + k ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [riseProd_succ, show s + ((k + 1 : ℕ) : ℂ) = (s + k) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne, ih]
    ring

theorem riseProd_ne_zero {s : ℂ} (hs : 0 < s.re) (k : ℕ) : riseProd s k ≠ 0 := by
  unfold riseProd
  refine prod_ne_zero_iff.2 fun i _ => fun h0 => ?_
  have := congrArg Complex.re h0; simp at this; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem riseProd_add (s : ℂ) (k m : ℕ) : riseProd s (k + m) = riseProd s k * riseProd (s + k) m := by
  unfold riseProd
  rw [prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  push_cast; ring

/-! ### The scaled Beta integral -/

/-- `∫_0^x (x − t)^{a−1}t^{b−1}dt = x^{a+b−1}B(b, a)`. -/
theorem integral_sub_cpow_mul_cpow {a b : ℂ} {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, (((x - t : ℝ)) : ℂ) ^ (a - 1) * (t : ℂ) ^ (b - 1) =
      (x : ℂ) ^ (a + b - 1) * betaIntegral b a := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hc := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => (((x - t : ℝ)) : ℂ) ^ (a - 1) * (t : ℂ) ^ (b - 1)) (a := 0) (b := 1) hx.ne'
  simp only [mul_zero, mul_one] at hc
  have hI : ∫ t in (0 : ℝ)..x, (((x - t : ℝ)) : ℂ) ^ (a - 1) * (t : ℂ) ^ (b - 1) =
      (x : ℂ) * ∫ τ in (0 : ℝ)..1, (((x - x * τ : ℝ)) : ℂ) ^ (a - 1) * ((x * τ : ℝ) : ℂ) ^ (b - 1) := by
    rw [hc, Complex.real_smul]; push_cast; field_simp
  rw [hI]
  have hcongr : ∫ τ in (0 : ℝ)..1, (((x - x * τ : ℝ)) : ℂ) ^ (a - 1) * ((x * τ : ℝ) : ℂ) ^ (b - 1) =
      ∫ τ in (0 : ℝ)..1, ((x : ℂ) ^ (a - 1) * (x : ℂ) ^ (b - 1)) *
        ((τ : ℂ) ^ (b - 1) * (1 - (τ : ℂ)) ^ (a - 1)) := by
    refine integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [show x - x * τ = x * (1 - τ) by ring, ofReal_mul, ofReal_mul,
      mul_cpow_ofReal_nonneg hx.le (by linarith [hτ.2]), mul_cpow_ofReal_nonneg hx.le hτ.1]
    push_cast
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, betaIntegral]
  have e : (x : ℂ) ^ (a + b - 1) = (x : ℂ) ^ (a - 1) * (x : ℂ) ^ (b - 1) * x := by
    rw [← cpow_add _ _ hx0, ← cpow_add_one_eq hx0]; congr 1; ring
  rw [e]; ring

/-! ### The left side as a power series -/

/-- `Γ(α)^{−1}·`(left side of 10.22.36)` = ∑_n c_n 2^{−ν}4^{−n} x^{α+ν+2n}B(ν + 2n + 1, α)`. -/
theorem hasSum_integral_frac_besselJ {α ν : ℂ} (hα : 0 < α.re) (hν : 0 ≤ ν.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => besselC ν n * (1 / 2 : ℂ) ^ ν * (1 / 4 : ℂ) ^ n *
        ((x : ℂ) ^ (α + (ν + 2 * n + 1) - 1) * betaIntegral (ν + 2 * n + 1) α))
      (∫ t in (0 : ℝ)..x, (((x - t : ℝ)) : ℂ) ^ (α - 1) * besselJ ν (t : ℂ)) := by
  set c : ℕ → ℂ := fun n => besselC ν n * (1 / 2 : ℂ) ^ ν * (1 / 4 : ℂ) ^ n
  set F : ℕ → ℝ → ℂ := fun n t => (((x - t : ℝ)) : ℂ) ^ (α - 1) *
    (((t / 2 : ℝ) : ℂ) ^ ν * (besselC ν n * (1 / 4 * (t : ℂ) ^ 2) ^ n))
  -- each term
  have hterm : ∀ n : ℕ, ∫ t in (0 : ℝ)..x, F n t =
      c n * ((x : ℂ) ^ (α + (ν + 2 * n + 1) - 1) * betaIntegral (ν + 2 * n + 1) α) := by
    intro n
    rw [← integral_sub_cpow_mul_cpow hx, ← intervalIntegral.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hx.le] at ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    simp only [F, c]
    rw [show ((t / 2 : ℝ) : ℂ) = (t : ℂ) * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      mul_cpow_ofReal_nonneg ht.1.le (by norm_num), show ν + 2 * (n : ℂ) + 1 - 1 = ν + (2 * n : ℕ) by
        push_cast; ring, cpow_add _ _ ht0, cpow_natCast, mul_pow, pow_mul]
    push_cast
    ring
  -- domination
  set Cs := ∑' n, ‖besselC ν n‖ * (x ^ 2 / 4) ^ n
  have hCs := (besselC_entire ν) (x ^ 2 / 4) (by positivity)
  set bound : ℕ → ℝ → ℝ := fun n t => ‖besselC ν n‖ * (x ^ 2 / 4) ^ n * (x / 2) ^ ν.re *
    (x - t) ^ (α.re - 1)
  have hint0 : IntervalIntegrable (fun t : ℝ => (x - t) ^ (α.re - 1)) volume 0 x := by
    have := (intervalIntegrable_rpow' (r := α.re - 1) (by linarith) (a := 0) (b := x)).comp_sub_left x
    rw [sub_zero, sub_self] at this
    exact this.symm
  rw [← (show (fun n => ∫ t in (0 : ℝ)..x, F n t) = _ from funext hterm)]
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := by
    rw [ae_iff]; simp
  have hcont : ∀ n, ContinuousOn (F n) (Ioo 0 x) := by
    intro n t ht
    have h1 : (((x - t : ℝ)) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith [ht.2])
    have h2 : (((t / 2 : ℝ)) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith [ht.1])
    refine ContinuousAt.continuousWithinAt ?_
    exact (((continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt.cpow
      continuousAt_const h1).mul (((continuous_ofReal.comp (continuous_id.div_const 2)).continuousAt.cpow
      continuousAt_const h2).mul (continuousAt_const.mul
      ((continuousAt_const.mul (continuous_ofReal.continuousAt.pow 2)).pow n))))
  refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [uIoc_of_le hx.le]
    exact ((hcont n).aestronglyMeasurable measurableSet_Ioo).mono_measure
      (le_of_eq (Measure.restrict_congr_set (Ioo_ae_eq_Ioc' (by simp))).symm)
  · intro n
    filter_upwards [hne] with t htx ht
    rw [uIoc_of_le hx.le] at ht
    have hxt : 0 < x - t := lt_of_le_of_ne (by linarith [ht.2]) (sub_ne_zero.2 htx.symm).symm
    simp only [F, bound]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos hxt,
      norm_cpow_eq_rpow_re_of_pos (by linarith [ht.1] : (0 : ℝ) < t / 2)]
    have hn : ‖1 / 4 * (t : ℂ) ^ 2‖ ≤ x ^ 2 / 4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      norm_num; nlinarith [ht.1, ht.2]
    have h1 : (t / 2) ^ ν.re ≤ (x / 2) ^ ν.re :=
      Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hν
    have hα' : (α - 1).re = α.re - 1 := by simp
    rw [hα']
    calc (x - t) ^ (α.re - 1) * ((t / 2) ^ ν.re * (‖besselC ν n‖ * ‖1 / 4 * (t : ℂ) ^ 2‖ ^ n)) ≤
        (x - t) ^ (α.re - 1) * ((x / 2) ^ ν.re * (‖besselC ν n‖ * (x ^ 2 / 4) ^ n)) := by
          gcongr
      _ = _ := by ring
  · filter_upwards with t ht
    exact (hCs.mul_right ((x / 2) ^ ν.re * (x - t) ^ (α.re - 1))).congr fun n => by
      simp only [bound]; ring
  · have : (fun t => ∑' n, bound n t) = fun t => Cs * (x / 2) ^ ν.re * (x - t) ^ (α.re - 1) := by
      funext t
      simp only [bound]
      rw [show (fun n => ‖besselC ν n‖ * (x ^ 2 / 4) ^ n * (x / 2) ^ ν.re * (x - t) ^ (α.re - 1)) =
        fun n => (‖besselC ν n‖ * (x ^ 2 / 4) ^ n) * ((x / 2) ^ ν.re * (x - t) ^ (α.re - 1)) from
        funext fun n => by ring, tsum_mul_right]
      ring
    rw [this]
    exact hint0.const_mul _
  · filter_upwards with t ht
    rw [uIoc_of_le hx.le] at ht
    have hs := ((besselC_entire ν).summable (1 / 4 * (t : ℂ) ^ 2)).hasSum
    rw [besselJ_ofReal_eq_mul]
    exact (hs.mul_left _).mul_left _

/-! ### The right side -/

/-- `‖(α)_k‖ ≤ A^k k!`, `A = max 1 ‖α‖`. -/
theorem norm_riseProd_le (α : ℂ) (k : ℕ) : ‖riseProd α k‖ ≤ (max 1 ‖α‖) ^ k * k ! := by
  induction k with
  | zero => simp [riseProd]
  | succ k ih =>
    rw [riseProd_succ, norm_mul, Nat.factorial_succ, pow_succ]
    have h1 : ‖α + k‖ ≤ max 1 ‖α‖ * ((k : ℝ) + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      have := le_max_left 1 ‖α‖
      have := le_max_right 1 ‖α‖
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    push_cast
    calc ‖riseProd α k‖ * ‖α + k‖ ≤ ((max 1 ‖α‖) ^ k * k !) * (max 1 ‖α‖ * ((k : ℝ) + 1)) :=
          mul_le_mul ih h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- `‖1/Γ(μ + j + 1)‖ ≤ D/k!` for `j ≥ 2k`. -/
theorem norm_inv_Gamma_le_div_factorial (μ : ℂ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k m : ℕ,
    ‖(Gamma (μ + (2 * k + m : ℕ) + 1))⁻¹‖ ≤ D / k ! := by
  obtain ⟨N, B, hB0, hB⟩ := norm_inv_Gamma_shift μ
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound μ
  refine ⟨B + C * N !, by positivity, fun k m => ?_⟩
  have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hfk]
  rcases lt_or_ge k N with h | h
  · have h1 := hC (2 * k + m)
    have hf : (k ! : ℝ) ≤ N ! := by exact_mod_cast Nat.factorial_le h.le
    calc ‖(Gamma (μ + (2 * k + m : ℕ) + 1))⁻¹‖ * k ! ≤ C * N ! := mul_le_mul h1 hf hfk.le hC0
      _ ≤ B + C * N ! := by linarith
  · have h1 := hB (2 * k + m) (by omega)
    have hf : (k ! : ℝ) ≤ (2 * k + m - N)! := by exact_mod_cast Nat.factorial_le (by omega)
    have hf2 : (0 : ℝ) < (2 * k + m - N)! := by exact_mod_cast Nat.factorial_pos _
    calc ‖(Gamma (μ + (2 * k + m : ℕ) + 1))⁻¹‖ * k ! ≤ B / (2 * k + m - N)! * (2 * k + m - N)! :=
          mul_le_mul h1 hf hfk.le (by positivity)
      _ = B := by field_simp
      _ ≤ B + C * N ! := by
          have : (0 : ℝ) ≤ C * N ! := by positivity
          linarith

set_option maxHeartbeats 4000000 in
/-- **DLMF 10.22.36**: `Γ(α)^{−1}∫_0^x (x − t)^{α−1}J_ν(t)dt = 2^α∑_k (α)_k/k! J_{ν+α+2k}(x)`
(`ℜα > 0`, `ℜν ≥ 0`, `x > 0`). -/
theorem dlmf_10_22_36 {α ν : ℂ} (hα : 0 < α.re) (hν : 0 ≤ ν.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (2 : ℂ) ^ α * (riseProd α k / (k ! : ℂ)) * besselJ (ν + α + 2 * k) (x : ℂ))
      (1 / Gamma α * ∫ t in (0 : ℝ)..x, (((x - t : ℝ)) : ℂ) ^ (α - 1) * besselJ ν (t : ℂ)) := by
  set w : ℂ := ((x / 2 : ℝ) : ℂ)
  have hw : 0 < x / 2 := by positivity
  have hw0 : w ≠ 0 := by simp only [w]; exact_mod_cast hw.ne'
  set u : ℂ := 1 / 4 * (x : ℂ) ^ 2
  have hu : u = w ^ 2 := by simp only [u, w]; push_cast; ring
  -- the double series
  set G : ℕ × ℕ → ℂ := fun p => (2 : ℂ) ^ α * (riseProd α p.1 / (p.1 ! : ℂ)) *
    (w ^ (ν + α + 2 * p.1) * (besselC (ν + α + 2 * p.1) p.2 * u ^ p.2))
  have hG : ∀ k, HasSum (fun m => G (k, m))
      ((2 : ℂ) ^ α * (riseProd α k / (k ! : ℂ)) * besselJ (ν + α + 2 * k) (x : ℂ)) := by
    intro k
    rw [besselJ_ofReal_eq_mul]
    exact (((besselC_entire _).summable u).hasSum.mul_left _).mul_left _
  -- absolute summability
  obtain ⟨D, hD0, hD⟩ := norm_inv_Gamma_le_div_factorial (ν + α)
  set A := max 1 ‖α‖
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  set r := x ^ 2 / 4
  have hr : 0 ≤ r := by positivity
  have hnu : ‖u‖ = r := by
    simp only [u, r]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    norm_num; ring
  have hnw : ∀ s : ℂ, ‖w ^ s‖ = (x / 2) ^ s.re := fun s => norm_cpow_eq_rpow_re_of_pos hw s
  set K := ‖(2 : ℂ) ^ α‖ * (x / 2) ^ (ν + α).re * D
  have hGs : Summable fun p : ℕ × ℕ => ‖G p‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (((Real.summable_pow_div_factorial (A * r)).mul_of_nonneg (Real.summable_pow_div_factorial r)
        (fun _ => by positivity) (fun _ => by positivity)).mul_left K)
    obtain ⟨k, m⟩ := p
    simp only [G]
    have hfk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hfm : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    have hc := norm_besselC_le (ν + α + 2 * k) m
    have hDk := hD k m
    rw [show ν + α + 2 * (k : ℂ) + m + 1 = ν + α + ((2 * k + m : ℕ) : ℂ) + 1 by push_cast; ring] at hc
    have hre : (ν + α + 2 * (k : ℂ)).re = (ν + α).re + 2 * k := by simp
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, hnw, hnu, hc, hre,
      Real.rpow_add hw, Complex.norm_natCast]
    have hR := norm_riseProd_le α k
    have hpow : (x / 2) ^ (2 * (k : ℝ)) = r ^ k := by
      rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
      simp only [r]; ring
    rw [hpow]
    calc ‖(2 : ℂ) ^ α‖ * (‖riseProd α k‖ / k !) * ((x / 2) ^ (ν + α).re * r ^ k *
          (‖(Gamma (ν + α + ((2 * k + m : ℕ) : ℂ) + 1))⁻¹‖ / m ! * r ^ m)) ≤
        ‖(2 : ℂ) ^ α‖ * (A ^ k * k ! / k !) * ((x / 2) ^ (ν + α).re * r ^ k *
          (D / k ! / m ! * r ^ m)) := by gcongr
      _ = K * ((A * r) ^ k / k ! * (r ^ m / m !)) := by simp only [K]; field_simp; ring
  -- the antidiagonal sums
  have hdiag : ∀ n : ℕ, ∑ p ∈ antidiagonal n, G p =
      1 / Gamma α * (besselC ν n * (1 / 2 : ℂ) ^ ν * (1 / 4 : ℂ) ^ n *
        ((x : ℂ) ^ (α + (ν + 2 * n + 1) - 1) * betaIntegral (ν + 2 * n + 1) α)) := by
    intro n
    set c := ν + α + n + 1
    have hcre : 0 < c.re := by simp only [c]; simp; positivity
    have hcn : ∀ k, riseProd c k ≠ 0 := riseProd_ne_zero hcre
    have hGc : Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hcre
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ k ∈ range (n + 1), G (k, n - k) =
        ((2 : ℂ) ^ α * w ^ (ν + α) * u ^ n / Gamma c / (n ! : ℂ) * (-1) ^ n) *
          ((n.choose k : ℂ) * ((-1) ^ k * riseProd α k / riseProd c k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [G]
      unfold besselC
      have hg : ν + α + 2 * (k : ℂ) + ((n - k : ℕ) : ℂ) + 1 = c + k := by
        simp only [c]; push_cast [Nat.cast_sub hkn]; ring
      rw [hg, Gamma_add_nat_eq_riseProd hcre]
      have hw2 : w ^ (ν + α + 2 * (k : ℂ)) = w ^ (ν + α) * u ^ k := by
        rw [show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_add _ _ hw0, cpow_natCast,
          hu, pow_mul]
      rw [hw2]
      have hc : ((n.choose k : ℕ) : ℂ) * (k ! : ℂ) * ((n - k) ! : ℂ) = (n ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hsign : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
        have : (-1 : ℂ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hupow : u ^ k * u ^ (n - k) = u ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
      rw [hsign, ← hc]
      have hfk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfm : ((n - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hch : ((n.choose k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
      have := hcn k
      rw [← hupow]
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum]
    -- Chu–Vandermonde
    have hchu : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((-1) ^ k * riseProd α k / riseProd c k) =
        riseProd (c - α) n / riseProd c n := by
      rw [eq_div_iff (hcn n), sum_mul, ← chu_vandermonde α c n]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have := riseProd_add c k (n - k)
      rw [Nat.add_sub_cancel' hkn] at this
      rw [this]
      have := hcn k
      field_simp
    rw [hchu]
    -- Gamma identities
    have h1 : riseProd (c - α) n = Gamma (ν + 2 * n + 1) / Gamma (ν + n + 1) := by
      have hs : 0 < (ν + n + 1).re := by simp; positivity
      have := Gamma_add_nat_eq_riseProd hs n
      rw [show ν + n + 1 + (n : ℂ) = ν + 2 * n + 1 by ring] at this
      rw [this, show c - α = ν + n + 1 by simp only [c]; ring]
      field_simp [Complex.Gamma_ne_zero_of_re_pos hs]
    have h2 : Gamma c * riseProd c n = Gamma (ν + 2 * n + 1 + α) := by
      rw [← Gamma_add_nat_eq_riseProd hcre]; simp only [c]; ring_nf
    have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := ν + 2 * n + 1) (t := α)
      (by simp; positivity) hα
    have hGs : Gamma (ν + 2 * n + 1 + α) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    have hGa : Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
    have hGn : Gamma (ν + n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    have hbeta : betaIntegral (ν + 2 * n + 1) α = Gamma (ν + 2 * n + 1) * Gamma α /
        Gamma (ν + 2 * n + 1 + α) := by
      rw [eq_div_iff hGs]; linear_combination -hB
    -- the scalar factors
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hsc : (2 : ℂ) ^ α * w ^ (ν + α) * u ^ n =
        (1 / 2 : ℂ) ^ ν * (1 / 4 : ℂ) ^ n * (x : ℂ) ^ (α + (ν + 2 * n + 1) - 1) := by
      have e1 : w = (x : ℂ) * ((1 / 2 : ℝ) : ℂ) := by simp only [w]; push_cast; ring
      rw [e1, mul_cpow_ofReal_nonneg hx.le (by norm_num),
        cpow_add _ _ (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0)]
      have e2 : (2 : ℂ) ^ α * ((1 / 2 : ℝ) : ℂ) ^ α = 1 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
        norm_num
      have e3 : (x : ℂ) ^ (α + (ν + 2 * n + 1) - 1) = (x : ℂ) ^ (ν + α) * (x : ℂ) ^ (2 * n) := by
        rw [show α + (ν + 2 * n + 1) - 1 = (ν + α) + ((2 * n : ℕ) : ℂ) by push_cast; ring,
          cpow_add _ _ hx0, cpow_natCast]
      rw [e3]
      simp only [u]
      push_cast
      rw [show (2 : ℂ) ^ α * ((x : ℂ) ^ (ν + α) * ((1 / 2 : ℂ) ^ ν * (1 / 2 : ℂ) ^ α)) * (1 / 4 * (x : ℂ) ^ 2) ^ n =
        ((2 : ℂ) ^ α * (1 / 2 : ℂ) ^ α) * ((1 / 2 : ℂ) ^ ν * (1 / 4 : ℂ) ^ n * ((x : ℂ) ^ (ν + α) *
          (x : ℂ) ^ (2 * n))) by rw [mul_pow, ← pow_mul]; ring]
      push_cast at e2
      rw [e2]; ring
    unfold besselC
    rw [hbeta, h1, hsc]
    rw [show riseProd c n = Gamma (ν + 2 * n + 1 + α) / Gamma c by rw [← h2]; field_simp]
    have hfn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [show ν + n + 1 = ν + (n : ℂ) + 1 by rfl]
    field_simp
  have hRs : Summable fun k : ℕ =>
      (2 : ℂ) ^ α * (riseProd α k / (k ! : ℂ)) * besselJ (ν + α + 2 * k) (x : ℂ) := by
    refine Summable.of_norm_bounded hGs.prod fun k => ?_
    rw [← (hG k).tsum_eq]
    exact norm_tsum_le_tsum_norm (hGs.comp_injective (fun a b h => by simpa using h))
  have htsum : ∑' k, (2 : ℂ) ^ α * (riseProd α k / (k ! : ℂ)) * besselJ (ν + α + 2 * k) (x : ℂ) =
      1 / Gamma α * ∫ t in (0 : ℝ)..x, (((x - t : ℝ)) : ℂ) ^ (α - 1) * besselJ ν (t : ℂ) := by
    rw [show (fun k : ℕ => (2 : ℂ) ^ α * (riseProd α k / (k ! : ℂ)) * besselJ (ν + α + 2 * k) (x : ℂ)) =
      fun k => ∑' m, G (k, m) from funext fun k => (hG k).tsum_eq.symm,
      tsum_tsum_eq_tsum_antidiagonal hGs.of_norm]
    simp only [hdiag]
    rw [tsum_mul_left, (hasSum_integral_frac_besselJ hα hν hx).tsum_eq]
  rw [← htsum]; exact hRs.hasSum

end Azurite.DLMF
