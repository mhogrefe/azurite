/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Gegenbauer

@[expose] public section

/-!
# DLMF §10.23(iii): Neumann's expansion, 10.23.10–10.23.14

`bessel_regroup`: in `∑ c_mz^m` replace `z^m` by its Bessel series (10.23.15; 10.12.4 for `m = 0`) and
collect the terms with the same `n = m + 2k`; the double series converges absolutely where `∑ c_mz^m`
does. With `c_m = t^{−m−1}` this is **10.23.12** for the polynomials of **10.23.13**; with Taylor
coefficients, given by Cauchy's integrals, it is **10.23.10**–**10.23.11**; with order `ν` it is
**10.23.14**.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

theorem bessel_regroup {g : ℕ → ℕ → ℂ} {J P c : ℕ → ℂ} {B X Y : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hP : ∀ m, HasSum (fun k => g m k * J (m + 2 * k)) (P m))
    (hb : ∀ m k, ‖g m k * J (m + 2 * k)‖ ≤ B * X ^ m * (Y ^ k / (k ! : ℝ)))
    (hc : Summable fun m => ‖c m‖ * X ^ m) :
    HasSum (fun n => (∑ k ∈ Finset.range (n / 2 + 1), c (n - 2 * k) * g (n - 2 * k) k) * J n)
      (∑' m, c m * P m) := by
  set F : ℕ × ℕ → ℂ := fun p => c p.1 * (g p.1 p.2 * J (p.1 + 2 * p.2)) with hF
  have hFs : Summable F := by
    refine Summable.of_norm_bounded ((hc.mul_of_nonneg (Real.summable_pow_div_factorial Y)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left B) fun p => ?_
    simp only [hF]
    rw [norm_mul]
    calc _ ≤ ‖c p.1‖ * (B * X ^ p.1 * (Y ^ p.2 / (p.2 ! : ℝ))) := by gcongr; exact hb _ _
      _ = _ := by ring
  have hval : ∑' p, F p = ∑' m, c m * P m := by
    refine (hFs.hasSum.prod_fiberwise fun m => (hP m).mul_left (c m)).tsum_eq.symm
  -- regroup
  set G : ℕ × ℕ → ℂ := fun p => if 2 * p.2 ≤ p.1 then c (p.1 - 2 * p.2) * g (p.1 - 2 * p.2) p.2 * J p.1
    else 0 with hG
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + 2 * p.2, p.2) := fun a b h => by
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have h1 : HasSum G (∑' m, c m * P m) := by
    rw [← hinj.hasSum_iff fun p hp => by
      simp only [hG]
      rw [ite_eq_right]
      intro h
      exact hp ⟨(p.1 - 2 * p.2, p.2), by ext <;> simp; omega⟩, ← hval]
    refine hFs.hasSum.congr_fun fun p => ?_
    simp only [hG, hF, Function.comp_apply]
    rw [ite_eq_left (by omega), show p.1 + 2 * p.2 - 2 * p.2 = p.1 by omega]; ring
  refine h1.prod_fiberwise fun n => ?_
  rw [Finset.sum_mul]
  have h2 : ∀ k ∈ Finset.range (n / 2 + 1), c (n - 2 * k) * g (n - 2 * k) k * J n = G (n, k) :=
    fun k hk => by
      simp only [hG]
      rw [ite_eq_left (by rw [Finset.mem_range] at hk; omega)]
  rw [Finset.sum_congr rfl h2]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  simp only [hG]
  rw [ite_eq_right (by rw [Finset.mem_range] at hk; omega)]

/-! ### Order `0` -/

/-- `z^m = 2^m∑_k neumannG m k·J_{m+2k}(z)`. -/
noncomputable def neumannG (m k : ℕ) : ℂ :=
  if m + k = 0 then 1 else ((m + 2 * k : ℕ) : ℂ) * ((m + k - 1)! : ℂ) / (k ! : ℂ)

theorem hasSum_neumannG (m : ℕ) (z : ℂ) :
    HasSum (fun k => neumannG m k * besselJ ((m + 2 * k : ℕ) : ℂ) z) ((1 / 2 * z) ^ m) := by
  cases m with
  | zero =>
    have h := dlmf_10_12_4 z
    rw [pow_zero]
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one]
    convert h using 1
    · funext k
      rw [neumannG, ite_eq_right (by omega), show 0 + (k + 1) - 1 = k by omega, Nat.factorial_succ]
      have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      push_cast
      rw [zero_add]
      congr 1
      field_simp
    · simp [neumannG]
  | succ m =>
    have hν : NonPole ((m + 1 : ℕ) : ℂ) := fun n e => by
      have : (((m + 1 + n : ℕ)) : ℂ) = 0 := by push_cast at e ⊢; linear_combination e
      exact absurd this (Nat.cast_ne_zero.2 (by omega))
    have h := (plane_zero hν z).mul_left ((1 / 2 * z) ^ (m + 1))
    rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    have e : (-(1 / 4 * z ^ 2)) ^ k * (-1) ^ k = (1 / 2 * z) ^ (2 * k) := by
      rw [← mul_pow, pow_mul]; congr 1; ring
    have hG : Gamma (((m + 1 : ℕ) : ℂ) + k) = ((m + 1 + k - 1)! : ℂ) := by
      rw [show ((m + 1 : ℕ) : ℂ) + k = ((m + k : ℕ) : ℂ) + 1 by push_cast; ring,
        Complex.Gamma_nat_eq_factorial, show m + 1 + k - 1 = m + k by omega]
    rw [e, neumannG, ite_eq_right (by omega), besselJ_nat_eq, hG, pow_add,
      show ((m + 1 : ℕ) : ℂ) + 2 * k = ((m + 1 + 2 * k : ℕ) : ℂ) by push_cast; ring]
    ring

theorem norm_besselJ_nat_le (n : ℕ) (z : ℂ) :
    ‖besselJ n z‖ ≤ Real.exp (‖z‖ ^ 2 / 4) * ((‖z‖ / 2) ^ n / (n ! : ℝ)) := by
  have h1 := norm_besselE_le (μ := n) (C := 1 / (n ! : ℝ)) (fun k => by
    rw [show (n : ℂ) + k + 1 = ((n + k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial, norm_inv, Complex.norm_natCast, ← one_div]
    gcongr; exact Nat.le_add_right n k) z
  have h2 : ‖(1 / 2 : ℂ) * z‖ = ‖z‖ / 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
  rw [besselJ_nat_eq, norm_mul, norm_pow, h2]
  calc _ ≤ (‖z‖ / 2) ^ n * (1 / (n ! : ℝ) * Real.exp (‖z‖ ^ 2 / 4)) := by gcongr
    _ = _ := by ring

theorem norm_neumannG_mul_le (m k : ℕ) (z : ℂ) :
    ‖neumannG m k * besselJ ((m + 2 * k : ℕ) : ℂ) z‖ ≤
      Real.exp (‖z‖ ^ 2 / 4) * (‖z‖ / 2) ^ m * (((‖z‖ / 2) ^ 2) ^ k / (k ! : ℝ)) := by
  have h1 := norm_besselJ_nat_le (m + 2 * k) z
  have h2 : ‖neumannG m k‖ / ((m + 2 * k)! : ℝ) ≤ 1 / (k ! : ℝ) := by
    rw [neumannG]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
      simp
    · obtain ⟨j, hj⟩ : ∃ j, m + 2 * k = j + 1 := ⟨m + 2 * k - 1, by omega⟩
      have h3 : ((m + k - 1)! : ℝ) ≤ (j ! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      rw [hj, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        Nat.factorial_succ]
      push_cast
      have hf : (0 : ℝ) < j ! := by positivity
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ ((j : ℝ) + 1) * (k ! : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 this]
  rw [norm_mul]
  calc _ ≤ ‖neumannG m k‖ * (Real.exp (‖z‖ ^ 2 / 4) * ((‖z‖ / 2) ^ (m + 2 * k) /
        ((m + 2 * k)! : ℝ))) := by gcongr
    _ = Real.exp (‖z‖ ^ 2 / 4) * (‖z‖ / 2) ^ (m + 2 * k) *
        (‖neumannG m k‖ / ((m + 2 * k)! : ℝ)) := by ring
    _ ≤ Real.exp (‖z‖ ^ 2 / 4) * (‖z‖ / 2) ^ (m + 2 * k) * (1 / (k ! : ℝ)) := by gcongr
    _ = _ := by rw [pow_add, pow_mul]; ring

/-- Neumann's expansion from a power series: if `∑ |c_m||z|^m < ∞` then
`∑ c_mz^m = ∑_n (∑_{k ≤ n/2} 2^{n−2k}c_{n−2k}·neumannG (n−2k) k)J_n(z)`. -/
theorem hasSum_neumann {c : ℕ → ℂ} {z : ℂ} (hc : Summable fun m => ‖c m‖ * ‖z‖ ^ m) :
    HasSum (fun n : ℕ => (∑ k ∈ Finset.range (n / 2 + 1),
      2 ^ (n - 2 * k) * c (n - 2 * k) * neumannG (n - 2 * k) k) * besselJ n z) (∑' m, c m * z ^ m) := by
  have h := bessel_regroup (g := neumannG) (J := fun n => besselJ (n : ℂ) z)
    (P := fun m => (1 / 2 * z) ^ m) (c := fun m => 2 ^ m * c m) (Real.exp_pos _).le
    (by positivity : 0 ≤ ‖z‖ / 2) (by positivity) (fun m => hasSum_neumannG m z)
    (fun m k => norm_neumannG_mul_le m k z) (hc.congr fun m => by
      rw [norm_mul, norm_pow, Complex.norm_two, div_pow]; field_simp)
  have e : ∑' m, 2 ^ m * c m * (1 / 2 * z) ^ m = ∑' m, c m * z ^ m := tsum_congr fun m => by
    have : (2 : ℂ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow]; linear_combination (c m * z ^ m) * this
  rw [e] at h
  exact h

/-! ### DLMF 10.23.12 and 10.23.13 -/

/-- **DLMF 10.23.13** (definition): Neumann's polynomials, `O_0(t) = 1/t`,
`O_n(t) = ¼∑_{k=0}^{⌊n/2⌋} (n−k−1)!n/k!·(2/t)^{n−2k+1}` for `n ≥ 1`. -/
noncomputable def neumannO (n : ℕ) (t : ℂ) : ℂ :=
  if n = 0 then 1 / t else 1 / 4 * ∑ k ∈ Finset.range (n / 2 + 1),
    ((n - k - 1)! : ℂ) * n / (k ! : ℂ) * (2 / t) ^ (n - 2 * k + 1)

theorem neumannO_eq (n : ℕ) (t : ℂ) : (if n = 0 then 1 else 2) * neumannO n t =
    ∑ k ∈ Finset.range (n / 2 + 1), 2 ^ (n - 2 * k) * neumannG (n - 2 * k) k *
      (1 / t ^ (n - 2 * k + 1)) := by
  rw [neumannO]
  split_ifs with h
  · subst h; simp [neumannG]
  · rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [neumannG, ite_eq_right (by omega), show n - 2 * k + 2 * k = n by omega,
      show n - 2 * k + k - 1 = n - k - 1 by omega, div_pow, pow_succ (2 : ℂ)]
    ring

/-- **DLMF 10.23.12**: `1/(t − z) = J_0(z)O_0(t) + 2∑_{k≥1} J_k(z)O_k(t)`, `|z| < |t|`. -/
theorem dlmf_10_23_12 {z t : ℂ} (h : ‖z‖ < ‖t‖) :
    HasSum (fun k : ℕ => 2 * (besselJ (k + 1 : ℕ) z * neumannO (k + 1) t))
      (1 / (t - z) - besselJ 0 z * neumannO 0 t) := by
  have ht : 0 < ‖t‖ := (norm_nonneg z).trans_lt h
  have ht0 : t ≠ 0 := norm_pos_iff.1 ht
  have hq : ‖z / t‖ < 1 := by rw [norm_div, div_lt_one ht]; exact h
  have hc : Summable fun m : ℕ => ‖1 / t ^ (m + 1)‖ * ‖z‖ ^ m := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left (1 / ‖t‖)).congr fun m => ?_
    rw [norm_div, norm_div, norm_one, norm_pow, div_pow, pow_succ]; field_simp
  have h1 := hasSum_neumann hc
  have e : ∑' m : ℕ, 1 / t ^ (m + 1) * z ^ m = 1 / (t - z) := by
    have h2 := (hasSum_geometric_of_norm_lt_one hq).mul_left (1 / t)
    have h3 : 1 / t * (1 - z / t)⁻¹ = 1 / (t - z) := by
      have : t - z ≠ 0 := sub_ne_zero.2 fun e => by rw [e] at h; exact lt_irrefl _ h
      have h4 : 1 - z / t = (t - z) / t := by field_simp
      rw [h4, inv_div]; field_simp
    rw [h3] at h2
    refine (h2.congr_fun fun m => ?_).tsum_eq
    rw [div_pow, pow_succ]; field_simp
  rw [e] at h1
  have h2 : HasSum (fun n : ℕ => (if n = 0 then 1 else 2) * neumannO n t * besselJ n z)
      (1 / (t - z)) := h1.congr_fun fun n => by
    rw [neumannO_eq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  rw [Finset.sum_range_one] at h3
  convert h3 using 1
  · funext k
    rw [ite_eq_right (Nat.succ_ne_zero k)]; ring
  · simp only [↓reduceIte, Nat.cast_zero]; ring

/-! ### DLMF 10.23.10 and 10.23.11 -/

/-- **DLMF 10.23.11**: `a_k = (2πi)^{−1}∫_{|t|=c′} f(t)O_k(t)dt`. -/
noncomputable def neumannCoeff (f : ℂ → ℂ) (c' : ℝ) (k : ℕ) : ℂ :=
  1 / (2 * π * I) * ∮ t in C(0, c'), f t * neumannO k t

/-- The Taylor coefficients at `0`. -/
noncomputable def taylorC (f : ℂ → ℂ) (m : ℕ) : ℂ := iteratedDeriv m f 0 / (m ! : ℂ)

theorem circleIntegral_taylorC {f : ℂ → ℂ} {c c' : ℝ} (hf : DifferentiableOn ℂ f (ball 0 c))
    (h0 : 0 < c') (h1 : c' < c) (m : ℕ) :
    ∮ t in C(0, c'), f t * (1 / t ^ (m + 1)) = 2 * π * I * taylorC f m := by
  have hsub : closedBall (0 : ℂ) c' ⊆ ball 0 c := closedBall_subset_ball h1
  have h := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    h0 m (s := ∅) (c := 0) countable_empty (hf.continuousOn.mono hsub) fun z hz =>
      hf.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1)))
  simp only [sub_zero, smul_eq_mul] at h
  rw [taylorC]
  calc _ = ∮ t in C(0, c'), 1 / t ^ (m + 1) * f t := by
        refine circleIntegral.integral_congr h0.le fun t _ => ?_
        ring
    _ = _ := by rw [h]; ring

theorem taylorC_summable {f : ℂ → ℂ} {c ρ : ℝ} (hf : DifferentiableOn ℂ f (ball 0 c)) (h0 : 0 ≤ ρ)
    (h1 : ρ < c) : Summable fun m => ‖taylorC f m‖ * ρ ^ m := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (z := (ρ : ℂ)) (by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg h0]; exact h1)
  refine h.summable.norm.congr fun m => ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg h0, taylorC, norm_div, norm_inv]; ring

theorem taylorC_tsum {f : ℂ → ℂ} {c : ℝ} (hf : DifferentiableOn ℂ f (ball 0 c)) {z : ℂ}
    (hz : ‖z‖ < c) : ∑' m, taylorC f m * z ^ m = f z := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (z := z) (by rwa [mem_ball_zero_iff])
  refine (h.congr_fun fun m => ?_).tsum_eq
  rw [sub_zero, smul_eq_mul, smul_eq_mul, taylorC]; ring

theorem neumannCoeff_eq {f : ℂ → ℂ} {c c' : ℝ} (hf : DifferentiableOn ℂ f (ball 0 c)) (h0 : 0 < c')
    (h1 : c' < c) (n : ℕ) : (if n = 0 then 1 else 2) * neumannCoeff f c' n =
      ∑ k ∈ Finset.range (n / 2 + 1), 2 ^ (n - 2 * k) * taylorC f (n - 2 * k) *
        neumannG (n - 2 * k) k := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hci : ∀ m : ℕ, CircleIntegrable (fun t => f t * (1 / t ^ (m + 1))) 0 c' := fun m => by
    refine ContinuousOn.circleIntegrable h0.le ((hf.continuousOn.mono fun t ht => ?_).mul
      (continuousOn_const.div (by fun_prop) fun t ht => ?_))
    · rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 ht]; exact h1
    · refine pow_ne_zero _ (norm_pos_iff.1 ?_)
      rw [mem_sphere_zero_iff_norm.1 ht]; exact h0
  have h2 : (if n = 0 then 1 else 2) * (∮ t in C(0, c'), f t * neumannO n t) =
      ∑ k ∈ Finset.range (n / 2 + 1), 2 ^ (n - 2 * k) * neumannG (n - 2 * k) k *
        ∮ t in C(0, c'), f t * (1 / t ^ (n - 2 * k + 1)) := by
    have h3 := circleIntegral.integral_fun_sum (s := Finset.range (n / 2 + 1)) (c := 0) (R := c')
      (f := fun k t => 2 ^ (n - 2 * k) * neumannG (n - 2 * k) k * (f t * (1 / t ^ (n - 2 * k + 1))))
      fun k _ => (hci (n - 2 * k)).const_mul _
    simp only [circleIntegral.integral_const_mul] at h3
    rw [← circleIntegral.integral_const_mul, ← h3]
    refine circleIntegral.integral_congr h0.le fun t _ => ?_
    beta_reduce
    rw [show (if n = 0 then (1 : ℂ) else 2) * (f t * neumannO n t) =
      f t * ((if n = 0 then 1 else 2) * neumannO n t) by ring, neumannO_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [neumannCoeff, ← mul_assoc, mul_comm _ (1 / (2 * π * I)), mul_assoc, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [circleIntegral_taylorC hf h0 h1]
  field_simp

/-- **DLMF 10.23.10** (Neumann's expansion): for `f` analytic in `|z| < c` and `a_k` from 10.23.11 with any
`0 < c′ < c`, `f(z) = a_0J_0(z) + 2∑_{k≥1} a_kJ_k(z)` for `|z| < c`. -/
theorem dlmf_10_23_10 {f : ℂ → ℂ} {c c' : ℝ} (hf : DifferentiableOn ℂ f (ball 0 c)) (h0 : 0 < c')
    (h1 : c' < c) {z : ℂ} (hz : ‖z‖ < c) :
    HasSum (fun k : ℕ => 2 * (neumannCoeff f c' (k + 1) * besselJ (k + 1 : ℕ) z))
      (f z - neumannCoeff f c' 0 * besselJ 0 z) := by
  have h := hasSum_neumann (taylorC_summable hf (norm_nonneg z) hz)
  rw [taylorC_tsum hf hz] at h
  have h2 : HasSum (fun n : ℕ => (if n = 0 then 1 else 2) * neumannCoeff f c' n * besselJ n z)
      (f z) := h.congr_fun fun n => by rw [neumannCoeff_eq hf h0 h1]
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  rw [Finset.sum_range_one] at h3
  convert h3 using 1
  · funext k
    rw [ite_eq_right (Nat.succ_ne_zero k)]; ring
  · simp only [↓reduceIte, Nat.cast_zero]; ring

/-! ### DLMF 10.23.14 -/

/-- `z^{ν+m} = 2^{ν+m}∑_k neumannGν ν m k·J_{ν+m+2k}(z)`. -/
noncomputable def neumannGν (ν : ℂ) (m k : ℕ) : ℂ :=
  (ν + (m + 2 * k : ℕ)) * Gamma (ν + (m + k : ℕ)) / (k ! : ℂ)

theorem exists_neumannGν_bound {ν : ℂ} (hν : NonPole ν) (z : ℂ) {κ : ℝ} (hκ : 1 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m k : ℕ, ‖neumannGν ν m k * besselJ (ν + (m + 2 * k : ℕ)) z‖ ≤
      B * (κ ^ 3 * (‖z‖ / 2)) ^ m * ((κ ^ 5 * (‖z‖ / 2) ^ 2) ^ k / (k ! : ℝ)) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨E, hE0, hE⟩ := exists_besselE_order_bound hν z hκ
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound hν hκ
  obtain ⟨N, hN0, hN⟩ := exists_succ_le_geom hκ
  have hh : ‖(1 / 2 : ℂ) * z‖ = ‖z‖ / 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
  -- `J_{ν+n}(z)`
  obtain ⟨W, hW0, hW⟩ : ∃ W : ℝ, 0 ≤ W ∧ ∀ n : ℕ, ‖besselJ (ν + n) z‖ ≤
      W * (‖z‖ / 2) ^ n * κ ^ n / (n ! : ℝ) := by
    by_cases hz : z = 0
    · refine ⟨0, le_rfl, fun n => ?_⟩
      have : besselJ (ν + n) z = 0 := by
        rw [hz, besselJ_eq_mul_besselE, mul_zero, zero_cpow (hν.add_ne n), zero_mul]
      rw [this]; simp
    · refine ⟨‖(1 / 2 * z) ^ ν‖ * E, by positivity, fun n => ?_⟩
      rw [besselJ_eq_mul_besselE, cpow_add _ _ (mul_ne_zero (by norm_num) hz), cpow_natCast, norm_mul,
        norm_mul, norm_pow, hh]
      calc _ ≤ ‖(1 / 2 * z) ^ ν‖ * (‖z‖ / 2) ^ n * (E * κ ^ n / (n ! : ℝ)) := by gcongr; exact hE n
        _ = _ := by ring
  refine ⟨(‖ν‖ + 1) * N * G * W, by positivity, fun m k => ?_⟩
  have n1 : ‖ν + ((m + 2 * k : ℕ) : ℂ)‖ ≤ (‖ν‖ + 1) * (N * κ ^ (m + 2 * k)) := by
    have h3 := norm_add_le ν ((m + 2 * k : ℕ) : ℂ)
    rw [Complex.norm_natCast] at h3
    have h4 := hN (m + 2 * k)
    nlinarith [norm_nonneg ν, mul_nonneg (norm_nonneg ν)
      (Nat.cast_nonneg (m + 2 * k) : (0 : ℝ) ≤ ((m + 2 * k : ℕ) : ℝ))]
  have n2 : ‖Gamma (ν + ((m + k : ℕ) : ℂ))‖ ≤ G * κ ^ (m + k) * ((m + k)! : ℝ) :=
    (div_le_iff₀ (by positivity)).1 (hG (m + k))
  have n3 : ((m + k)! : ℝ) / ((m + 2 * k)! : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.factorial_le (by omega)
  rw [neumannGν, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
  calc _ ≤ (‖ν‖ + 1) * (N * κ ^ (m + 2 * k)) * (G * κ ^ (m + k) * ((m + k)! : ℝ)) / (k ! : ℝ) *
        (W * (‖z‖ / 2) ^ (m + 2 * k) * κ ^ (m + 2 * k) / ((m + 2 * k)! : ℝ)) := by
        gcongr
        exact hW _
    _ = (‖ν‖ + 1) * N * G * W * (κ ^ (m + 2 * k) * κ ^ (m + k) * κ ^ (m + 2 * k) *
        (‖z‖ / 2) ^ (m + 2 * k)) / (k ! : ℝ) * (((m + k)! : ℝ) / ((m + 2 * k)! : ℝ)) := by ring
    _ ≤ (‖ν‖ + 1) * N * G * W * (κ ^ (m + 2 * k) * κ ^ (m + k) * κ ^ (m + 2 * k) *
        (‖z‖ / 2) ^ (m + 2 * k)) / (k ! : ℝ) := mul_le_of_le_one_right (by positivity) n3
    _ = _ := by
        have e : κ ^ (m + 2 * k) * κ ^ (m + k) * κ ^ (m + 2 * k) = (κ ^ 3) ^ m * (κ ^ 5) ^ k := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        rw [e, mul_pow, mul_pow, pow_add, pow_mul (‖z‖ / 2)]; ring

/-- **DLMF 10.23.14**: for `f` analytic in `|z| < c` and `ν ≠ 0, −1, −2, …`,
`z^νf(z) = a_0J_ν(z) + 2∑_{k≥1} a_kJ_{ν+k}(z)`, `0 < |z| < c`, where, with `f(z) = ∑ f_mz^m`,
`2a_n = 2^{ν+n}(ν+n)∑_{k≤n/2} Γ(ν+n−k)/(k!4^k)·f_{n−2k}` for `n ≥ 1` and `a_0` is the same expression
for `n = 0`, without the factor `2`. -/
theorem dlmf_10_23_14 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -n) {f : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 c)) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < c) :
    HasSum (fun n : ℕ => 2 ^ ν * (∑ k ∈ Finset.range (n / 2 + 1),
      2 ^ (n - 2 * k) * taylorC f (n - 2 * k) * ((ν + n) * Gamma (ν + (n - k : ℕ)) / (k ! : ℂ))) *
        besselJ (ν + n) z) (z ^ ν * f z) := by
  have hν' : NonPole ν := hν
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc0 : 0 < c := hzn.trans hz
  obtain ⟨κ, hκ, hκ2⟩ := exists_slack 3 ((div_lt_one hc0).2 hz)
  have hκ0 : 0 < κ := by linarith
  have hρ : κ ^ 3 * ‖z‖ < c := by
    rw [← mul_div_assoc, div_lt_one hc0] at hκ2; exact hκ2
  obtain ⟨B, hB0, hB⟩ := exists_neumannGν_bound hν' z hκ
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have h := bessel_regroup (g := neumannGν ν) (J := fun n => besselJ (ν + n) z)
    (P := fun m => (1 / 2 * z) ^ (ν + m)) (c := fun m => 2 ^ m * taylorC f m) hB0
    (by positivity : 0 ≤ κ ^ 3 * (‖z‖ / 2)) (by positivity : 0 ≤ κ ^ 5 * (‖z‖ / 2) ^ 2)
    (fun m => by
      refine (dlmf_10_23_15 (hν'.add m) hz0).congr_fun fun k => ?_
      rw [neumannGν]; push_cast; rw [← add_assoc, ← add_assoc]) hB
    ((taylorC_summable hf (by positivity) hρ).congr fun m => by
      rw [norm_mul, norm_pow, Complex.norm_two, show κ ^ 3 * ‖z‖ = 2 * (κ ^ 3 * (‖z‖ / 2)) by ring,
        mul_pow 2]; ring)
  have h2 : (2 : ℂ) ^ ν * (1 / 2 * z) ^ ν = z ^ ν := by
    have h3 := ofReal_pos_mul_cpow two_pos (1 / 2 * z) ν
    rw [show ((2 : ℝ) : ℂ) * (1 / 2 * z) = z by push_cast; ring] at h3
    rw [h3]; push_cast; rfl
  have e : 2 ^ ν * ∑' m : ℕ, 2 ^ m * taylorC f m * (1 / 2 * z) ^ (ν + m) = z ^ ν * f z := by
    rw [← taylorC_tsum hf hz, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have : (2 : ℂ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [cpow_add _ _ hz2, cpow_natCast, mul_pow (1 / 2 : ℂ), ← h2]
    linear_combination (2 ^ ν * taylorC f m * (1 / 2 * z) ^ ν * z ^ m) * this
  have h3 := h.mul_left (2 ^ ν)
  rw [e] at h3
  refine h3.congr_fun fun n => ?_
  rw [← mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [neumannGν, show n - 2 * k + 2 * k = n by omega, show n - 2 * k + k = n - k by omega]

end Azurite.DLMF
