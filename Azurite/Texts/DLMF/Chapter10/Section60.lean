/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section2Sine
public import Azurite.Texts.DLMF.Chapter10.Section23Gegenbauer
public import Azurite.Texts.DLMF.Chapter10.Section47Rec
public import Azurite.Texts.DLMF.Chapter10.Section54Legendre

@[expose] public section

/-!
# DLMF §10.60: Sums of spherical Bessel functions, (i) and (iii)

`P_n(x)` is `(legendreC n).eval x`, for complex `x`. The duplication formulas (ii) are in `Section60Dup.lean`, 10.60.10 in
`Section60J0.lean`.

* (i) Gegenbauer's addition theorem 10.23.8 with `ν = ½`, `C_n^{(½)} = P_n` (`gegC_half`). `w` is that of §10.23(ii), `grafW u v α`, the
  root of `u² + v² − 2uv cos α` with `w → u` as `v → 0`. **10.60.1** (`dlmf_10_60_1`) and **10.60.3** (`dlmf_10_60_3`) hold for
  `|ve^{±iα}| < |u|`, without a condition on phases, **10.60.2** (`dlmf_10_60_2`) for all `u`, `v`, `α` and both roots.
* (iii) **10.60.7–10.60.9** (`dlmf_10_60_7`, `dlmf_10_60_8`, `dlmf_10_60_9`) from 10.23.9; **10.60.11** (`dlmf_10_60_11`):
  `(z𝗃_n²)′ = z𝗃_{n−1}𝗃_n − z𝗃_n𝗃_{n+1}` telescopes; **10.60.12**, **10.60.13** (`dlmf_10_60_12`, `dlmf_10_60_13`) from 10.60.2;
  **10.60.14** (`dlmf_10_60_14`): `∂²/∂u∂v` of 10.60.2 with `α = 0`, at `u = v = z`.
-/

open Complex Filter Topology Polynomial Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `C_n^{(½)} = P_n` -/

/-- The term `l` of `C_n^{(λ)}(x)`, `0` for `2l > n`. -/
noncomputable def gegCTerm (lam : ℂ) (n : ℕ) (x : ℂ) (l : ℕ) : ℂ :=
  if 2 * l ≤ n then (-1) ^ l * riseProd lam (n - l) / ((l ! : ℂ) * ((n - 2 * l)! : ℂ)) * (2 * x) ^ (n - 2 * l) else 0

theorem gegC_eq_sum (lam : ℂ) (n : ℕ) (x : ℂ) {N : ℕ} (hN : n / 2 + 1 ≤ N) :
    gegC lam n x = ∑ l ∈ Finset.range N, gegCTerm lam n x l := by
  rw [gegC, ← Finset.sum_subset (Finset.range_mono hN) fun l _ hl => ?_]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [gegCTerm, ite_eq_left (by have := Finset.mem_range.1 hl; omega)]
  · rw [gegCTerm, ite_eq_right (by have := Finset.mem_range.not.1 hl; omega)]

theorem gegCTerm_rec (lam : ℂ) (n : ℕ) (x : ℂ) (l : ℕ) : (n + 2) * gegCTerm lam (n + 2) x (l + 1) =
    2 * (n + 1 + lam) * x * gegCTerm lam (n + 1) x (l + 1) - (n + 2 * lam) * gegCTerm lam n x l := by
  have hl : (l ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
  have hl1 : (l : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
  rcases lt_trichotomy (2 * l) n with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * l + 1 + m := ⟨n - 2 * l - 1, by omega⟩
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [gegCTerm, gegCTerm, gegCTerm, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show 2 * l + 1 + m + 2 - (l + 1) = l + 1 + m + 1 by omega, show 2 * l + 1 + m + 2 - 2 * (l + 1) = m + 1 by omega,
      show 2 * l + 1 + m + 1 - (l + 1) = l + 1 + m by omega, show 2 * l + 1 + m + 1 - 2 * (l + 1) = m by omega,
      show 2 * l + 1 + m - l = l + 1 + m by omega, show 2 * l + 1 + m - 2 * l = m + 1 by omega, riseProd_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ (-1 : ℂ), pow_succ (2 * x)]
    push_cast
    field_simp
    ring
  · subst h
    rw [gegCTerm, gegCTerm, gegCTerm, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 2 * l + 2 - (l + 1) = l + 1 by omega, show 2 * l + 2 - 2 * (l + 1) = 0 by omega, show 2 * l - l = l by omega,
      show 2 * l - 2 * l = 0 by omega, riseProd_succ, Nat.factorial_succ, pow_succ (-1 : ℂ)]
    push_cast
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero]
    field_simp
    ring
  · rw [gegCTerm, gegCTerm, gegCTerm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring

/-- `(n + 2)C_{n+2}^{(λ)} = 2(n + 1 + λ)xC_{n+1}^{(λ)} − (n + 2λ)C_n^{(λ)}`. -/
theorem gegC_rec (lam : ℂ) (n : ℕ) (x : ℂ) : (n + 2) * gegC lam (n + 2) x =
    2 * (n + 1 + lam) * x * gegC lam (n + 1) x - (n + 2 * lam) * gegC lam n x := by
  have h0 : ((n : ℂ) + 2) * gegCTerm lam (n + 2) x 0 = 2 * (n + 1 + lam) * x * gegCTerm lam (n + 1) x 0 := by
    have hn : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    rw [gegCTerm, gegCTerm, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [riseProd_succ, Nat.factorial_succ (n + 1), pow_succ (2 * x) (n + 1)]
    push_cast
    rw [show (n : ℂ) + 1 + 1 = n + 2 by ring]
    field_simp
    ring
  rw [gegC_eq_sum lam (n + 2) x (N := n + 3) (by omega), gegC_eq_sum lam (n + 1) x (N := n + 3) (by omega),
    gegC_eq_sum lam n x (N := n + 2) (by omega), Finset.sum_range_succ', Finset.sum_range_succ' _ (n + 2), mul_add, mul_add, h0,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun l _ => gegCTerm_rec lam n x l, Finset.sum_sub_distrib]
  ring

theorem gegC_half (n : ℕ) (x : ℂ) : gegC (1 / 2) n x = (legendreC n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => rw [gegC_zero, legendreC_zero, eval_one]
  | one => rw [legendreC_one, eval_X]; simp [gegC, riseProd]
  | more n h0 h1 =>
    have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have h := congrArg (eval x) (legendreC_rec n)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_X, eval_one] at h
    refine mul_left_cancel₀ hn ?_
    rw [gegC_rec, h, h0, h1]; ring

theorem nonPole_half : NonPole (1 / 2) := fun n h => by
  have h1 := congrArg re h
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  norm_num at h1
  linarith

/-! ### (i) Addition theorems -/

theorem sphJ_eq_besselE (n : ℕ) (z : ℂ) : sphJ n z = ((√π : ℝ) : ℂ) / 2 * (1 / 2 * z) ^ n * besselE (1 / 2 + n) z := by
  rw [sphJ_eq, sphW, zpow_natCast, Int.cast_natCast, add_comm]

/-- 10.60.2 in the form `𝗃_0(w)`, for all `u`, `v`, `α` and both roots `w`. -/
theorem hasSum_sphJ_add {u v w α : ℂ} (hw : w ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * Complex.cos α) :
    HasSum (fun n : ℕ => (2 * n + 1) * sphJ n v * sphJ n u * (legendreC n).eval (Complex.cos α)) (sphJ 0 w) := by
  have h := (geg_addE nonPole_half u v α).mul_left (((√π : ℝ) : ℂ) / 2)
  have hs : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have e : ((√π : ℝ) : ℂ) / 2 * pseries (besselC (1 / 2)) (1 / 4 * (u ^ 2 + v ^ 2 - 2 * u * v * Complex.cos α)) = sphJ 0 w := by
    rw [← hw, sphJ_eq_besselE, pow_zero, mul_one, Nat.cast_zero, add_zero]; rfl
  rw [e] at h
  refine h.congr_fun fun n => ?_
  have e2 : (1 / 4 * (u * v)) ^ n = (1 / 2 * u) ^ n * (1 / 2 * v) ^ n := by rw [← mul_pow]; congr 1; ring
  rw [gegT, gegQJ, gegC_half, sphJ_eq_besselE, sphJ_eq_besselE, Gamma_one_half_eq_sqrt, e2]
  ring

/-- **DLMF 10.60.2**, for all `u`, `v`, `α` with `w ≠ 0`, and both roots `w`. -/
theorem dlmf_10_60_2 {u v w α : ℂ} (hw0 : w ≠ 0) (hw : w ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * Complex.cos α) :
    HasSum (fun n : ℕ => (2 * n + 1) * sphJ n v * sphJ n u * (legendreC n).eval (Complex.cos α)) (Complex.sin w / w) := by
  have h := hasSum_sphJ_add hw
  rwa [eq_div_of_mul_eq hw0 ((mul_comm _ _).trans (mul_sphJ_zero w))] at h

/-- The addition theorem for `√(½π/·)𝒞_{n+½}`, `v ≠ 0`. -/
theorem sph_add_cyl (A B : ℂ) {u v α : ℂ} (h : GrafCond u v α) (hv : v ≠ 0)
    (harg : arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π) :
    HasSum (fun n : ℕ => (2 * n + 1) * sphJ n v * (sphPre u * cylinderC A B (n + 1 / 2) u) * (legendreC n).eval (Complex.cos α))
      (sphPre (grafW u v α) * cylinderC A B (1 / 2) (grafW u v α)) := by
  have hp : ∀ z : ℂ, sphPre z = ((√(π / 2) : ℝ) : ℂ) * (z ^ (1 / 2 : ℂ))⁻¹ := fun z => by rw [sphPre, cpow_neg]
  have hs : ((√(π / 2) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = π / 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hc : (2 : ℂ) ^ (1 / 2 : ℂ) * ((√π : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = π := by
    have h1 : (2 : ℂ) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]; push_cast; rfl
    rw [h1, ← ofReal_mul, ← ofReal_mul, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity),
      show 2 * π * (π / 2) = π * π by ring, Real.sqrt_mul_self Real.pi_pos.le]
  have h1 := (dlmf_10_23_8 A B nonPole_half h hv harg).mul_left ((√(π / 2) : ℝ) : ℂ)
  rw [show ((√(π / 2) : ℝ) : ℂ) * (cylinderC A B (1 / 2) (grafW u v α) / grafW u v α ^ (1 / 2 : ℂ)) =
    sphPre (grafW u v α) * cylinderC A B (1 / 2) (grafW u v α) by rw [hp]; ring] at h1
  refine h1.congr_fun fun n => ?_
  rw [(dlmf_10_47_3 n hv).1, hp, hp, gegC_half, Gamma_one_half_eq_sqrt, add_comm (n : ℂ) (1 / 2)]
  set X := cylinderC A B (1 / 2 + n) u * (u ^ (1 / 2 : ℂ))⁻¹ * (besselJ (1 / 2 + n) v * (v ^ (1 / 2 : ℂ))⁻¹) *
    (legendreC n).eval (Complex.cos α) with hX
  linear_combination (2 * n + 1) * X * hs - (1 / 2 + n) * X * hc

theorem grafW_neg (u v α : ℂ) : grafW (-u) (-v) α = -grafW u v α := by
  have h1 : grafP (-u) (-v) α = grafP u v α := by rw [grafP, grafP, neg_mul, neg_div_neg_eq]
  have h2 : grafQ (-u) (-v) α = grafQ u v α := by rw [grafQ, grafQ, neg_mul, neg_div_neg_eq]
  rw [grafW, grafW, h1, h2, neg_mul]

theorem grafW_I_mul (u v α : ℂ) : grafW (I * u) (I * v) α = I * grafW u v α := by
  have h1 : grafP (I * u) (I * v) α = grafP u v α := by
    rw [grafP, grafP, mul_assoc, mul_div_mul_left _ _ I_ne_zero]
  have h2 : grafQ (I * u) (I * v) α = grafQ u v α := by
    rw [grafQ, grafQ, mul_assoc, mul_div_mul_left _ _ I_ne_zero]
  rw [grafW, grafW, h1, h2, mul_assoc]

theorem grafW_zero_right (u α : ℂ) : grafW u 0 α = u := by simp [grafW, grafP, grafQ]

theorem graf_arg_of_re_nonneg {u v α : ℂ} (h : GrafCond u v α) (hu : 0 ≤ u.re) :
    arg u + (arg (grafP u v α) + arg (grafQ u v α)) / 2 ∈ Ioc (-π) π := by
  have key : ∀ {t : ℂ}, t ∈ Metric.ball (1 : ℂ) 1 → |arg t| < π / 2 := fun {t} ht => by
    refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
    have h3 := (abs_le.1 (abs_re_le_norm (t - 1))).1
    rw [mem_ball_iff_norm] at ht
    rw [sub_re, one_re] at h3; linarith
  obtain ⟨a1, a2⟩ := abs_lt.1 (key h.mem.1)
  obtain ⟨b1, b2⟩ := abs_lt.1 (key h.mem.2)
  obtain ⟨c1, c2⟩ := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hu)
  exact ⟨by linarith, by linarith⟩

theorem sphJ_nat_zero (n : ℕ) : sphJ n 0 = if n = 0 then 1 else 0 := by rw [sphJ_eq, sphW_nat_zero]

theorem sphY_add {u v α : ℂ} (h : GrafCond u v α) : HasSum (fun n : ℕ =>
    (2 * n + 1) * sphJ n v * sphY n u * (legendreC n).eval (Complex.cos α)) (sphY 0 (grafW u v α)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [grafW_zero_right]
    have h1 := hasSum_ite_eq (0 : ℕ) (sphY 0 u)
    refine h1.congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [sphJ_nat_zero, ite_eq_left rfl, ite_eq_left rfl, legendreC_zero, eval_one]; push_cast; ring
    · rw [sphJ_nat_zero, ite_eq_right hn, ite_eq_right hn]; ring
  have main : ∀ {u v : ℂ}, GrafCond u v α → v ≠ 0 → 0 ≤ u.re → HasSum (fun n : ℕ =>
      (2 * n + 1) * sphJ n v * sphY n u * (legendreC n).eval (Complex.cos α)) (sphY 0 (grafW u v α)) := fun {u v} h hv hu => by
    have h1 := sph_add_cyl 0 1 h hv (graf_arg_of_re_nonneg h hu)
    simp only [cylinderC, zero_mul, one_mul, zero_add] at h1
    rw [sphY, Nat.cast_zero, zero_add]
    exact h1
  rcases le_total 0 u.re with hu | hu
  · exact main h hv hu
  · have h' : GrafCond (-u) (-v) α := by
      unfold GrafCond at h ⊢
      rwa [neg_mul, neg_mul, norm_neg, norm_neg, norm_neg]
    have h1 := (main h' (neg_ne_zero.2 hv) (by rw [neg_re]; linarith)).neg
    rw [grafW_neg, (dlmf_10_47_14 0 _).2, zero_add, pow_one, neg_one_mul, neg_neg] at h1
    refine h1.congr_fun fun n => ?_
    rw [(dlmf_10_47_14 n v).1, (dlmf_10_47_14 n u).2, pow_succ]
    linear_combination (-((2 * n + 1) * sphJ n v * sphY n u * (legendreC n).eval (Complex.cos α))) * neg_one_pow_sq n

theorem grafW_ne_zero {u v α : ℂ} (h : GrafCond u v α) : grafW u v α ≠ 0 := mul_ne_zero h.ne (Complex.exp_ne_zero _)

/-- **DLMF 10.60.1**, `|ve^{±iα}| < |u|`. -/
theorem dlmf_10_60_1 {u v α : ℂ} (h : GrafCond u v α) : HasSum (fun n : ℕ =>
    -((2 * n + 1) * sphJ n v * sphY n u * (legendreC n).eval (Complex.cos α))) (Complex.cos (grafW u v α) / grafW u v α) := by
  have h1 := (sphY_add h).neg
  rwa [sphY_zero_eq (grafW_ne_zero h), neg_neg] at h1

/-- **DLMF 10.60.3**, `|ve^{±iα}| < |u|`. -/
theorem dlmf_10_60_3 {u v α : ℂ} (h : GrafCond u v α) : HasSum (fun n : ℕ =>
    2 / π * ((2 * n + 1) * sphI1 n v * sphK n u * (legendreC n).eval (Complex.cos α))) (cexp (-grafW u v α) / grafW u v α) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : ‖(I : ℂ)‖ = 1 := norm_I
  have h' : GrafCond (I * u) (I * v) α := by
    unfold GrafCond at h ⊢
    rw [mul_assoc, mul_assoc]
    simpa only [norm_mul I, hI, one_mul] using h
  have hw := grafW_ne_zero h
  have hw' : I * grafW u v α ≠ 0 := mul_ne_zero I_ne_zero hw
  have h1 := hasSum_sphJ_add (dlmf_10_23_6 h').1
  have h2 := (sphY_add h').mul_left I
  have h3 := (h1.add h2).neg
  have e : -(sphJ 0 (grafW (I * u) (I * v) α) + I * sphY 0 (grafW (I * u) (I * v) α)) = cexp (-grafW u v α) / grafW u v α := by
    rw [grafW_I_mul, sphY_zero_eq hw', eq_div_of_mul_eq hw' ((mul_comm _ _).trans (mul_sphJ_zero _)), mul_comm I (grafW u v α),
      Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.cosh_sub_sinh]
    field_simp
    ring
  rw [e] at h3
  refine h3.congr_fun fun n => ?_
  have hu := h.ne
  have k1 := (dlmf_10_47_13 n hu).1
  rw [(dlmf_10_47_10 n (mul_ne_zero I_ne_zero hu)).1] at k1
  have hIn : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  rw [k1, sphI1_eq_sphJ]
  field_simp

/-! ### (iii) Plane waves -/

/-- **DLMF 10.60.7**, with `x = cos α`. -/
theorem hasSum_exp_legendre (z α : ℂ) : HasSum (fun n : ℕ => (2 * n + 1) * I ^ n * sphJ n z * (legendreC n).eval (Complex.cos α))
    (cexp (I * z * Complex.cos α)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero, zero_mul, Complex.exp_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [sphJ_nat_zero, ite_eq_left rfl, legendreC_zero, eval_one]; simp
    · rw [sphJ_nat_zero, ite_eq_right hn]; simp
  refine (dlmf_10_23_9 nonPole_half hz α).congr_fun fun n => ?_
  have hp : (1 / 2 * z) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hz))
  have hs := sphPre_mul hz (0 : ℤ)
  rw [Int.cast_zero, zero_add, zpow_zero, mul_one] at hs
  rw [(dlmf_10_47_3 n hz).1, gegC_half, Gamma_one_half_eq_sqrt, add_comm (n : ℂ) (1 / 2)]
  have e : sphPre z = ((√π : ℝ) : ℂ) / 2 / (1 / 2 * z) ^ (1 / 2 : ℂ) := by rw [eq_div_iff hp]; exact hs
  rw [e]
  ring

/-- **DLMF 10.60.7**. -/
theorem dlmf_10_60_7 (z α : ℂ) : HasSum (fun n : ℕ => (2 * n + 1) * I ^ n * sphJ n z * (legendreC n).eval (Complex.cos α))
    (cexp (I * z * Complex.cos α)) := hasSum_exp_legendre z α

/-- **DLMF 10.60.9**. -/
theorem dlmf_10_60_9 (z α : ℂ) : HasSum (fun n : ℕ => (-1) ^ n * (2 * n + 1) * sphI1 n z * (legendreC n).eval (Complex.cos α))
    (cexp (-(z * Complex.cos α))) := by
  have h := hasSum_exp_legendre (I * z) α
  rw [show I * (I * z) * Complex.cos α = -(z * Complex.cos α) by linear_combination (z * Complex.cos α) * I_sq] at h
  refine h.congr_fun fun n => ?_
  have hIn : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have h2 : (I : ℂ) ^ n * I ^ n = (-1) ^ n := by rw [← mul_pow, I_mul_I]
  rw [sphI1_eq_sphJ, ← h2]
  field_simp

/-- **DLMF 10.60.8**. -/
theorem dlmf_10_60_8 (z α : ℂ) : HasSum (fun n : ℕ => (2 * n + 1) * sphI1 n z * (legendreC n).eval (Complex.cos α))
    (cexp (z * Complex.cos α)) := by
  have h := dlmf_10_60_9 (-z) α
  rw [neg_mul, neg_neg] at h
  refine h.congr_fun fun n => ?_
  rw [(dlmf_10_47_16 n z).1]
  linear_combination (-((2 * n + 1) * sphI1 n z * (legendreC n).eval (Complex.cos α))) * neg_one_pow_sq n

/-! ### (iii) Sums of squares -/

/-- **DLMF 10.60.12**. -/
theorem dlmf_10_60_12 (z : ℂ) : HasSum (fun n : ℕ => (2 * n + 1) * sphJ n z ^ 2) 1 := by
  have h := hasSum_sphJ_add (u := z) (v := z) (w := 0) (α := 0) (by rw [Complex.cos_zero]; ring)
  rw [sphJ_nat_zero, ite_eq_left rfl, Complex.cos_zero] at h
  exact h.congr_fun fun n => by rw [(legendreC_eval_one n).1]; ring

/-- 10.60.13 in the form `𝗃_0(2z)`, for every `z`. -/
theorem hasSum_sphJ_sq_alt (z : ℂ) : HasSum (fun n : ℕ => (-1) ^ n * (2 * n + 1) * sphJ n z ^ 2) (sphJ 0 (2 * z)) := by
  have h := hasSum_sphJ_add (u := z) (v := z) (w := 2 * z) (α := π) (by rw [Complex.cos_pi]; ring)
  rw [Complex.cos_pi] at h
  exact h.congr_fun fun n => by rw [(legendreC_eval_one n).2]; ring

/-- **DLMF 10.60.13**, `z ≠ 0`. -/
theorem dlmf_10_60_13 {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ => (-1) ^ n * (2 * n + 1) * sphJ n z ^ 2) (Complex.sin (2 * z) / (2 * z)) := by
  have h := hasSum_sphJ_sq_alt z
  rwa [eq_div_of_mul_eq (mul_ne_zero two_ne_zero hz) ((mul_comm _ _).trans (mul_sphJ_zero _))] at h

/-- `∑z𝗃_n²(z) = ½Si(2z)`. -/
theorem hasSum_mul_sphJ_sq (z : ℂ) : HasSum (fun n : ℕ => z * sphJ n z ^ 2) (1 / 2 * SiF (2 * z)) := by
  have hc : ∀ w : ℂ, sphJ 0 w * Complex.cos w = sincC (2 * w) := fun w => by
    have h1 : Continuous fun w : ℂ => sphJ 0 w * Complex.cos w := (continuous_sphJ 0).mul Complex.continuous_cos
    refine eq_of_eq_off_zero h1 (continuous_sincC.comp (by fun_prop)) (fun w hw => ?_) w
    have h2 : (2 : ℂ) * w ≠ 0 := mul_ne_zero two_ne_zero hw
    simp only [Function.comp]
    rw [sincC_of_ne h2, eq_div_of_mul_eq hw ((mul_comm _ _).trans (mul_sphJ_zero w)), Complex.sin_two_mul]
    field_simp
  have hd0 : ∀ w : ℂ, HasDerivAt (fun w => w * sphJ 0 w ^ 2) (sincC (2 * w) - w * (sphJ 0 w * sphJ 1 w)) w := fun w => by
    refine ((hasDerivAt_id w).fun_mul ((hasDerivAt_sphJ_zero w).fun_pow 2)).congr_deriv ?_
    rw [← hc]
    have := mul_sphJ_one w
    simp only [id]; push_cast
    linear_combination (-sphJ 0 w) * this
  have hd : ∀ (n : ℕ) (w : ℂ), HasDerivAt (fun w => w * sphJ (n + 1) w ^ 2)
      (w * (sphJ n w * sphJ (n + 1) w) - w * (sphJ (n + 1) w * sphJ (n + 2) w)) w := fun n w => by
    obtain ⟨d, h1, h2, h3⟩ := exists_hasDerivAt_sphJ (n + 1) w
    have h4 := h3 n rfl
    refine ((hasDerivAt_id w).fun_mul (h1.fun_pow 2)).congr_deriv ?_
    simp only [id]; push_cast at h2 ⊢
    linear_combination sphJ (n + 1) w * h2 + sphJ (n + 1) w * h4
  have hsum : ∀ (N : ℕ) (w : ℂ), HasDerivAt (fun w => ∑ n ∈ Finset.range (N + 1), w * sphJ n w ^ 2)
      (sincC (2 * w) + -(w * (sphJ N w * sphJ (N + 1) w))) w := fun N w => by
    induction N with
    | zero => simpa [sub_eq_add_neg] using hd0 w
    | succ N ih =>
      have e : (fun w : ℂ => ∑ n ∈ Finset.range (N + 1 + 1), w * sphJ n w ^ 2) =
          fun w => ∑ n ∈ Finset.range (N + 1), w * sphJ n w ^ 2 + w * sphJ (N + 1) w ^ 2 := funext fun w => Finset.sum_range_succ _ _
      rw [e]
      exact (ih.fun_add (hd N w)).congr_deriv (by ring)
  have hF : ∀ w : ℂ, HasDerivAt (fun w => 1 / 2 * SiF (2 * w)) (sincC (2 * w)) w := fun w => by
    have h1 : HasDerivAt (fun w : ℂ => 2 * w) 2 w := by simpa using (hasDerivAt_id w).const_mul (2 : ℂ)
    exact (((hasDerivAt_SiF (2 * w)).comp w h1).const_mul (1 / 2)).congr_deriv (by ring)
  have hS := sphSmall_sphJ ‖z‖
  refine hasSum_of_telescope (R := ‖z‖) (r := fun N w => -(w * (sphJ N w * sphJ (N + 1) w))) (F := fun w => 1 / 2 * SiF (2 * w))
    (fun N => ?_) hsum hF ?_ ?_ le_rfl
  · simp only [zero_mul, Finset.sum_const_zero, mul_zero]
    rw [← Si_eq]; simp [Si]
  · exact (((hS.mul hS.shift).const_mul continuous_id.neg)).congr fun n w => by simp only [Pi.neg_apply, id]; ring
  · exact ((hS.mul hS).const_mul continuous_id).congr fun n w => by simp only [id]; ring

/-- **DLMF 10.60.11**, `z ≠ 0`. -/
theorem dlmf_10_60_11 {z : ℂ} (hz : z ≠ 0) : HasSum (fun n : ℕ => sphJ n z ^ 2) (Si (2 * z) / (2 * z)) := by
  have h := (hasSum_mul_sphJ_sq z).mul_left z⁻¹
  rw [Si_eq, show SiF (2 * z) / (2 * z) = z⁻¹ * (1 / 2 * SiF (2 * z)) by field_simp]
  exact h.congr_fun fun n => by rw [inv_mul_cancel_left₀ hz]

/-- **DLMF 10.60.14**. -/
theorem dlmf_10_60_14 (z : ℂ) : HasSum (fun n : ℕ => (2 * n + 1) * deriv (sphJ n) z ^ 2) (1 / 3) := by
  set R : ℝ := ‖z‖ + 2 with hR
  obtain ⟨C, K, hC, hK, hb⟩ := sphSmall_sphJ R
  obtain ⟨C', K', hC', hK', hb'⟩ := (sphGeom_two_mul_add_one R).mul_small (sphSmall_sphJ R)
  have hsum := (Real.summable_pow_div_factorial K').mul_left C'
  have hzU : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hU : ∀ w ∈ Metric.closedBall z 1, ‖w‖ ≤ R := fun w hw => by
    have h1 := norm_add_le (w - z) z
    rw [sub_add_cancel] at h1
    have := mem_closedBall_iff_norm.1 hw
    linarith
  have hadd : ∀ u v : ℂ, HasSum (fun n : ℕ => (2 * n + 1) * sphJ n v * sphJ n u) (sphJ 0 (u - v)) := fun u v => by
    have h := hasSum_sphJ_add (u := u) (v := v) (w := u - v) (α := 0) (by rw [Complex.cos_zero]; ring)
    rw [Complex.cos_zero] at h
    exact h.congr_fun fun n => by rw [(legendreC_eval_one n).1, mul_one]
  -- the derivative in `u`
  have h1 : ∀ v ∈ Metric.closedBall z 1, HasSum (fun n : ℕ => (2 * n + 1) * sphJ n v * deriv (sphJ n) z) (-sphJ 1 (z - v)) :=
    fun v hv => by
      have hle : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball z 1 → ‖(2 * n + 1) * sphJ n v * sphJ n w‖ ≤ C * Real.exp K * (C' * (K' ^ n / n !)) :=
        fun n w hw => by
          rw [show (2 * n + 1) * sphJ n v * sphJ n w = sphJ n v * ((2 * n + 1) * sphJ n w) by ring, norm_mul]
          have k1 : ‖sphJ n v‖ ≤ C * Real.exp K :=
            (hb n v (hU v hv)).trans (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp K hK n) hC)
          exact mul_le_mul k1 (hb' n w (hU w (Metric.ball_subset_closedBall hw))) (norm_nonneg _) (by positivity)
      have h2 := Complex.hasSum_deriv_of_summable_norm (hsum.mul_left (C * Real.exp K))
        (fun n => ((sphJ_entire n).const_mul ((2 * n + 1) * sphJ n v)).differentiableOn) Metric.isOpen_ball hle hzU
      have e : (fun w => ∑' n : ℕ, (2 * (n : ℂ) + 1) * sphJ n v * sphJ n w) = fun w => sphJ 0 (w - v) :=
        funext fun w => (hadd w v).tsum_eq
      have hd : HasDerivAt (fun w => sphJ 0 (w - v)) (-sphJ 1 (z - v)) z := by
        simpa using (hasDerivAt_sphJ_zero (z - v)).comp_sub_const z v
      rw [e, hd.deriv] at h2
      refine h2.congr_fun fun n => ?_
      exact ((sphJ_entire n z).hasDerivAt.const_mul ((2 * n + 1) * sphJ n v)).deriv.symm
  -- the bound of the derivatives
  have hbd : ∀ n : ℕ, ‖(2 * n + 1) * deriv (sphJ n) z‖ ≤ C' * (K' ^ n / n !) := fun n => by
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun w => (2 * n + 1) * sphJ n w) (c := z) (R := 1)
      (C := C' * (K' ^ n / n !)) one_pos ((sphJ_entire n).const_mul _).diffContOnCl
      fun w hw => hb' n w (hU w (Metric.sphere_subset_closedBall hw))
    rwa [((sphJ_entire n z).hasDerivAt.const_mul (2 * n + 1 : ℂ)).deriv, div_one] at h2
  -- the derivative in `v`
  have h3 := Complex.hasSum_deriv_of_summable_norm (F := fun (n : ℕ) (v : ℂ) => (2 * n + 1) * sphJ n v * deriv (sphJ n) z)
    (U := Metric.ball z 1) (hsum.mul_left (C * Real.exp K))
    (fun n => (((sphJ_entire n).const_mul (2 * n + 1 : ℂ)).mul_const _).differentiableOn) Metric.isOpen_ball
    (fun n v hv => by
      rw [show (2 * n + 1) * sphJ n v * deriv (sphJ n) z = sphJ n v * ((2 * n + 1) * deriv (sphJ n) z) by ring, norm_mul]
      have k1 : ‖sphJ n v‖ ≤ C * Real.exp K :=
        (hb n v (hU v (Metric.ball_subset_closedBall hv))).trans (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp K hK n) hC)
      exact mul_le_mul k1 (hbd n) (norm_nonneg _) (by positivity)) hzU
  have e : (fun v => ∑' n : ℕ, (2 * (n : ℂ) + 1) * sphJ n v * deriv (sphJ n) z) =ᶠ[𝓝 z] fun v => -sphJ 1 (z - v) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun v hv => (h1 v (Metric.ball_subset_closedBall hv)).tsum_eq
  have hd : HasDerivAt (fun v => -sphJ 1 (z - v)) (1 / 3) z := by
    have k1 := hasDerivAt_sphJ_succ 0 (z - z)
    have k2 := (k1.comp z ((hasDerivAt_id z).const_sub z)).fun_neg
    refine k2.congr_deriv ?_
    rw [sub_self, sphJ_nat_zero, sphJ_nat_zero, ite_eq_left rfl, ite_eq_right (by norm_num)]; norm_num
  rw [e.deriv_eq, hd.deriv] at h3
  refine h3.congr_fun fun n => ?_
  rw [(((sphJ_entire n z).hasDerivAt.const_mul (2 * n + 1 : ℂ)).mul_const _).deriv]; ring

end Azurite.DLMF
