/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Derivs

@[expose] public section

/-!
# DLMF §10.17(iii): error bounds for real argument and order

Watson (1944, §7.3, §7.32): with `a = ν − ½`, Taylor's theorem with integral remainder for
`F(y) = (1 + iy)^a` (`binomial_taylor`) gives, for `ℓ ≥ a`, a remainder bounded by the first
omitted term (`norm_binomial_rem_le`); integrating against `s^a e^{−xs}` (the Laplace representation
of §10.17(i)) bounds the remainders of 10.17.5–10.17.6. For 10.17.3–10.17.4, the functions
`P(ν, x)`, `Q(ν, x)` (`hankP`, `hankQQ`; `J = (2/(πx))^{1/2}(P cos ω − Q sin ω)`) are the real and
imaginary parts; the sign of the remainder of the even (odd) part follows from Watson's kernel
`σ ∫₀^Y (Y − t)^q (−ℑ(1 + it)^{−σ}) dt ≥ 0` for `σ ≥ −1` (`kernel_nonneg`).
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Taylor's theorem for `(1 + iy)^a` -/

/-- `D_k(a) = a(a−1)⋯(a−k+1) = (−1)^k (−a)_k`. -/
noncomputable def descC (a : ℂ) (k : ℕ) : ℂ := (-1) ^ k * (ascPochhammer ℂ k).eval (-a)

theorem descC_succ (a : ℂ) (k : ℕ) : descC a (k + 1) = descC a k * (a - k) := by
  simp only [descC, ascPochhammer_succ_eval, pow_succ]; ring

theorem descC_eq_choose (a : ℂ) (k : ℕ) : descC a k = k ! * Ring.choose a k := by
  rw [descC, factorial_mul_choose_eq]

theorem hasDerivAt_one_add_I_cpow (c : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (1 + I * y) ^ c) (c * (1 + I * y) ^ (c - 1) * I) y := by
  have hs : (1 + I * (y : ℂ)) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simp
  have h1 : HasDerivAt (fun w : ℂ => 1 + I * w) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).const_mul I).const_add 1
  have h2 := ((hasDerivAt_id (1 + I * (y : ℂ))).cpow_const (c := c) hs).comp (y : ℂ) h1
  simpa using h2.comp_ofReal

theorem iteratedDeriv_one_add_I_cpow (a : ℂ) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => (1 + I * y) ^ a) =
      fun y : ℝ => descC a k * I ^ k * (1 + I * y) ^ (a - k) := by
  induction k with
  | zero => funext y; simp [descC]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    rw [((hasDerivAt_one_add_I_cpow (a - k) y).const_mul (descC a k * I ^ k)).deriv, descC_succ]
    push_cast; ring_nf

theorem contDiff_one_add_I_cpow (a : ℂ) (n : ℕ) :
    ContDiff ℝ n (fun y : ℝ => (1 + I * y) ^ a) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => by
    rw [iteratedDeriv_one_add_I_cpow]
    exact fun y => ((hasDerivAt_one_add_I_cpow (a - m) y).const_mul _).differentiableAt

/-- **Taylor with integral remainder**:
`(1 + iY)^a − ∑_{k≤n} \binom{a}{k}(iY)^k = D_{n+1}(a) i^{n+1}/n! ∫₀^Y (Y − t)^n (1 + it)^{a−n−1} dt`. -/
theorem binomial_taylor (a : ℂ) (n : ℕ) (Y : ℝ) :
    (1 + I * Y) ^ a - ∑ k ∈ Finset.range (n + 1), Ring.choose a k * (I * Y) ^ k =
      descC a (n + 1) * I ^ (n + 1) / n ! *
        ∫ t in (0 : ℝ)..Y, ((Y - t) ^ n : ℝ) * (1 + I * t) ^ (a - (n + 1 : ℕ)) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · simp [Finset.sum_range_succ']
  have hU : UniqueDiffOn ℝ (uIcc (0 : ℝ) Y) := uniqueDiffOn_uIcc hY.symm
  have hcd := contDiff_one_add_I_cpow a (n + 1)
  have h := taylor_integral_remainder (f := fun y : ℝ => (1 + I * y) ^ a) (x₀ := 0) (x := Y)
    (n := n) hcd.contDiffOn
  have hw : ∀ k t, t ∈ uIcc (0 : ℝ) Y → iteratedDerivWithin k (fun y : ℝ => (1 + I * y) ^ a)
      (uIcc 0 Y) t = descC a k * I ^ k * (1 + I * t) ^ (a - k) := fun k t ht => by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((contDiff_one_add_I_cpow a k).contDiffAt) ht,
      iteratedDeriv_one_add_I_cpow]
  rw [taylor_within_apply] at h
  rw [Finset.sum_congr rfl (fun k _ => by rw [hw k 0 left_mem_uIcc])] at h
  rw [intervalIntegral.integral_congr (fun t ht => by
    show ((Y - t) ^ n / n ! : ℝ) • iteratedDerivWithin (n + 1) (fun y : ℝ => (1 + I * y) ^ a)
      (uIcc 0 Y) t = _
    rw [hw (n + 1) t ht])] at h
  have hsum : ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * (Y - 0) ^ k) •
      (descC a k * I ^ k * (1 + I * ((0 : ℝ) : ℂ)) ^ (a - k)) =
      ∑ k ∈ Finset.range (n + 1), Ring.choose a k * (I * Y) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [descC_eq_choose]
    simp only [ofReal_zero, mul_zero, add_zero, one_cpow, mul_one, sub_zero, Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [hsum] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Complex.real_smul]
  push_cast
  ring


theorem norm_one_add_I_cpow_le_one {c : ℂ} (hc : c.im = 0) (hcr : c.re ≤ 0) (t : ℝ) :
    ‖(1 + I * t) ^ c‖ ≤ 1 := by
  have h0 : (1 + I * (t : ℂ)) ≠ 0 := by
    intro h; have := congrArg re h; simp at this
  rw [norm_cpow_of_ne_zero h0, hc, mul_zero, Real.exp_zero, div_one]
  have h1 : 1 ≤ ‖(1 + I * (t : ℂ))‖ := by
    have := Complex.abs_re_le_norm (1 + I * (t : ℂ)); simp at this ⊢; linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hcr

/-- The binomial remainder after `n + 1` terms is at most the first omitted term when `a ≤ n + 1`
(`a` real). -/
theorem norm_binomial_rem_le {a : ℂ} (ha : a.im = 0) {n : ℕ} (hn : a.re ≤ n + 1) {Y : ℝ}
    (hY : 0 ≤ Y) :
    ‖(1 + I * Y) ^ a - ∑ k ∈ Finset.range (n + 1), Ring.choose a k * (I * Y) ^ k‖ ≤
      ‖Ring.choose a (n + 1)‖ * Y ^ (n + 1) := by
  rw [binomial_taylor]
  have hb : ∀ t ∈ Ioc (0 : ℝ) Y, ‖((Y - t) ^ n : ℝ) * (1 + I * t) ^ (a - (n + 1 : ℕ))‖ ≤ (Y - t) ^ n := by
    intro t ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
    refine mul_le_of_le_one_right (pow_nonneg (by linarith [ht.2]) _) ?_
    exact norm_one_add_I_cpow_le_one (by simp [ha]) (by simp; linarith) t
  have hint := intervalIntegral.norm_integral_le_of_norm_le hY (Eventually.of_forall hb)
    ((by fun_prop : Continuous fun t : ℝ => (Y - t) ^ n).intervalIntegrable (μ := volume) 0 Y)
  have hval : ∫ t in (0 : ℝ)..Y, (Y - t) ^ n = Y ^ (n + 1) / (n + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ n)]; simp [integral_pow]
  rw [hval] at hint
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_I, one_pow, mul_one, descC_eq_choose,
    norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  calc ((n + 1) * n ! : ℝ) * ‖Ring.choose a (n + 1)‖ / n ! *
        ‖∫ t in (0 : ℝ)..Y, ((Y - t) ^ n : ℝ) * (1 + I * t) ^ (a - (n + 1 : ℕ))‖
      ≤ ((n + 1) * n ! : ℝ) * ‖Ring.choose a (n + 1)‖ / n ! * (Y ^ (n + 1) / (n + 1)) := by
        gcongr
    _ = ‖Ring.choose a (n + 1)‖ * Y ^ (n + 1) := by field_simp


/-! ### The Laplace form of the normalized Hankel functions -/

theorem hankNorm1_eq_lap {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    hankNorm1 ν z = z ^ (ν + 1 / 2) * hankLapK 1 ν 0 z / Gamma (ν + 1 / 2) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  have hG := Gamma_half_ne_zero hν
  have hexp : cexp (-(I * hankelOmega ν z)) * cexp (-(I * (ν * π / 2 + π / 4))) * cexp (I * z) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, hankelOmega]; ring_nf; exact Complex.exp_zero
  have hc := sqrt_pi_half_mul_sqrt_two_div_pi
  have hp := cpow_half_mul_cpow hz0 ν
  rw [hankNorm1, (hankel_eq_lap hν hz).1, hankW, hankCp]
  push_cast
  rw [eq_div_iff hG]
  set G := Gamma (ν + 1 / 2)
  set Rb := z ^ (ν + 1 / 2)
  set E1 := cexp (-(I * hankelOmega ν z))
  set E2 := cexp (-(I * (ν * π / 2 + π / 4)))
  set E3 := cexp (I * z)
  set A := ((√(π / 2) : ℝ) : ℂ)
  set B := ((√(2 / π) : ℝ) : ℂ)
  field_simp
  linear_combination (hankLapK 1 ν 0 z * z ^ (1 / 2 : ℂ) * z ^ ν * A * B) * hexp +
    (hankLapK 1 ν 0 z * z ^ (1 / 2 : ℂ) * z ^ ν) * hc + (hankLapK 1 ν 0 z) * hp

theorem cpow_mul_natpow {s : ℝ} (hs : 0 < s) (a : ℂ) (k : ℕ) :
    (s : ℂ) ^ a * (s : ℂ) ^ k = (s : ℂ) ^ (a + k) := by
  rw [cpow_add _ _ (ofReal_ne_zero.2 hs.ne'), cpow_natCast]

/-- The truncated sum as a Laplace integral. -/
theorem sum_eq_lap {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) (ℓ : ℕ) :
    ∑ k ∈ Finset.range ℓ, I ^ k * hankelA ν k * z ^ (-(k : ℤ)) =
      z ^ (ν + 1 / 2) / Gamma (ν + 1 / 2) * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (ν - 1 / 2) *
        (∑ k ∈ Finset.range ℓ, Ring.choose (ν - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k) *
          cexp (-z * s) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  have hG := Gamma_half_ne_zero hν
  have hb : ∀ k : ℕ, 0 < (ν + 1 / 2 + k).re := fun k => by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, natCast_re]; norm_num
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hint : ∀ k : ℕ, IntegrableOn (fun s : ℝ => (s : ℂ) ^ (ν - 1 / 2) *
      (Ring.choose (ν - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k) * cexp (-z * s)) (Ioi 0) := fun k => by
    have : IntegrableOn (fun s : ℝ => Ring.choose (ν - 1 / 2) k * (I / 2) ^ k *
        ((s : ℂ) ^ (ν + 1 / 2 + k - 1) * cexp (-(z * s)))) (Ioi (0 : ℝ)) :=
      (integrableOn_cpow_mul_cexp_neg (hb k) hz).const_mul (Ring.choose (ν - 1 / 2) k * (I / 2) ^ k)
    refine IntegrableOn.congr_fun this (fun s hs => ?_) measurableSet_Ioi
    have hs' : (0 : ℝ) < s := hs
    rw [show ν + 1 / 2 + (k : ℂ) - 1 = (ν - 1 / 2) + k by ring, ← cpow_mul_natpow hs']
    push_cast; ring
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => hint k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hval : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (ν - 1 / 2) *
      (Ring.choose (ν - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k) * cexp (-z * s) =
      Ring.choose (ν - 1 / 2) k * (I / 2) ^ k * (z ^ (-(ν + 1 / 2 + k)) * Gamma (ν + 1 / 2 + k)) := by
    rw [← one_div_cpow_of_re_pos hz, ← integral_cpow_mul_cexp_neg_complex (hb k) hz,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    rw [show ν + 1 / 2 + (k : ℂ) - 1 = (ν - 1 / 2) + k by ring, ← cpow_mul_natpow hs']
    push_cast; ring
  rw [hval]
  have hcoef := gamma_mul_hankCoef hν 1 k
  rw [hankCoef] at hcoef
  push_cast at hcoef
  simp only [one_mul] at hcoef
  have hzz : z ^ (ν + 1 / 2) * z ^ (-(ν + 1 / 2 + k)) = z ^ (-(k : ℤ)) := by
    rw [← cpow_add _ _ hz0, ← cpow_intCast]; push_cast; ring_nf
  rw [← hcoef, ← hzz]
  field_simp


/-! ### 10.17.5–10.17.6 for real `ν > −½` and `x > 0` -/

theorem norm_Gamma_ofReal_pos {t : ℝ} (ht : 0 < t) : ‖Gamma (t : ℂ)‖ = Real.Gamma t := by
  rw [Complex.Gamma_ofReal, norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos ht).le]

/-- The remainder of the normalized `H⁽¹⁾` as a Laplace integral (real `ν > −½`, `x > 0`). -/
theorem hankNorm1_sub_sum_eq {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) (ℓ : ℕ) :
    hankNorm1 ν x - ∑ k ∈ Finset.range ℓ, I ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ)) =
      (x : ℂ) ^ ((ν : ℂ) + 1 / 2) / Gamma ((ν : ℂ) + 1 / 2) * ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ ((ν : ℂ) - 1 / 2) * ((1 + I * ((s / 2 : ℝ) : ℂ)) ^ ((ν : ℂ) - 1 / 2) -
          ∑ k ∈ Finset.range ℓ, Ring.choose ((ν : ℂ) - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k) *
            cexp (-(x : ℂ) * s) := by
  have hνc : -1 / 2 < ((ν : ℂ)).re := by simpa using hν
  have hxc : 0 < ((x : ℂ)).re := by simpa using hx
  have iL := integrableOn_hankLapK (σ := 1) (by norm_num) hνc 0 hxc
  have iS : IntegrableOn (fun s : ℝ => (s : ℂ) ^ ((ν : ℂ) - 1 / 2) *
      (∑ k ∈ Finset.range ℓ, Ring.choose ((ν : ℂ) - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k) *
        cexp (-(x : ℂ) * s)) (Ioi 0) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine integrable_finsetSum _ fun k _ => ?_
    have hbk : 0 < ((ν : ℂ) + 1 / 2 + k).re := by
      simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, natCast_re, ofReal_re]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have : IntegrableOn (fun s : ℝ => Ring.choose ((ν : ℂ) - 1 / 2) k * (I / 2) ^ k *
        ((s : ℂ) ^ ((ν : ℂ) + 1 / 2 + k - 1) * cexp (-((x : ℂ) * s)))) (Ioi (0 : ℝ)) :=
      (integrableOn_cpow_mul_cexp_neg hbk hxc).const_mul _
    refine IntegrableOn.congr_fun this (fun s hs => ?_) measurableSet_Ioi
    have hs' : (0 : ℝ) < s := hs
    rw [show (ν : ℂ) + 1 / 2 + (k : ℂ) - 1 = ((ν : ℂ) - 1 / 2) + k by ring, ← cpow_mul_natpow hs']
    push_cast; ring
  rw [hankNorm1_eq_lap hνc hxc, sum_eq_lap hνc hxc, hankLapK,
    show ∀ X A G B : ℂ, X * A / G - X / G * B = X / G * (A - B) from fun _ _ _ _ => by ring,
    ← integral_sub iL iS]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [hankF, pow_zero, one_mul]
  push_cast
  ring_nf


/-- `Γ(ν+½+ℓ) |\binom{ν−½}{ℓ}| 2^{−ℓ} / Γ(ν+½) = |a_ℓ(ν)|`. -/
theorem gamma_choose_norm {ν : ℝ} (hν : -1 / 2 < ν) (ℓ : ℕ) :
    Real.Gamma (ν + 1 / 2 + ℓ) * ‖Ring.choose ((ν : ℂ) - 1 / 2) ℓ‖ * (1 / 2) ^ ℓ / Real.Gamma (ν + 1 / 2) =
      ‖hankelA ν ℓ‖ := by
  have hνc : -1 / 2 < ((ν : ℂ)).re := by simpa using hν
  have h := congrArg norm (gamma_mul_hankCoef hνc 1 ℓ)
  rw [hankCoef] at h
  simp only [ofReal_one, one_mul, norm_div, norm_mul, norm_pow, norm_I, one_pow] at h
  rw [show (ν : ℂ) + 1 / 2 + ℓ = ((ν + 1 / 2 + ℓ : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    norm_Gamma_ofReal_pos (by have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith),
    norm_Gamma_ofReal_pos (by linarith)] at h
  rw [← h]; norm_num; ring

/-- **DLMF §10.17(iii)** (10.17.5): for real `ν > −½`, `x > 0` and `ℓ ≥ max(ν − ½, 1)`,
the remainder of `√(πx/2) e^{−iω} H⁽¹⁾_ν(x)` after `ℓ` terms is at most `|a_ℓ(ν)|/x^ℓ`. -/
theorem hankelH1_real_bound {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : ν - 1 / 2 ≤ n + 1) :
    ‖hankNorm1 ν x - ∑ k ∈ Finset.range (n + 1), I ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ))‖ ≤
      ‖hankelA ν (n + 1)‖ * x ^ (-((n + 1 : ℕ) : ℝ)) := by
  rw [hankNorm1_sub_sum_eq hν hx]
  set c := ‖Ring.choose ((ν : ℂ) - 1 / 2) (n + 1)‖
  set β : ℝ := ν + 1 / 2 + (n + 1 : ℕ)
  have hβ : 0 < β := by simp only [β]; push_cast; linarith
  have hb : ∀ s : ℝ, 0 < s → ‖(s : ℂ) ^ ((ν : ℂ) - 1 / 2) * ((1 + I * ((s / 2 : ℝ) : ℂ)) ^ ((ν : ℂ) - 1 / 2) -
      ∑ k ∈ Finset.range (n + 1), Ring.choose ((ν : ℂ) - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k) *
        cexp (-(x : ℂ) * s)‖ ≤ c * (1 / 2) ^ (n + 1) * (s ^ (β - 1) * Real.exp (-(x * s))) := by
    intro s hs
    have hrem := norm_binomial_rem_le (a := (ν : ℂ) - 1 / 2) (by simp) (n := n)
      (by simp; linarith) (Y := s / 2) (by positivity)
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs]
    have he : ‖cexp (-(x : ℂ) * s)‖ = Real.exp (-(x * s)) := by rw [Complex.norm_exp]; simp
    rw [he]
    have hpow : s ^ (((ν : ℂ) - 1 / 2).re) * (s / 2) ^ (n + 1) = (1 / 2) ^ (n + 1) * s ^ (β - 1) := by
      simp only [β, sub_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat]
      rw [div_pow, show ν + 2⁻¹ + ((n + 1 : ℕ) : ℝ) - 1 = (ν - 2⁻¹) + ((n + 1 : ℕ) : ℝ) by ring,
        Real.rpow_add hs, Real.rpow_natCast]
      simp only [inv_pow]; ring
    calc s ^ (((ν : ℂ) - 1 / 2).re) * ‖(1 + I * ((s / 2 : ℝ) : ℂ)) ^ ((ν : ℂ) - 1 / 2) -
          ∑ k ∈ Finset.range (n + 1), Ring.choose ((ν : ℂ) - 1 / 2) k * (I * ((s / 2 : ℝ) : ℂ)) ^ k‖ *
          Real.exp (-(x * s))
        ≤ s ^ (((ν : ℂ) - 1 / 2).re) * (c * (s / 2) ^ (n + 1)) * Real.exp (-(x * s)) := by gcongr
      _ = c * (s ^ (((ν : ℂ) - 1 / 2).re) * (s / 2) ^ (n + 1)) * Real.exp (-(x * s)) := by ring
      _ = c * (1 / 2) ^ (n + 1) * (s ^ (β - 1) * Real.exp (-(x * s))) := by rw [hpow]; ring
  have hint := (integrableOn_rpow_mul_exp_neg' hβ hx).const_mul (c * (1 / 2) ^ (n + 1))
  have hI := norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi hb)
  rw [integral_const_mul, integral_rpow_mul_exp_neg_eq hβ hx] at hI
  rw [norm_mul, norm_div, show (x : ℂ) ^ ((ν : ℂ) + 1 / 2) = ((x ^ (ν + 1 / 2) : ℝ) : ℂ) by
      rw [ofReal_cpow hx.le]; push_cast; ring_nf,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_Gamma_ofReal_pos (by linarith),
    norm_real, Real.norm_of_nonneg (by positivity)]
  have hG := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < ν + 1 / 2)
  calc x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2) * ‖_‖
      ≤ x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2) *
          (c * (1 / 2) ^ (n + 1) * (Real.Gamma β * x ^ (-β))) := by gcongr
    _ = (Real.Gamma β * c * (1 / 2) ^ (n + 1) / Real.Gamma (ν + 1 / 2)) *
          (x ^ (ν + 1 / 2) * x ^ (-β)) := by ring
    _ = _ := by
      rw [gamma_choose_norm hν, ← Real.rpow_add hx]
      congr 2; simp only [β]; ring


open ComplexConjugate in
theorem conj_hankelA (ν : ℝ) (k : ℕ) : conj (hankelA ν k) = hankelA ν k := by
  simp [hankelA, map_prod, map_ofNat]

open ComplexConjugate in
theorem hankNorm2_eq_conj (ν : ℝ) {x : ℝ} (hx : 0 < x) : hankNorm2 ν x = conj (hankNorm1 ν x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have harg : (x : ℂ).arg ≠ π := by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne
  have h := hankelH1_conj_general (ν : ℂ) harg hx0
  rw [conj_ofReal, conj_ofReal] at h
  have hH2 : hankelH2 ν x = conj (hankelH1 ν x) := by rw [h, conj_conj]
  have hw : conj (cexp (-(I * hankelOmega ν x))) = cexp (I * hankelOmega ν x) := by
    rw [← Complex.exp_conj]; congr 1
    simp [hankelOmega, map_sub, map_mul, map_div₀, conj_ofReal, map_ofNat]
  have hp : conj ((x : ℂ) ^ (1 / 2 : ℂ)) = (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hx.le, conj_ofReal]
  rw [hankNorm2, hankNorm1, hH2, map_mul, map_mul, map_mul, conj_ofReal, hp, hw]

open ComplexConjugate in
/-- **DLMF §10.17(iii)** (10.17.6): the same bound for `√(πx/2) e^{iω} H⁽²⁾_ν(x)`. -/
theorem hankelH2_real_bound {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : ν - 1 / 2 ≤ n + 1) :
    ‖hankNorm2 ν x - ∑ k ∈ Finset.range (n + 1), (-I) ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ))‖ ≤
      ‖hankelA ν (n + 1)‖ * x ^ (-((n + 1 : ℕ) : ℝ)) := by
  have h := hankelH1_real_bound hν hx hn
  rw [hankNorm2_eq_conj ν hx]
  have : conj (hankNorm1 ν x) - ∑ k ∈ Finset.range (n + 1), (-I) ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ)) =
      conj (hankNorm1 ν x - ∑ k ∈ Finset.range (n + 1), I ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ))) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, map_pow, conj_I, conj_hankelA, map_zpow₀, conj_ofReal]
  rw [this, Complex.norm_conj]
  exact h


/-! ### Watson's kernel -/

/-- `∫₀^Y (Y − t)^q sin(ct) dt ≥ 0` for `c, Y ≥ 0` (one integration by parts against
`1 − cos(ct) ≥ 0`). -/
theorem integral_pow_mul_sin_nonneg (q : ℕ) {c Y : ℝ} (hc : 0 ≤ c) (hY : 0 ≤ Y) :
    0 ≤ ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * Real.sin (c * t) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Y)
    (u := fun t => (Y - t) ^ q) (u' := fun t => -(q * (Y - t) ^ (q - 1)))
    (v := fun t => 1 - Real.cos (c * t)) (v' := fun t => c * Real.sin (c * t))
    (fun t _ => (((hasDerivAt_id t).const_sub Y).pow q).congr_deriv (by simp))
    (fun t _ => ((((hasDerivAt_id t).const_mul c).cos).const_sub 1).congr_deriv (by simp; ring))
    ((by fun_prop : Continuous fun t : ℝ => -(q * (Y - t) ^ (q - 1))).intervalIntegrable
      (μ := volume) 0 Y)
    ((by fun_prop : Continuous fun t : ℝ => c * Real.sin (c * t)).intervalIntegrable
      (μ := volume) 0 Y)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..Y, (q * (Y - t) ^ (q - 1)) * (1 - Real.cos (c * t)) :=
    intervalIntegral.integral_nonneg hY fun t ht => by
      have := Real.cos_le_one (c * t)
      have : 0 ≤ Y - t := by linarith [ht.2]
      have : 0 ≤ 1 - Real.cos (c * t) := by linarith
      positivity
  have h3 : ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * (c * Real.sin (c * t)) =
      c * ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * Real.sin (c * t) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  have h4 : 0 ≤ (Y - Y) ^ q * (1 - Real.cos (c * Y)) := by
    have := Real.cos_le_one (c * Y)
    rcases q with _ | q
    · simp; linarith
    · simp
  have h5 : (∫ t in (0 : ℝ)..Y, -(q * (Y - t) ^ (q - 1)) * (1 - Real.cos (c * t))) =
      -∫ t in (0 : ℝ)..Y, (q * (Y - t) ^ (q - 1)) * (1 - Real.cos (c * t)) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
  rw [h3, h5] at hibp
  simp only [mul_zero, Real.cos_zero, sub_self] at hibp
  simp only [sub_self] at h4
  have : 0 ≤ c * ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * Real.sin (c * t) := by rw [hibp]; linarith
  exact (mul_nonneg_iff_of_pos_left hc).1 this


/-- `−ℑ (1 + it)^{−σ}`. -/
noncomputable def kernFun (σ t : ℝ) : ℝ := -((1 + I * t) ^ (-(σ : ℂ))).im

theorem one_add_I_mul_ne_zero (t : ℝ) : (1 + I * (t : ℂ)) ≠ 0 := by
  intro h; have := congrArg re h; simp at this

/-- For `−1 ≤ σ ≤ 0`, `t ≥ 0`: `σ · (−ℑ(1 + it)^{−σ}) ≥ 0` (the phase `−σ ph(1+it)` lies in `[0, π/2]`). -/
theorem kernFun_small {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ σ * kernFun σ t := by
  have hA : 0 ≤ arg (1 + I * (t : ℂ)) := arg_nonneg_iff.2 (by simpa using ht)
  have hB : arg (1 + I * (t : ℂ)) ≤ π / 2 := (abs_le.1 (abs_arg_le_pi_div_two_iff.2 (by simp))).2
  rw [kernFun, cpow_def_of_ne_zero (one_add_I_mul_ne_zero t), Complex.exp_im]
  have him : (Complex.log (1 + I * t) * -(σ : ℂ)).im = arg (1 + I * (t : ℂ)) * -σ := by
    simp [log_im]
  rw [him]
  have hs : 0 ≤ Real.sin (arg (1 + I * (t : ℂ)) * -σ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hA (by linarith)) (by nlinarith [Real.pi_pos])
  have := Real.exp_pos (Complex.log (1 + I * (t : ℂ)) * -(σ : ℂ)).re
  nlinarith [mul_nonneg this.le hs]

/-- For `σ > 0`: `Γ(σ) (−ℑ(1 + it)^{−σ}) = ∫₀^∞ λ^{σ−1} e^{−λ} sin(λt) dλ`. -/
theorem gamma_mul_kernFun {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.Gamma σ * kernFun σ t =
      ∫ l in Ioi (0 : ℝ), l ^ (σ - 1) * Real.exp (-l) * Real.sin (l * t) := by
  have hz : 0 < (1 + I * (t : ℂ)).re := by simp
  have hσc : 0 < (σ : ℂ).re := by simpa using hσ
  have h := integral_cpow_mul_cexp_neg_complex hσc hz
  rw [one_div_cpow_of_re_pos hz] at h
  have hint := integrableOn_cpow_mul_cexp_neg (z := 1 + I * (t : ℂ)) hσc hz
  have him : ∫ l in Ioi (0 : ℝ), ((l : ℂ) ^ ((σ : ℂ) - 1) * cexp (-((1 + I * (t : ℂ)) * l))).im =
      Real.Gamma σ * ((1 + I * (t : ℂ)) ^ (-(σ : ℂ))).im := by
    have := integral_im hint
    simp only [RCLike.im_to_complex] at this
    rw [this, h, Complex.Gamma_ofReal, mul_comm, im_ofReal_mul]
  rw [kernFun, mul_neg, ← him, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have hl' : (0 : ℝ) < l := hl
  rw [show (l : ℂ) ^ ((σ : ℂ) - 1) = ((l ^ (σ - 1) : ℝ) : ℂ) by
      rw [ofReal_cpow hl'.le]; push_cast; rfl,
    show -((1 + I * (t : ℂ)) * l) = ((-l : ℝ) : ℂ) + ((-(l * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, im_ofReal_mul, ← ofReal_exp, im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg]
  ring


/-- **Watson's kernel inequality**: `σ ∫₀^Y (Y − t)^q (−ℑ(1 + it)^{−σ}) dt ≥ 0` for `σ ≥ −1`. -/
theorem kernel_nonneg {σ : ℝ} (hσ : -1 ≤ σ) (q : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ σ * ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * kernFun σ t := by
  rcases le_or_gt σ 0 with h0 | h0
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg hY fun t ht => ?_
    have := kernFun_small hσ h0 ht.1
    have hp : 0 ≤ (Y - t) ^ q := pow_nonneg (by linarith [ht.2]) _
    nlinarith [mul_nonneg hp this]
  · refine mul_nonneg h0.le ?_
    have hG := Real.Gamma_pos_of_pos h0
    set F : ℝ → ℝ → ℝ := fun t l => (Y - t) ^ q * (l ^ (σ - 1) * Real.exp (-l) * Real.sin (l * t))
    have hk : ∀ t, kernFun σ t = (Real.Gamma σ)⁻¹ *
        ∫ l in Ioi (0 : ℝ), l ^ (σ - 1) * Real.exp (-l) * Real.sin (l * t) := fun t => by
      rw [← gamma_mul_kernFun h0, ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]
    have hw := integrableOn_rpow_mul_exp_neg' h0 one_pos
    simp only [one_mul] at hw
    have hFint : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi 0))) := by
      have hb : Integrable (fun p : ℝ × ℝ => Y ^ q * (p.2 ^ (σ - 1) * Real.exp (-p.2)))
          ((volume.restrict (Ioc 0 Y)).prod (volume.restrict (Ioi 0))) := by
        have := (integrable_const (Y ^ q) (μ := volume.restrict (Ioc (0 : ℝ) Y))).mul_prod
          (μ := volume.restrict (Ioc (0 : ℝ) Y)) hw
        simpa using this
      refine hb.mono' ?_ ?_
      · exact (Measurable.aestronglyMeasurable (by
          simp only [F, Function.uncurry_def]; fun_prop))
      · rw [Measure.prod_restrict]
        refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioi) fun p hp => ?_
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        have h3' : (0 : ℝ) < p.2 := h3
        simp only [F, Function.uncurry_def, Real.norm_eq_abs]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h3'.le _),
          abs_of_nonneg (Real.exp_pos _).le, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - p.1)]
        have hs := Real.abs_sin_le_one (p.2 * p.1)
        have hyq : (Y - p.1) ^ q ≤ Y ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
        have hpos : 0 ≤ p.2 ^ (σ - 1) * Real.exp (-p.2) := by positivity
        calc (Y - p.1) ^ q * (p.2 ^ (σ - 1) * Real.exp (-p.2) * |Real.sin (p.2 * p.1)|)
            ≤ Y ^ q * (p.2 ^ (σ - 1) * Real.exp (-p.2) * 1) := by gcongr
          _ = _ := by ring
    have hswap := integral_integral_swap hFint
    have hL : ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * kernFun σ t =
        (Real.Gamma σ)⁻¹ * ∫ t in Ioc (0 : ℝ) Y, ∫ l in Ioi (0 : ℝ), F t l := by
      rw [intervalIntegral.integral_of_le hY, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [hk, mul_left_comm, ← integral_const_mul]
    rw [hL, hswap]
    refine mul_nonneg (inv_nonneg.2 hG.le) (setIntegral_nonneg measurableSet_Ioi fun l hl => ?_)
    have hl' : (0 : ℝ) < l := hl
    have : ∫ t in Ioc (0 : ℝ) Y, F t l = l ^ (σ - 1) * Real.exp (-l) *
        ∫ t in (0 : ℝ)..Y, (Y - t) ^ q * Real.sin (l * t) := by
      rw [intervalIntegral.integral_of_le hY, ← integral_const_mul]
      congr 1; ext t; simp only [F]; ring
    rw [this]
    exact mul_nonneg (by positivity) (integral_pow_mul_sin_nonneg q hl'.le hY)


/-! ### Real binomial coefficients -/

/-- `α(α−1)⋯(α−k+1)` for real `α`. -/
noncomputable def descR (α : ℝ) (k : ℕ) : ℝ := (-1) ^ k * (ascPochhammer ℝ k).eval (-α)

theorem descC_ofReal (α : ℝ) (k : ℕ) : descC (α : ℂ) k = (descR α k : ℂ) := by
  rw [descC, descR, show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, ascPochhammer_eval_ofReal]
  push_cast; ring

theorem choose_ofReal (α : ℝ) (k : ℕ) : Ring.choose (α : ℂ) k = ((descR α k / k ! : ℝ) : ℂ) := by
  have h := descC_eq_choose (α : ℂ) k
  rw [descC_ofReal] at h
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast; rw [h]; field_simp

theorem descR_succ (α : ℝ) (k : ℕ) : descR α (k + 1) = descR α k * (α - k) := by
  simp only [descR, ascPochhammer_succ_eval, pow_succ]; ring

theorem im_intervalIntegral_ofReal_mul (Y : ℝ) (g : ℝ → ℝ) (f : ℝ → ℂ) (hg : Continuous g)
    (hf : ContinuousOn f (uIcc 0 Y)) :
    (∫ t in (0 : ℝ)..Y, (g t : ℂ) * f t).im = ∫ t in (0 : ℝ)..Y, g t * (f t).im := by
  have hi : IntervalIntegrable (fun t => (g t : ℂ) * f t) volume 0 Y :=
    ((continuous_ofReal.comp hg).continuousOn.mul hf).intervalIntegrable
  rw [show (∫ t in (0 : ℝ)..Y, (g t : ℂ) * f t).im = imCLM (∫ t in (0 : ℝ)..Y, (g t : ℂ) * f t)
    from rfl, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
  congr 1; ext t; simp

theorem continuousOn_one_add_I_cpow (c : ℂ) (Y : ℝ) :
    ContinuousOn (fun t : ℝ => (1 + I * t) ^ c) (uIcc 0 Y) := fun t _ =>
  (hasDerivAt_one_add_I_cpow c t).continuousAt.continuousWithinAt


/-- The binomial remainder after `ℓ` terms. -/
noncomputable def binRem (α : ℝ) (ℓ : ℕ) (Y : ℝ) : ℂ :=
  (1 + I * Y) ^ (α : ℂ) - ∑ k ∈ Finset.range ℓ, Ring.choose (α : ℂ) k * (I * Y) ^ k

/-- Even part: `ℜ R_{2p}(Y)` has the sign of, and is at most, the first omitted term
`(−1)^p \binom{α}{2p} Y^{2p}` (`α ≤ 2p`, `p = m + 1`). -/
theorem binRem_even {α : ℝ} {m : ℕ} (hα : α ≤ 2 * m + 2) {Y : ℝ} (hY : 0 ≤ Y) :
    |(binRem α (2 * m + 2) Y).re| ≤ |(-1) ^ (m + 1) * (descR α (2 * m + 2) / (2 * m + 2) !) * Y ^ (2 * m + 2)| ∧
      0 ≤ (binRem α (2 * m + 2) Y).re * ((-1) ^ (m + 1) * (descR α (2 * m + 2) / (2 * m + 2) !) *
        Y ^ (2 * m + 2)) := by
  constructor
  · refine (Complex.abs_re_le_norm _).trans ?_
    have h := norm_binomial_rem_le (a := (α : ℂ)) (by simp) (n := 2 * m + 1) (by simp; linarith) hY
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, choose_ofReal, norm_real, Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hY _)]
  · -- `ℜ R_{2m+2} = ℜ R_{2m+1}` and Taylor's formula for `R_{2m+1}`
    set σ : ℝ := 2 * m + 1 - α
    have hσ : -1 ≤ σ := by simp only [σ]; linarith
    have hre : (binRem α (2 * m + 2) Y).re = (binRem α (2 * m + 1) Y).re := by
      have e1 : ((-1 : ℂ) ^ m).im = 0 := by
        rw [show (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
      have e2 : ((Y : ℂ) ^ (2 * m + 1)).im = 0 := by rw [← ofReal_pow, ofReal_im]
      rw [binRem, binRem, Finset.sum_range_succ, sub_add_eq_sub_sub,
        sub_re, choose_ofReal, mul_pow, I_pow_odd]
      simp [e1, e2]
    have ht := binomial_taylor (α : ℂ) (2 * m) Y
    rw [hre, binRem, ht, descC_ofReal, I_pow_odd]
    set K := ∫ t in (0 : ℝ)..Y, (Y - t) ^ (2 * m) * kernFun σ t
    have hJ : (∫ t in (0 : ℝ)..Y, (((Y - t) ^ (2 * m) : ℝ) : ℂ) * (1 + I * t) ^ ((α : ℂ) - (2 * m + 1 : ℕ))).im
        = -K := by
      rw [im_intervalIntegral_ofReal_mul Y (fun t => (Y - t) ^ (2 * m)) _ (by fun_prop)
        (continuousOn_one_add_I_cpow _ Y), ← intervalIntegral.integral_neg]
      congr 1; ext t
      simp only [kernFun]
      rw [show (α : ℂ) - ((2 * m + 1 : ℕ) : ℂ) = -((σ : ℝ) : ℂ) by simp only [σ]; push_cast; ring]
      ring
    have hK := kernel_nonneg hσ (2 * m) hY
    set J := ∫ t in (0 : ℝ)..Y, (((Y - t) ^ (2 * m) : ℝ) : ℂ) * (1 + I * t) ^ ((α : ℂ) - (2 * m + 1 : ℕ))
    set d := descR α (2 * m + 1)
    have hre2 : ((d : ℂ) * (((-1 : ℝ) ^ m : ℝ) * I) / ((2 * m) ! : ℂ) * J).re =
        d * (-1) ^ m / (2 * m) ! * K := by
      rw [show (d : ℂ) * (((-1 : ℝ) ^ m : ℝ) * I) / ((2 * m) ! : ℂ) * J =
        ((d * (-1) ^ m / (2 * m) ! : ℝ) : ℂ) * (I * J) by push_cast; ring, re_ofReal_mul, I_mul_re, hJ]
      ring
    rw [hre2, show 2 * m + 2 = (2 * m + 1) + 1 by ring, descR_succ]
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hσdef : α - ((2 * m + 1 : ℕ) : ℝ) = -σ := by simp only [σ]; push_cast; ring
    rw [hσdef]
    have hf1 : (0 : ℝ) < (2 * m) ! := by exact_mod_cast (2 * m).factorial_pos
    have hf2 : (0 : ℝ) < (2 * m + 1 + 1) ! := by exact_mod_cast (2 * m + 1 + 1).factorial_pos
    have : d * (-1) ^ m / (2 * m) ! * K * ((-1) ^ (m + 1) * (descR α (2 * m + 1) * -σ /
        (2 * m + 1 + 1) !) * Y ^ (2 * m + 1 + 1)) = d ^ 2 * ((-1 : ℝ) ^ m) ^ 2 * Y ^ (2 * m + 1 + 1) /
          ((2 * m) ! * (2 * m + 1 + 1) !) * (σ * K) := by
      rw [pow_succ]
      field_simp
      ring
    rw [this, hsq]
    positivity


/-- Odd part: `ℑ R_{2p+1}(Y)` has the sign of, and is at most, the first omitted term
`(−1)^p \binom{α}{2p+1} Y^{2p+1}` (`α ≤ 2p + 1`, `p = m + 1`). -/
theorem binRem_odd {α : ℝ} {m : ℕ} (hα : α ≤ 2 * m + 3) {Y : ℝ} (hY : 0 ≤ Y) :
    |(binRem α (2 * m + 3) Y).im| ≤ |(-1) ^ (m + 1) * (descR α (2 * m + 3) / (2 * m + 3) !) * Y ^ (2 * m + 3)| ∧
      0 ≤ (binRem α (2 * m + 3) Y).im * ((-1) ^ (m + 1) * (descR α (2 * m + 3) / (2 * m + 3) !) *
        Y ^ (2 * m + 3)) := by
  constructor
  · refine (Complex.abs_im_le_norm _).trans ?_
    have h := norm_binomial_rem_le (a := (α : ℂ)) (by simp) (n := 2 * m + 2) (by simp; linarith) hY
    rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring, choose_ofReal, norm_real, Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hY _)]
  · set σ : ℝ := 2 * m + 2 - α
    have hσ : -1 ≤ σ := by simp only [σ]; linarith
    have him : (binRem α (2 * m + 3) Y).im = (binRem α (2 * m + 2) Y).im := by
      have e1 : ((-1 : ℂ) ^ (m + 1)).im = 0 := by
        rw [show (-1 : ℂ) ^ (m + 1) = (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
      have e2 : ((Y : ℂ) ^ (2 * (m + 1))).im = 0 := by rw [← ofReal_pow, ofReal_im]
      rw [binRem, binRem, show 2 * m + 3 = (2 * m + 2) + 1 by ring, Finset.sum_range_succ,
        sub_add_eq_sub_sub, sub_im, choose_ofReal, mul_pow, show 2 * m + 2 = 2 * (m + 1) by ring,
        I_pow_even]
      simp [e1, e2]
    have ht := binomial_taylor (α : ℂ) (2 * m + 1) Y
    rw [him, binRem, ht, descC_ofReal, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, I_pow_even]
    set K := ∫ t in (0 : ℝ)..Y, (Y - t) ^ (2 * m + 1) * kernFun σ t
    have hJ : (∫ t in (0 : ℝ)..Y, (((Y - t) ^ (2 * m + 1) : ℝ) : ℂ) *
        (1 + I * t) ^ ((α : ℂ) - (2 * (m + 1) : ℕ))).im = -K := by
      rw [im_intervalIntegral_ofReal_mul Y (fun t => (Y - t) ^ (2 * m + 1)) _ (by fun_prop)
        (continuousOn_one_add_I_cpow _ Y), ← intervalIntegral.integral_neg]
      congr 1; ext t
      simp only [kernFun]
      rw [show (α : ℂ) - ((2 * (m + 1) : ℕ) : ℂ) = -((σ : ℝ) : ℂ) by simp only [σ]; push_cast; ring]
      ring
    have hK := kernel_nonneg hσ (2 * m + 1) hY
    set J := ∫ t in (0 : ℝ)..Y, (((Y - t) ^ (2 * m + 1) : ℝ) : ℂ) *
      (1 + I * t) ^ ((α : ℂ) - (2 * (m + 1) : ℕ))
    set d := descR α (2 * (m + 1))
    have him2 : ((d : ℂ) * (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) / ((2 * m + 1) ! : ℂ) * J).im =
        -(d * (-1) ^ (m + 1) / (2 * m + 1) ! * K) := by
      rw [show (d : ℂ) * (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) / ((2 * m + 1) ! : ℂ) * J =
        ((d * (-1) ^ (m + 1) / (2 * m + 1) ! : ℝ) : ℂ) * J by push_cast; ring, im_ofReal_mul, hJ]
      ring
    rw [him2, show 2 * m + 3 = 2 * (m + 1) + 1 by ring, descR_succ]
    have hsq : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hσdef : α - ((2 * (m + 1) : ℕ) : ℝ) = -σ := by simp only [σ]; push_cast; ring
    rw [hσdef]
    have hf1 : (0 : ℝ) < (2 * m + 1) ! := by exact_mod_cast (2 * m + 1).factorial_pos
    have hf2 : (0 : ℝ) < (2 * (m + 1) + 1) ! := by exact_mod_cast (2 * (m + 1) + 1).factorial_pos
    have : -(d * (-1) ^ (m + 1) / (2 * m + 1) ! * K) * ((-1) ^ (m + 1) * (descR α (2 * (m + 1)) * -σ /
        (2 * (m + 1) + 1) !) * Y ^ (2 * (m + 1) + 1)) = d ^ 2 * ((-1 : ℝ) ^ (m + 1)) ^ 2 *
          Y ^ (2 * (m + 1) + 1) / ((2 * m + 1) ! * (2 * (m + 1) + 1) !) * (σ * K) := by
      field_simp
      ring
    rw [this, hsq]
    positivity


/-! ### Averaging -/

/-- If `|r| ≤ |κ g|` and `r κ g ≥ 0` pointwise (`g ≥ 0`), then `∫ w r = θ κ ∫ w g` with `0 ≤ θ ≤ 1`. -/
theorem exists_theta_avg {w r g : ℝ → ℝ} {κ : ℝ} (hg : ∀ s, 0 < s → 0 ≤ g s)
    (hw : ∀ s, 0 < s → 0 ≤ w s) (h1 : ∀ s, 0 < s → |r s| ≤ |κ * g s|)
    (h2 : ∀ s, 0 < s → 0 ≤ r s * (κ * g s))
    (iR : IntegrableOn (fun s => w s * r s) (Ioi 0)) (iG : IntegrableOn (fun s => w s * g s) (Ioi 0)) :
    ∃ θ ∈ Icc (0 : ℝ) 1, ∫ s in Ioi (0 : ℝ), w s * r s = θ * (κ * ∫ s in Ioi (0 : ℝ), w s * g s) := by
  set A := ∫ s in Ioi (0 : ℝ), w s * r s
  set B := ∫ s in Ioi (0 : ℝ), w s * g s
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (hw s hs) (hg s hs)
  have hA : |A| ≤ |κ| * B := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on iR.abs (iG.const_mul _)
      measurableSet_Ioi fun s hs => ?_)
    rw [abs_mul, abs_of_nonneg (hw s hs)]
    have := h1 s hs
    rw [abs_mul, abs_of_nonneg (hg s hs)] at this
    nlinarith [hw s hs]
  have hκA : 0 ≤ κ * A := by
    rw [← integral_const_mul]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    have hw' := hw s hs
    rcases (hg s hs).eq_or_lt with h0 | h0
    · have := h1 s hs
      rw [← h0, mul_zero, abs_zero] at this
      have : r s = 0 := abs_nonpos_iff.1 this
      rw [this]; simp
    · have := h2 s hs
      have hrk : 0 ≤ κ * r s := by nlinarith
      nlinarith
  by_cases hκB : κ * B = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have : |A| ≤ 0 := by
      have : |κ| * B = |κ * B| := by rw [abs_mul, abs_of_nonneg hB]
      rw [this, hκB, abs_zero] at hA; exact hA
    rw [abs_nonpos_iff.1 this]; ring
  · refine ⟨A / (κ * B), ⟨?_, ?_⟩, (div_mul_cancel₀ A hκB).symm⟩
    · have hκ : κ ≠ 0 := fun h => hκB (by rw [h, zero_mul])
      have hBp : 0 < B := lt_of_le_of_ne hB fun h => hκB (by rw [← h, mul_zero])
      rw [show A / (κ * B) = (κ * A) / (κ ^ 2 * B) by field_simp]
      positivity
    · calc A / (κ * B) ≤ |A / (κ * B)| := le_abs_self _
        _ = |A| / |κ * B| := abs_div _ _
        _ ≤ 1 := (div_le_one (abs_pos.2 hκB)).2 (by rw [abs_mul, abs_of_nonneg hB]; exact hA)


/-! ### Watson's `P(ν, x)`, `Q(ν, x)` -/

/-- `P(ν, z) = (N₁ + N₂)/2` with `N_{1,2} = √(πz/2) e^{∓iω} H^{(1,2)}_ν(z)`. -/
noncomputable def hankP (ν z : ℂ) : ℂ := (hankNorm1 ν z + hankNorm2 ν z) / 2

/-- `Q(ν, z) = (N₁ − N₂)/(2i)`. -/
noncomputable def hankQQ (ν z : ℂ) : ℂ := (hankNorm1 ν z - hankNorm2 ν z) / (2 * I)

/-- Watson §7.3 (1): `J_ν(z) = (2/(πz))^{1/2} (P cos ω − Q sin ω)`. -/
theorem besselJ_eq_PQ (ν z : ℂ) :
    ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ν z =
      Complex.cos (hankelOmega ν z) * hankP ν z - Complex.sin (hankelOmega ν z) * hankQQ ν z := by
  have h1 := exp_mul_hankNorm1 ν z
  have h2 := exp_mul_hankNorm2 ν z
  have he : cexp (I * hankelOmega ν z) * cexp (-(I * hankelOmega ν z)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [cos_omega_eq, sin_omega_eq, hankP, hankQQ]
  have hJ : besselJ ν z = (hankelH1 ν z + hankelH2 ν z) / 2 := by rw [hankelH1_add_hankelH2]; ring
  rw [hJ, show ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * ((hankelH1 ν z + hankelH2 ν z) / 2) =
    (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH1 ν z +
      ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH2 ν z) / 2 by ring, ← h1, ← h2,
    div_mul_div_comm, div_mul_div_comm, show (2 * I) * (2 * I) = -4 by ring_nf; rw [I_sq]; ring]
  ring

/-- Watson §7.3 (2): `Y_ν(z) = (2/(πz))^{1/2} (P sin ω + Q cos ω)`. -/
theorem besselY_eq_PQ (ν z : ℂ) :
    ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselY ν z =
      Complex.sin (hankelOmega ν z) * hankP ν z + Complex.cos (hankelOmega ν z) * hankQQ ν z := by
  have h1 := exp_mul_hankNorm1 ν z
  have h2 := exp_mul_hankNorm2 ν z
  rw [cos_omega_eq, sin_omega_eq, hankP, hankQQ]
  have hY : besselY ν z = (hankelH1 ν z - hankelH2 ν z) / (2 * I) := by
    simp only [hankelH1, hankelH2]; field_simp; ring
  rw [hY, show ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * ((hankelH1 ν z - hankelH2 ν z) / (2 * I)) =
    (((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH1 ν z -
      ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * hankelH2 ν z) / (2 * I) by ring, ← h1, ← h2]
  field_simp
  ring


open ComplexConjugate in
theorem hankP_eq_re (ν : ℝ) {x : ℝ} (hx : 0 < x) : hankP ν x = ((hankNorm1 ν x).re : ℂ) := by
  rw [hankP, hankNorm2_eq_conj ν hx, Complex.add_conj]; push_cast; ring

open ComplexConjugate in
theorem hankQQ_eq_im (ν : ℝ) {x : ℝ} (hx : 0 < x) : hankQQ ν x = ((hankNorm1 ν x).im : ℂ) := by
  rw [hankQQ, hankNorm2_eq_conj ν hx, Complex.sub_conj]; push_cast; field_simp

open ComplexConjugate in
theorem evenSum_im (ν x : ℝ) (N : ℕ) : (evenSum (hankelA ν) N x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp [evenSum, map_sum, conj_hankelA, map_div₀]

open ComplexConjugate in
theorem oddSum_im (ν x : ℝ) (N : ℕ) : (oddSum (hankelA ν) N x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp [oddSum, map_sum, conj_hankelA, map_div₀]

/-- `a_k(ν) = \binom{ν−½}{k} Γ(ν+½+k)/(2^k Γ(ν+½))` (real `ν > −½`). -/
theorem hankelA_eq_real {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) :
    hankelA ν k = ((descR (ν - 1 / 2) k / k ! * Real.Gamma (ν + 1 / 2 + k) /
      (2 ^ k * Real.Gamma (ν + 1 / 2)) : ℝ) : ℂ) := by
  have hνc : -1 / 2 < ((ν : ℂ)).re := by simpa using hν
  have h := gamma_mul_hankCoef hνc 1 k
  rw [hankCoef, show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring, choose_ofReal,
    show (ν : ℂ) + 1 / 2 + k = ((ν + 1 / 2 + k : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  have hIk : (I : ℂ) ^ k ≠ 0 := pow_ne_zero _ I_ne_zero
  have hG : (Real.Gamma (ν + 1 / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith)).ne'
  push_cast at h ⊢
  rw [div_pow, mul_pow] at h
  simp only [one_mul, one_pow] at h
  field_simp at h ⊢
  linear_combination (-1 : ℂ) * h


/-! ### Real Laplace form of the remainder -/

/-- The weight `s^{ν−½} e^{−xs}`. -/
noncomputable def hankWt (ν x s : ℝ) : ℝ := s ^ (ν - 1 / 2) * Real.exp (-(x * s))

theorem measurable_binRem (α : ℝ) (ℓ : ℕ) : Measurable (binRem α ℓ) := by
  unfold binRem; fun_prop

theorem integrableOn_hankWt_pow {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun s => hankWt ν x s * (s / 2) ^ n) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := ν - 1 / 2 + n) (p := 1) (b := x)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) one_pos hx).const_mul ((2 : ℝ) ^ n)⁻¹
  refine IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
  have hs' : (0 : ℝ) < s := hs
  simp only [hankWt, Real.rpow_one, Real.rpow_add hs', Real.rpow_natCast, div_pow, neg_mul]
  field_simp

theorem integrableOn_hankWt_binRem {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : ν - 1 / 2 ≤ n + 1) :
    IntegrableOn (fun s => (hankWt ν x s : ℂ) * binRem (ν - 1 / 2) (n + 1) (s / 2)) (Ioi 0) := by
  refine ((integrableOn_hankWt_pow hν hx (n + 1)).const_mul
    ‖Ring.choose (((ν - 1 / 2 : ℝ) : ℂ)) (n + 1)‖).mono' ?_ ?_
  · exact ((continuous_ofReal.measurable.comp (by unfold hankWt; fun_prop)).mul
      ((measurable_binRem _ _).comp (by fun_prop))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    have hw : 0 ≤ hankWt ν x s := by unfold hankWt; positivity
    have hb := norm_binomial_rem_le (a := ((ν - 1 / 2 : ℝ) : ℂ)) (by simp) (n := n) (by simpa using hn)
      (Y := s / 2) (by positivity)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    calc hankWt ν x s * ‖binRem (ν - 1 / 2) (n + 1) (s / 2)‖
        ≤ hankWt ν x s * (‖Ring.choose (((ν - 1 / 2 : ℝ) : ℂ)) (n + 1)‖ * (s / 2) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hb hw
      _ = _ := by ring

/-- `N₁(ν, x) − ∑_{k<ℓ} i^k a_k x^{−k} = (x^{ν+½}/Γ(ν+½)) ∫₀^∞ s^{ν−½} e^{−xs} R_ℓ(s/2) ds`. -/
theorem hankNorm1_sub_sum_real {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) (ℓ : ℕ) :
    hankNorm1 ν x - ∑ k ∈ Finset.range ℓ, I ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ)) =
      ((x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2) : ℝ) : ℂ) *
        ∫ s in Ioi (0 : ℝ), (hankWt ν x s : ℂ) * binRem (ν - 1 / 2) ℓ (s / 2) := by
  rw [hankNorm1_sub_sum_eq hν hx ℓ]
  congr 1
  · rw [ofReal_div, ofReal_cpow hx.le, ← Complex.Gamma_ofReal]; push_cast; rfl
  · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) ≤ s := le_of_lt hs
    simp only [hankWt, binRem, ofReal_mul, ofReal_cpow hs', ofReal_exp]
    push_cast
    simp only [neg_mul]
    ring

/-- The first neglected term: `(x^{ν+½}/Γ(ν+½)) \binom{ν−½}{n} ∫ s^{ν−½} e^{−xs} (s/2)^n ds = a_n x^{−n}`. -/
theorem first_term_eq {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2) * (descR (ν - 1 / 2) n / n !) *
      ∫ s in Ioi (0 : ℝ), hankWt ν x s * (s / 2) ^ n : ℝ) : ℂ) = hankelA ν n / (x : ℂ) ^ n := by
  have hb : 0 < ν + 1 / 2 + n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hint : ∫ s in Ioi (0 : ℝ), hankWt ν x s * (s / 2) ^ n =
      ((2 : ℝ) ^ n)⁻¹ * ((1 / x) ^ (ν + 1 / 2 + n) * Real.Gamma (ν + 1 / 2 + n)) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hb hx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    simp only [hankWt, show ν + 1 / 2 + n - 1 = (ν - 1 / 2) + n by ring, Real.rpow_add hs',
      Real.rpow_natCast, div_pow]
    field_simp
  rw [hint, hankelA_eq_real hν, ← ofReal_pow, ← ofReal_div]
  congr 1
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)
  have hxb : 0 < x ^ (ν + 1 / 2) := Real.rpow_pos_of_pos hx _
  rw [Real.div_rpow zero_le_one hx.le, Real.one_rpow, Real.rpow_add hx (ν + 1 / 2) n,
    Real.rpow_natCast]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  field_simp


/-! ### §10.17(iii) -/

/-- **DLMF §10.17(iii)**, the sum `∑_{k<ℓ} (−1)^k a_{2k}(ν) x^{−2k}` in (10.17.3)–(10.17.4):
for real `ν > −½` (DLMF: `ν ≥ 0`), `x > 0` and `ℓ ≥ max(½ν − ¼, 1)`, the remainder
`P(ν, x) − ∑` is `θ` times the first neglected term `(−1)^ℓ a_{2ℓ}(ν) x^{−2ℓ}` with `0 ≤ θ ≤ 1`:
at most that term in absolute value and of the same sign (Watson §7.32). -/
theorem dlmf_10_17_iii_even {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hνℓ : ν / 2 - 1 / 4 ≤ ℓ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, hankP ν x - evenSum (hankelA ν) ℓ x =
      θ * ((-1) ^ ℓ * hankelA ν (2 * ℓ) / (x : ℂ) ^ (2 * ℓ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hα : ν - 1 / 2 ≤ 2 * m + 2 := by push_cast at hνℓ; linarith
  set C : ℝ := x ^ (ν + 1 / 2) / Real.Gamma (ν + 1 / 2)
  set κ : ℝ := (-1) ^ (m + 1) * (descR (ν - 1 / 2) (2 * m + 2) / (2 * m + 2) !)
  -- the complex remainder
  have hSum := split_sum_zpow 1 (by norm_num) (hankelA ν) x (m + 1)
  simp only [one_mul] at hSum
  have hrem := hankNorm1_sub_sum_real hν hx (2 * (m + 1))
  rw [hSum] at hrem
  have iB := integrableOn_hankWt_binRem hν hx (n := 2 * m + 1) (by push_cast; linarith)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at iB
  have hre : (∫ s in Ioi (0 : ℝ), (hankWt ν x s : ℂ) * binRem (ν - 1 / 2) (2 * (m + 1)) (s / 2)).re =
      ∫ s in Ioi (0 : ℝ), hankWt ν x s * (binRem (ν - 1 / 2) (2 * (m + 1)) (s / 2)).re := by
    have h := integral_re iB
    simp only [RCLike.re_to_complex, re_ofReal_mul] at h
    exact h.symm
  have iR : IntegrableOn (fun s => hankWt ν x s * (binRem (ν - 1 / 2) (2 * (m + 1)) (s / 2)).re) (Ioi 0) := by
    have := iB.re
    simp only [RCLike.re_to_complex, re_ofReal_mul] at this
    exact this
  -- the averaging argument
  obtain ⟨θ, hθ, hθeq⟩ := exists_theta_avg (w := hankWt ν x)
    (r := fun s => (binRem (ν - 1 / 2) (2 * (m + 1)) (s / 2)).re) (g := fun s => (s / 2) ^ (2 * m + 2))
    (κ := κ) (fun s hs => by positivity) (fun s hs => by unfold hankWt; positivity)
    (fun s hs => (binRem_even hα (by positivity : (0 : ℝ) ≤ s / 2)).1)
    (fun s hs => (binRem_even hα (by positivity : (0 : ℝ) ≤ s / 2)).2) iR
    (integrableOn_hankWt_pow hν hx _)
  refine ⟨θ, hθ, ?_⟩
  have hft := first_term_eq hν hx (2 * m + 2)
  have hP : hankP ν x - evenSum (hankelA ν) (m + 1) x =
      ((hankNorm1 ν x - (evenSum (hankelA ν) (m + 1) x + I * oddSum (hankelA ν) (m + 1) x)).re : ℂ) := by
    apply Complex.ext
    · simp [hankP_eq_re ν hx, oddSum_im]
    · simp [hankP_eq_re ν hx, evenSum_im]
  rw [hP, hrem, re_ofReal_mul, hre, hθeq, show 2 * (m + 1) = 2 * m + 2 by ring,
    show ((-1) ^ (m + 1) * hankelA ν (2 * m + 2) / (x : ℂ) ^ (2 * m + 2)) =
      (-1) ^ (m + 1) * (hankelA ν (2 * m + 2) / (x : ℂ) ^ (2 * m + 2)) by ring, ← hft]
  simp only [κ]
  push_cast
  ring


/-- **DLMF §10.17(iii)**, the sum `∑_{k<ℓ} (−1)^k a_{2k+1}(ν) x^{−2k−1}` in (10.17.3)–(10.17.4):
for real `ν > −½` (DLMF: `ν ≥ 0`), `x > 0` and `ℓ ≥ max(½ν − ¾, 1)`, the remainder
`Q(ν, x) − ∑` is `θ` times the first neglected term `(−1)^ℓ a_{2ℓ+1}(ν) x^{−2ℓ−1}`, `0 ≤ θ ≤ 1`. -/
theorem dlmf_10_17_iii_odd {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hνℓ : ν / 2 - 3 / 4 ≤ ℓ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, hankQQ ν x - oddSum (hankelA ν) ℓ x =
      θ * ((-1) ^ ℓ * hankelA ν (2 * ℓ + 1) / (x : ℂ) ^ (2 * ℓ + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hα : ν - 1 / 2 ≤ 2 * m + 3 := by push_cast at hνℓ; linarith
  set κ : ℝ := (-1) ^ (m + 1) * (descR (ν - 1 / 2) (2 * m + 3) / (2 * m + 3) !)
  have hSum := split_sum_zpow 1 (by norm_num) (hankelA ν) x (m + 1)
  simp only [one_mul] at hSum
  have hrem := hankNorm1_sub_sum_real hν hx (2 * (m + 1) + 1)
  rw [Finset.sum_range_succ, hSum] at hrem
  obtain ⟨r, hr⟩ : ∃ r : ℝ, I ^ (2 * (m + 1)) * hankelA ν (2 * (m + 1)) *
      (x : ℂ) ^ (-((2 * (m + 1) : ℕ) : ℤ)) = r :=
    ⟨_, by rw [I_pow_even, hankelA_eq_real hν, ← ofReal_zpow, ← ofReal_mul, ← ofReal_mul]⟩
  have iB := integrableOn_hankWt_binRem hν hx (n := 2 * m + 2) (by push_cast; linarith)
  rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring] at iB
  have him : (∫ s in Ioi (0 : ℝ), (hankWt ν x s : ℂ) * binRem (ν - 1 / 2) (2 * (m + 1) + 1) (s / 2)).im =
      ∫ s in Ioi (0 : ℝ), hankWt ν x s * (binRem (ν - 1 / 2) (2 * (m + 1) + 1) (s / 2)).im := by
    have h := integral_im iB
    simp only [RCLike.im_to_complex, im_ofReal_mul] at h
    exact h.symm
  have iR : IntegrableOn (fun s => hankWt ν x s * (binRem (ν - 1 / 2) (2 * (m + 1) + 1) (s / 2)).im)
      (Ioi 0) := by
    have := iB.im
    simp only [RCLike.im_to_complex, im_ofReal_mul] at this
    exact this
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at iR him
  obtain ⟨θ, hθ, hθeq⟩ := exists_theta_avg (w := hankWt ν x)
    (r := fun s => (binRem (ν - 1 / 2) (2 * m + 3) (s / 2)).im) (g := fun s => (s / 2) ^ (2 * m + 3))
    (κ := κ) (fun s hs => by positivity) (fun s hs => by unfold hankWt; positivity)
    (fun s hs => (binRem_odd hα (by positivity : (0 : ℝ) ≤ s / 2)).1)
    (fun s hs => (binRem_odd hα (by positivity : (0 : ℝ) ≤ s / 2)).2) iR
    (integrableOn_hankWt_pow hν hx _)
  refine ⟨θ, hθ, ?_⟩
  have hft := first_term_eq hν hx (2 * m + 3)
  have hQ : hankQQ ν x - oddSum (hankelA ν) (m + 1) x =
      ((hankNorm1 ν x - (evenSum (hankelA ν) (m + 1) x + I * oddSum (hankelA ν) (m + 1) x +
        I ^ (2 * (m + 1)) * hankelA ν (2 * (m + 1)) * (x : ℂ) ^ (-((2 * (m + 1) : ℕ) : ℤ)))).im : ℂ) := by
    rw [hr]
    apply Complex.ext
    · simp only [sub_re, ofReal_re, sub_im, add_im, mul_im, I_re, I_im, ofReal_im, evenSum_im,
        oddSum_im, hankQQ_eq_im ν hx]
      ring
    · simp [hankQQ_eq_im ν hx, oddSum_im]
  rw [hQ, hrem, im_ofReal_mul, show 2 * (m + 1) + 1 = 2 * m + 3 by ring, him, hθeq,
    show ((-1) ^ (m + 1) * hankelA ν (2 * m + 3) / (x : ℂ) ^ (2 * m + 3)) =
      (-1) ^ (m + 1) * (hankelA ν (2 * m + 3) / (x : ℂ) ^ (2 * m + 3)) by ring, ← hft]
  simp only [κ]
  push_cast
  ring

end Azurite.DLMF
