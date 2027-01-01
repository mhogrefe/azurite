/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Frac
public import Azurite.Texts.DLMF.Chapter10.Section25Def
public import Azurite.Texts.DLMF.Chapter5.Section9
public import Azurite.Texts.DLMF.Chapter8.Section7
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

/-!
# DLMF §10.22(iv): Gaussian integrals

Termwise integration of the series of `J_ν(bt)` against `t^{s−1}e^{−qt²}` (`hasSum_integral_gauss`,
`ℜ(s + ν) > 0`, `ℜq > 0`; the resulting series is entire in `b`). **10.22.51** is the exponential
series; **10.22.54** uses Kummer's transformation `e^{−x}𝐌(c − a, c, x) = 𝐌(a, c, −x)`
(Chu–Vandermonde), with `𝐌` = `kummerMReg` from 13.2.3; **10.22.52** uses
`e^{−x}I_κ(x) = (½x)^κ ∑ (−2x)ⁿ (κ + ½)_n/(n! Γ(κ + 1)(2κ + 1)_n)` (a telescoping recurrence).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The termwise integral -/

/-- `∑ |c_k(ν)| Γ(σ + k) R^k < ∞`. -/
theorem summable_norm_besselC_mul_Gamma (ν : ℂ) {σ : ℝ} (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ => ‖besselC ν k‖ * Real.Gamma (σ + k) * R ^ k := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop ⌈2 * (σ + 1) * R + ‖ν‖⌉₊] with k hk
  have hk' : 2 * (σ + 1) * R + ‖ν‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hΓ : 0 < Real.Gamma (σ + k) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ' : Real.Gamma (σ + (k + 1 : ℕ)) = (σ + k) * Real.Gamma (σ + k) := by
    rw [← Real.Gamma_add_one (by linarith)]; congr 1; push_cast; ring
  have hrec : ((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖ * ‖besselC ν (k + 1)‖ = ‖besselC ν k‖ := by
    have := congrArg norm (besselC_rec ν k)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast] at this
    push_cast at this ⊢; exact this
  have hn : (k : ℝ) + 1 - ‖ν‖ ≤ ‖ν + (k + 1 : ℕ)‖ := by
    have := norm_sub_norm_le (((k + 1 : ℕ) : ℂ)) (-ν)
    rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm (((k + 1 : ℕ) : ℂ))] at this
    push_cast at this ⊢; exact this
  have hc := norm_nonneg (besselC ν (k + 1))
  rw [Real.norm_of_nonneg (by rw [hΓ']; positivity), Real.norm_of_nonneg (by positivity), hΓ',
    ← hrec, pow_succ]
  have key : (σ + k) * R ≤ 1 / 2 * (((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖) := by
    have h1 : σ + k ≤ (σ + 1) * (k + 1) := by nlinarith
    have h2 : 2 * (σ + 1) * R ≤ ‖ν + (k + 1 : ℕ)‖ := by linarith
    have h3 : (σ + k) * R ≤ (σ + 1) * (k + 1) * R := mul_le_mul_of_nonneg_right h1 hR
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ k + 1)]
  have h4 : 0 ≤ ‖besselC ν (k + 1)‖ * Real.Gamma (σ + k) * R ^ k := by positivity
  calc _ = (‖besselC ν (k + 1)‖ * Real.Gamma (σ + k) * R ^ k) * ((σ + k) * R) := by ring
    _ ≤ (‖besselC ν (k + 1)‖ * Real.Gamma (σ + k) * R ^ k) *
          (1 / 2 * (((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖)) := mul_le_mul_of_nonneg_left key h4
    _ = _ := by ring

/-- `∫₀^∞ t^{w−1}e^{−qt²}dt = ½Γ(½w)q^{−w/2}`. -/
theorem integral_cpow_mul_cexp_neg_sq {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * cexp (-(q * (t : ℂ) ^ 2)) =
      1 / 2 * Gamma (w / 2) * q ^ (-(w / 2)) := by
  have h := dlmf_5_9_1 hw (μ := 2) two_pos hq
  rw [cpow_neg, ← one_div]
  push_cast at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Real.rpow_two]; push_cast; ring

theorem integrableOn_cpow_mul_cexp_neg_sq {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * cexp (-(q * (t : ℂ) ^ 2))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := w.re - 1) (by linarith)
    (by norm_num) hq
  refine Integrable.mono' h ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact ((hasDerivAt_cpow_ofReal (w - 1) ht).continuousAt.mul
      (by fun_prop)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_ofReal_pos ht, norm_exp, ← ofReal_pow, neg_re, re_mul_ofReal]
    simp

/-- The general Gaussian integral of `J_ν(bt)`, termwise. -/
theorem hasSum_integral_gauss {ν s q : ℂ} (h : 0 < (s + ν).re) (hq : 0 < q.re) (b : ℂ) :
    HasSum (fun k : ℕ => (1 / 2 * b) ^ ν * (besselC ν k * (1 / 4 * b ^ 2) ^ k *
        (1 / 2 * Gamma ((s + ν) / 2 + k) * q ^ (-((s + ν) / 2 + k)))))
      (∫ t in Ioi (0 : ℝ), besselJ ν (b * t) * cexp (-(q * (t : ℂ) ^ 2)) * (t : ℂ) ^ (s - 1)) := by
  set F : ℕ → ℝ → ℂ := fun k t => (1 / 2 * b) ^ ν * (besselC ν k * (1 / 4 * b ^ 2) ^ k) *
    ((t : ℂ) ^ ((s + ν + 2 * k) - 1) * cexp (-(q * (t : ℂ) ^ 2))) with hF
  have hre : ∀ k : ℕ, 0 < (s + ν + 2 * k).re := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (s + ν + 2 * k).re = (s + ν).re + 2 * k := by simp
    rw [e]; linarith
  have hint : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (integrableOn_cpow_mul_cexp_neg_sq (hre k) hq).const_mul _
  have hval : ∀ k, ∫ t in Ioi (0 : ℝ), F k t = (1 / 2 * b) ^ ν * (besselC ν k * (1 / 4 * b ^ 2) ^ k *
        (1 / 2 * Gamma ((s + ν) / 2 + k) * q ^ (-((s + ν) / 2 + k)))) := fun k => by
    simp only [hF]
    rw [integral_const_mul, integral_cpow_mul_cexp_neg_sq (hre k) hq,
      show (s + ν + 2 * k) / 2 = (s + ν) / 2 + k by ring]
    ring
  set σ : ℝ := (s + ν).re / 2 with hσd
  have hσ : 0 < σ := by positivity
  have hnorm : ∀ k, ∫ t in Ioi (0 : ℝ), ‖F k t‖ = ‖(1 / 2 * b) ^ ν‖ * (1 / 2) * q.re ^ (-σ) *
      (‖besselC ν k‖ * Real.Gamma (σ + k) * (‖(1 / 4 * b ^ 2)‖ / q.re) ^ k) := fun k => by
    have e1 : ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ = ‖(1 / 2 * b) ^ ν‖ * (‖besselC ν k‖ * ‖1 / 4 * b ^ 2‖ ^ k) *
        (t ^ ((s + ν).re + 2 * k - 1) * Real.exp (-q.re * t ^ (2 : ℝ))) := fun t ht => by
      simp only [hF]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_cpow_ofReal_pos ht, norm_exp,
        ← ofReal_pow, neg_re, re_mul_ofReal, Real.rpow_two]
      congr 3
      · simp
      · ring
    rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
      _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by have := hre k; simp at this ⊢; linarith) hq,
      show ((s + ν).re + 2 * k - 1 + 1) / 2 = σ + k by rw [hσd]; ring,
      show -((s + ν).re + 2 * k - 1 + 1) / 2 = -σ - k by rw [hσd]; ring,
      Real.rpow_sub hq, Real.rpow_natCast, div_pow]
    field_simp
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    simp only [hnorm]
    exact (summable_norm_besselC_mul_Gamma ν hσ (by positivity)).mul_left _
  have hH := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [hval] at hH
  convert hH using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
  have e : ∀ k : ℕ, F k t = (1 / 2 * b) ^ ν * (t : ℂ) ^ (s + ν - 1) * cexp (-(q * (t : ℂ) ^ 2)) *
      (besselC ν k * (1 / 4 * (b * t) ^ 2) ^ k) := fun k => by
    simp only [hF]
    rw [show s + ν + 2 * (k : ℂ) - 1 = (s + ν - 1) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ ht0, cpow_natCast, pow_mul, show 1 / 4 * (b * (t : ℂ)) ^ 2 =
        1 / 4 * b ^ 2 * (t : ℂ) ^ 2 by ring, mul_pow (1 / 4 * b ^ 2)]
    ring
  simp only [e]
  rw [tsum_mul_left, besselJ_eq_mul_besselE, besselE,
    show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring, ofReal_pos_mul_cpow ht,
    show s + ν - 1 = (s - 1) + ν by ring, cpow_add _ _ ht0]
  ring

/-! ### DLMF 10.22.51 -/

/-- **DLMF 10.22.51**: `∫₀^∞ J_ν(bt)e^{−p²t²}t^{ν+1}dt = b^ν/(2p²)^{ν+1}·e^{−b²/(4p²)}`
(`ℜν > −1`, `ℜp² > 0`). -/
theorem dlmf_10_22_51 {ν p : ℂ} (hν : -1 < ν.re) (hp : 0 < (p ^ 2).re) (b : ℂ) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (ν + 1) =
      b ^ ν / (2 * p ^ 2) ^ (ν + 1) * cexp (-(b ^ 2 / (4 * p ^ 2))) := by
  have h := hasSum_integral_gauss (ν := ν) (s := ν + 2) (by simp; linarith) hp b
  rw [show ν + 2 - 1 = ν + 1 by ring] at h
  set q := p ^ 2
  have hq : q ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hexp : HasSum (fun k : ℕ => (-(b ^ 2 / (4 * q))) ^ k / (k ! : ℂ))
      (cexp (-(b ^ 2 / (4 * q)))) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h2 := hexp.mul_left (b ^ ν / (2 * q) ^ (ν + 1))
  refine h.unique (h2.congr_fun fun k => ?_)
  have hG : Gamma (ν + k + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp; linarith)
  have e2 : (2 * q) ^ (ν + 1) = 2 * (2 : ℂ) ^ ν * q ^ (ν + 1) := by
    rw [show (2 : ℂ) * q = ((2 : ℝ) : ℂ) * q by push_cast; rfl, ofReal_pos_mul_cpow two_pos]
    push_cast; rw [cpow_add _ _ two_ne_zero, cpow_one]; ring
  have e3 : (1 / 2 * b) ^ ν = b ^ ν / (2 : ℂ) ^ ν := by
    rw [show (1 / 2 : ℂ) * b = ((1 / 2 : ℝ) : ℂ) * b by push_cast; rfl,
      ofReal_pos_mul_cpow (by norm_num)]
    push_cast
    rw [one_div, inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)]
    ring
  have h20 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  have hq1 : q ^ (ν + 1) ≠ 0 := by simp [cpow_eq_zero_iff, hq]
  rw [show (ν + 2 + ν) / 2 + (k : ℂ) = ν + k + 1 by ring, e2, e3, besselC,
    show -(ν + (k : ℂ) + 1) = -(ν + 1) - (k : ℂ) by ring, cpow_sub _ _ hq, cpow_neg, cpow_natCast,
    neg_pow (b ^ 2 / (4 * q)), div_pow, mul_pow, mul_pow]
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h4 : (1 / 4 : ℂ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (b ^ ν * (b ^ 2) ^ k) * h4

/-! ### Kummer's function `𝐌` and DLMF 10.22.54 -/

/-- **DLMF 13.2.3**: Olver's function `𝐌(a, b, z) = ∑ (a)_s z^s/(Γ(b + s) s!)`. -/
noncomputable def kummerMReg (a b z : ℂ) : ℂ :=
  ∑' s : ℕ, riseProd a s / Gamma (b + s) * z ^ s / s !

theorem inv_Gamma_eq_riseProd (s : ℂ) (m : ℕ) : (Gamma s)⁻¹ = riseProd s m * (Gamma (s + m))⁻¹ := by
  induction m with
  | zero => simp [riseProd]
  | succ m ih =>
    have := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + m)
    rw [ih, this, riseProd_succ, Nat.cast_succ, add_assoc s]; ring

theorem summable_norm_kummerMReg (a c z : ℂ) :
    Summable fun s : ℕ => ‖riseProd a s / Gamma (c + s) * z ^ s / (s ! : ℂ)‖ := by
  obtain ⟨N, B, hB0, hB⟩ := norm_inv_Gamma_shift (c - 1)
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_pow_div_factorial_sub (max 1 ‖a‖ * ‖z‖) N).mul_left B) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have h1 := hB k hk
  rw [show c - 1 + (k : ℂ) + 1 = c + k by ring] at h1
  have h2 := norm_riseProd_le a k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [norm_norm, norm_div, norm_mul, div_eq_mul_inv (riseProd a k), norm_mul, norm_pow,
    Complex.norm_natCast, div_le_iff₀ hf, mul_pow]
  calc _ ≤ (max 1 ‖a‖) ^ k * k ! * (B / (k - N)!) * ‖z‖ ^ k := by gcongr
    _ = _ := by ring

theorem summable_norm_exp_series (z : ℂ) : Summable fun n : ℕ => ‖z ^ n / (n ! : ℂ)‖ := by
  refine (Real.summable_pow_div_factorial ‖z‖).congr fun n => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

theorem exp_eq_tsum_div (z : ℂ) : cexp z = ∑' n : ℕ, z ^ n / (n ! : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq.symm

/-- **Kummer's transformation** (DLMF 13.2.39): `e^{−z}𝐌(c − a, c, z) = 𝐌(a, c, −z)`. -/
theorem exp_neg_mul_kummerMReg (a c z : ℂ) :
    cexp (-z) * kummerMReg (c - a) c z = kummerMReg a c (-z) := by
  rw [mul_comm, kummerMReg, exp_eq_tsum_div, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_kummerMReg (c - a) c z) (summable_norm_exp_series (-z)), kummerMReg]
  refine tsum_congr fun n => ?_
  have hcv := chu_vandermonde (c - a) c n
  rw [show c - (c - a) = a by ring] at hcv
  rw [← hcv, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hG := inv_Gamma_eq_riseProd (c + k) (n - k)
  rw [show c + (k : ℂ) + ((n - k : ℕ) : ℂ) = c + n by rw [Nat.cast_sub hkn]; ring] at hG
  have hch : (n.choose k : ℂ) = n ! / (k ! * (n - k)!) := by
    rw [Nat.cast_choose ℂ hkn]
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (-1 : ℂ) ^ k * (-z) ^ n = z ^ k * (-z) ^ (n - k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]; ring
  rw [div_eq_mul_inv (riseProd (c - a) k), hG, hch]
  calc _ = riseProd (c - a) k * riseProd (c + k) (n - k) * (Gamma (c + n))⁻¹ *
        (z ^ k * (-z) ^ (n - k)) / (k ! * (n - k)!) := by ring
    _ = _ := by rw [← hs]; field_simp

/-- `J_ν(bt)` series parameters: for `ℜp > 0`, `ℜ(b/p) > 0`, `(½b)^ν = (½b/p)^νp^ν`. -/
theorem half_cpow_split {b p : ℂ} (hp : 0 < p.re) (hbp : 0 < (b / p).re) (ν : ℂ) :
    (1 / 2 * b) ^ ν = (1 / 2 * b / p) ^ ν * p ^ ν := by
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have h1 : 0 < (1 / 2 * b / p).re := by
    rw [show 1 / 2 * b / p = ((1 / 2 : ℝ) : ℂ) * (b / p) by push_cast; ring, re_ofReal_mul]
    positivity
  have a1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
  have a2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hp)
  rw [abs_lt] at a1 a2
  rw [← mul_cpow ⟨by linarith, by linarith⟩]
  congr 1; field_simp

theorem sq_cpow {p : ℂ} (hp : 0 < p.re) (c : ℂ) : (p ^ 2) ^ c = p ^ (2 * c) := by
  have a2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hp)
  rw [abs_lt] at a2
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_nat_mul' (by push_cast; linarith)
    (by push_cast; linarith)]

/-- **DLMF 10.22.54**: for `ℜ(μ + ν) > 0`, `ℜp² > 0`,
`∫₀^∞ J_ν(bt)e^{−p²t²}t^{μ−1}dt
  = (½b/p)^νΓ(½ν + ½μ)/(2p^μ)·e^{−b²/(4p²)}𝐌(½ν − ½μ + 1, ν + 1, b²/(4p²))`.
The powers of `p` need the branch `ℜp > 0` (the left side is even in `p`), and `ℜ(b/p) > 0`
(true for `b > 0`) makes `(½b)^ν = (½b/p)^νp^ν`. -/
theorem dlmf_10_22_54 {μ ν b p : ℂ} (h : 0 < (μ + ν).re) (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (μ - 1) =
      (1 / 2 * b / p) ^ ν * Gamma (1 / 2 * ν + 1 / 2 * μ) / (2 * p ^ μ) *
        cexp (-(b ^ 2 / (4 * p ^ 2))) *
          kummerMReg (1 / 2 * ν - 1 / 2 * μ + 1) (ν + 1) (b ^ 2 / (4 * p ^ 2)) := by
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hs := hasSum_integral_gauss h hp2 b
  have hσ : 0 < ((μ + ν) / 2).re := by
    rw [show (μ + ν) / 2 = ((1 / 2 : ℝ) : ℂ) * (μ + ν) by push_cast; ring, re_ofReal_mul]
    positivity
  have hK := exp_neg_mul_kummerMReg ((μ + ν) / 2) (ν + 1) (b ^ 2 / (4 * p ^ 2))
  rw [show ν + 1 - (μ + ν) / 2 = 1 / 2 * ν - 1 / 2 * μ + 1 by ring] at hK
  rw [mul_assoc _ (cexp _), hK, kummerMReg, ← hs.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hpc : ∀ c : ℂ, p ^ c ≠ 0 := fun c => by simp [cpow_eq_zero_iff, hp0]
  rw [Gamma_add_nat_eq_riseProd hσ, half_cpow_split hp hbp, sq_cpow hp,
    show 2 * -((μ + ν) / 2 + (k : ℂ)) = -(μ + ν) - ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_sub _ _ hp0, cpow_neg, cpow_natCast, cpow_add _ _ hp0, besselC,
    show 1 / 2 * ν + 1 / 2 * μ = (μ + ν) / 2 by ring, show ν + 1 + (k : ℂ) = ν + k + 1 by ring,
    neg_pow (b ^ 2 / (4 * p ^ 2)), div_pow, mul_pow, mul_pow, pow_mul]
  have h4 : (1 / 4 : ℂ) ^ k = ((4 : ℂ) ^ k)⁻¹ := by rw [one_div, inv_pow]
  have h40 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h41 : (p ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h1 := hpc μ
  have h2 := hpc ν
  rw [h4]
  field_simp

/-! ### `e^{−x}I_κ(x)` and DLMF 10.22.52 -/

/-- The coefficients of `(½x)^{−κ}I_κ(x)` as a power series in `x`. -/
noncomputable def besselIEven (κ : ℂ) (i : ℕ) : ℂ :=
  if Even i then (1 / 4) ^ (i / 2) / ((i / 2)! * Gamma (κ + (i / 2 : ℕ) + 1)) else 0

theorem besselIEven_two_mul (κ : ℂ) (k : ℕ) :
    besselIEven κ (2 * k) = (1 / 4) ^ k / (k ! * Gamma (κ + k + 1)) := by
  simp [besselIEven]

theorem besselIEven_odd (κ : ℂ) (k : ℕ) : besselIEven κ (2 * k + 1) = 0 := by
  simp [besselIEven]

theorem besselIEven_rec (κ : ℂ) (i : ℕ) :
    ((i : ℂ) + 2) * (2 * κ + i + 2) * besselIEven κ (i + 2) = besselIEven κ i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, besselIEven_two_mul, besselIEven_two_mul,
      Nat.factorial_succ]
    have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (κ + k + 1)
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have e : ∀ x y z : ℂ, x / (y * z) = x * (y⁻¹ * z⁻¹) := fun x y z => by
      rw [div_eq_mul_inv, mul_inv]
    rw [e, e, hG]
    push_cast
    rw [show κ + ((k : ℂ) + 1) + 1 = κ + k + 1 + 1 by ring]
    field_simp
    ring
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, besselIEven_odd, besselIEven_odd, mul_zero]

/-- `∑_{i ≤ n} e_i/(n − i)!`, up to sign the coefficients of `e^{−x}(½x)^{−κ}I_κ(x)`. -/
noncomputable def besselIExpC (κ : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), besselIEven κ i / (n - i)!

theorem besselIExpC_rec (κ : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (n + 1 + 2 * κ) * besselIExpC κ (n + 1) =
      (2 * n + 2 * κ + 1) * besselIExpC κ n := by
  set N := n + 1 with hN
  set H : ℕ → ℂ := fun i => if i ≤ N then -(i * (2 * κ + i)) * (besselIEven κ i / (N - i)!) else 0
    with hH
  have hS : besselIExpC κ n =
      ∑ i ∈ Finset.range (N + 1), ((N : ℂ) - i) * (besselIEven κ i / (N - i)!) := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, add_zero, besselIExpC, ← hN]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [show N - i = m + 1 by omega, Nat.add_sub_cancel_left, Nat.factorial_succ, hN]
    have hk : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hk1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    field_simp
    ring
  have hterm : ∀ i ∈ Finset.range (N + 1), (N : ℂ) * (N + 2 * κ) * (besselIEven κ i / (N - i)!) -
      (2 * N + 2 * κ - 1) * (((N : ℂ) - i) * (besselIEven κ i / (N - i)!)) =
        (H (i + 1 + 1) + H (i + 1)) - (H (i + 1) + H i) := by
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : H i = -(i * (2 * κ + i)) * (besselIEven κ i / (N - i)!) := by simp [hH, hi']
    have h2 : H (i + 1 + 1) = -(((N : ℂ) - i) * (N - i - 1)) * (besselIEven κ i / (N - i)!) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi'
      have hmc : (N : ℂ) = i + m := by rw [hm]; push_cast; rfl
      rcases m with _ | _ | m
      · simp only [hH]; rw [ite_eq_right (by omega), hmc]; push_cast; ring
      · simp only [hH]; rw [ite_eq_right (by omega), hmc]; push_cast; ring
      · simp only [hH]
        rw [ite_eq_left (by omega), show N - (i + 1 + 1) = m by omega, show N - i = m + 1 + 1 by omega,
          ← besselIEven_rec κ i, hmc, Nat.factorial_succ, Nat.factorial_succ]
        have hk : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        have hk1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hk2 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        push_cast
        field_simp
        ring
    rw [h1, h2]; ring
  have hsum := Finset.sum_congr rfl hterm
  rw [Finset.sum_range_sub (fun i => H (i + 1) + H i), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hS] at hsum
  have hz : (H (N + 1 + 1) + H (N + 1)) - (H (0 + 1) + H 0) = 0 := by
    simp only [hH]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have : besselIEven κ 1 = 0 := besselIEven_odd κ 0
    simp [this]
  rw [hz] at hsum
  have hE : besselIExpC κ N = ∑ i ∈ Finset.range (N + 1), besselIEven κ i / (N - i)! := rfl
  rw [← hE] at hsum
  have hNc : (N : ℂ) = n + 1 := by rw [hN]; push_cast; rfl
  rw [hNc] at hsum
  linear_combination hsum

/-- `∑_{i ≤ n} e_i/(n−i)! = 2ⁿ(κ + ½)_n/(n! Γ(κ + 1)(2κ + 1)_n)` for `ℜκ > −½`. -/
theorem besselIExpC_eq {κ : ℂ} (hκ : -1 < (2 * κ).re) (n : ℕ) :
    besselIExpC κ n = 2 ^ n * riseProd (κ + 1 / 2) n /
      (n ! * Gamma (κ + 1) * riseProd (2 * κ + 1) n) := by
  induction n with
  | zero =>
    have : besselIEven κ 0 = 1 / Gamma (κ + 1) := by simpa using besselIEven_two_mul κ 0
    simp [besselIExpC, this, riseProd]
  | succ n ih =>
    have h := besselIExpC_rec κ n
    have hr : ∀ k : ℕ, riseProd (2 * κ + 1) k ≠ 0 := riseProd_ne_zero (by simp at hκ ⊢; linarith)
    have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : 2 * κ + 1 + (n : ℂ) ≠ 0 := by
      have := hr (n + 1); rw [riseProd_succ] at this; exact right_ne_zero_of_mul this
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hG : Gamma (κ + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp at hκ ⊢; linarith)
    have hrn := hr n
    rw [ih] at h
    have e : besselIExpC κ (n + 1) = (2 * n + 2 * κ + 1) * (2 ^ n * riseProd (κ + 1 / 2) n /
        (n ! * Gamma (κ + 1) * riseProd (2 * κ + 1) n)) / ((n + 1) * (2 * κ + 1 + n)) := by
      rw [eq_div_iff (mul_ne_zero h1 h2), ← h]; ring
    rw [e, riseProd_succ, riseProd_succ, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

/-- `e^{−x}I_κ(x) = (½x)^κ ∑_n (−2x)ⁿ(κ + ½)_n/(n! Γ(κ + 1)(2κ + 1)_n)`, `ℜκ > −½`. -/
theorem hasSum_exp_neg_mul_besselI {κ : ℂ} (hκ : -1 < (2 * κ).re) (x : ℂ) :
    HasSum (fun n : ℕ => (1 / 2 * x) ^ κ * ((-(2 * x)) ^ n * riseProd (κ + 1 / 2) n /
      (n ! * Gamma (κ + 1) * riseProd (2 * κ + 1) n))) (cexp (-x) * besselI κ x) := by
  have hinj : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  have hzero : ∀ i : ℕ, i ∉ Set.range (fun k : ℕ => 2 * k) → besselIEven κ i * x ^ i = 0 := by
    intro i hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact absurd ⟨k, rfl⟩ hi
    · rw [besselIEven_odd, zero_mul]
  have e : ∀ k : ℕ, besselIEven κ (2 * k) * x ^ (2 * k) =
      (1 / 4 * x ^ 2) ^ k / (k ! * Gamma (κ + k + 1)) := fun k => by
    rw [besselIEven_two_mul, pow_mul, mul_pow]; ring
  have hsn : Summable fun i : ℕ => ‖besselIEven κ i * x ^ i‖ := by
    refine (hinj.summable_iff (fun i hi => by rw [hzero i hi, norm_zero])).1 ?_
    have := besselIC_entire κ ‖1 / 4 * x ^ 2‖ (norm_nonneg _)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [e, besselIC_eq, ← norm_pow, ← norm_mul]; congr 1; ring
  have hval : ∑' i : ℕ, besselIEven κ i * x ^ i =
      ∑' k : ℕ, (1 / 4 * x ^ 2) ^ k / (k ! * Gamma (κ + k + 1)) := by
    rw [← hinj.tsum_eq (f := fun i => besselIEven κ i * x ^ i) (fun i hi => by
      by_contra hc; exact hi (hzero i hc))]
    exact tsum_congr e
  have hprod : cexp (-x) * besselI κ x = (1 / 2 * x) ^ κ *
      ∑' n : ℕ, (-x) ^ n * besselIExpC κ n := by
    rw [besselI, ← hval, exp_eq_tsum_div, mul_left_comm, mul_comm (∑' n : ℕ, (-x) ^ n / (n ! : ℂ)),
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsn (summable_norm_exp_series (-x))]
    congr 1
    refine tsum_congr fun n => ?_
    rw [besselIExpC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left]
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [pow_add (-x), Even.neg_pow (even_two_mul k)]; ring
    · rw [besselIEven_odd]; ring
  have hsum : Summable fun n : ℕ => (-x) ^ n * besselIExpC κ n := by
    have := (summable_norm_sum_mul_range_of_summable_norm hsn (summable_norm_exp_series (-x))).of_norm
    refine this.congr fun n => ?_
    rw [besselIExpC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left]
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [pow_add (-x), Even.neg_pow (even_two_mul k)]; ring
    · rw [besselIEven_odd]; ring
  rw [hprod]
  refine (hsum.hasSum.mul_left _).congr_fun fun n => ?_
  rw [besselIExpC_eq hκ, show -(2 * x) = 2 * -x by ring, mul_pow]; ring

/-- **DLMF 10.22.52**: `∫₀^∞ J_ν(bt)e^{−p²t²}dt = (√π/(2p))e^{−b²/(8p²)}I_{ν/2}(b²/(8p²))`
(`ℜν > −1`, `ℜp² > 0`). The factor `1/p` needs the branch `ℜp > 0`; `ℜ(b/p) > 0` holds for
`b > 0`. -/
theorem dlmf_10_22_52 {ν b p : ℂ} (hν : -1 < ν.re) (hp2 : 0 < (p ^ 2).re) (hp : 0 < p.re)
    (hbp : 0 < (b / p).re) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (b * t) * cexp (-(p ^ 2 * (t : ℂ) ^ 2)) =
      (√π : ℝ) / (2 * p) * cexp (-(b ^ 2 / (8 * p ^ 2))) * besselI (ν / 2) (b ^ 2 / (8 * p ^ 2)) := by
  have hp0 : p ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  have hs := hasSum_integral_gauss (ν := ν) (s := 1) (by simp; linarith) hp2 b
  simp only [sub_self, cpow_zero, mul_one] at hs
  have hI := (hasSum_exp_neg_mul_besselI (κ := ν / 2) (by
    rw [show 2 * (ν / 2) = ν by ring]; exact hν) (b ^ 2 / (8 * p ^ 2))).mul_left
      ((√π : ℝ) / (2 * p) : ℂ)
  rw [mul_assoc]
  refine hs.unique (hI.congr_fun fun k => ?_)
  have hpc : ∀ c : ℂ, p ^ c ≠ 0 := fun c => by simp [cpow_eq_zero_iff, hp0]
  have hbp2 : 0 < (1 / 4 * (b / p)).re := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; positivity
  have h2n : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  -- the powers
  have c1 : (1 / 2 * (b ^ 2 / (8 * p ^ 2))) ^ (ν / 2) = (1 / 2 * b / p) ^ ν * ((2 : ℂ) ^ ν)⁻¹ := by
    rw [show 1 / 2 * (b ^ 2 / (8 * p ^ 2)) = (1 / 4 * (b / p)) ^ 2 by field_simp; ring,
      sq_cpow hbp2, show 2 * (ν / 2) = ν by ring,
      show 1 / 4 * (b / p) = ((1 / 2 : ℝ) : ℂ) * (1 / 2 * b / p) by push_cast; ring,
      ofReal_pos_mul_cpow (by norm_num)]
    push_cast
    rw [one_div, inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne)]
    ring
  have hG1 : 0 < ((1 + ν) / 2).re := by
    rw [show (1 + ν) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + ν) by push_cast; ring, re_ofReal_mul]
    simp; linarith
  have hG2 : 0 < (ν + 1).re := by simp; linarith
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 + ν) / 2)
  rw [show (1 + ν) / 2 + 1 / 2 = ν / 2 + 1 by ring, show 2 * ((1 + ν) / 2) = ν + 1 by ring,
    show 1 - (ν + 1) = -ν by ring, cpow_neg] at hdup
  have g1 := Gamma_ne_zero_of_re_pos hG1
  have g2 := Gamma_ne_zero_of_re_pos hG2
  have g3 : Gamma (ν / 2 + 1) ≠ 0 := by
    intro e; rw [e, mul_zero] at hdup
    have hπ : ((√π : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 Real.pi_pos).ne'
    exact mul_ne_zero (mul_ne_zero g2 (inv_ne_zero h2n)) hπ hdup.symm
  have r1 := riseProd_ne_zero hG2 k
  rw [c1, half_cpow_split hp hbp, sq_cpow hp,
    show 2 * -((1 + ν) / 2 + (k : ℂ)) = -(ν + 1) - ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_sub _ _ hp0, cpow_neg, cpow_natCast, cpow_add _ _ hp0, cpow_one, besselC,
    show ν + (k : ℂ) + 1 = ν + 1 + k by ring, Gamma_add_nat_eq_riseProd hG1,
    Gamma_add_nat_eq_riseProd hG2, show ν / 2 + 1 / 2 = (1 + ν) / 2 by ring,
    show 2 * (ν / 2) + 1 = ν + 1 by ring,
    show -(2 * (b ^ 2 / (8 * p ^ 2))) = (-1) * (1 / 4 * b ^ 2) * (p ^ 2)⁻¹ by field_simp; ring,
    mul_pow (-1 * (1 / 4 * b ^ 2)), mul_pow (-1 : ℂ), pow_mul, inv_pow]
  have h41 : (p ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 := hpc ν
  generalize (1 / 4 * b ^ 2) ^ k = X at *
  have hd' : Gamma ((1 + ν) / 2) * Gamma (ν / 2 + 1) * (2 : ℂ) ^ ν = Gamma (ν + 1) * (√π : ℝ) := by
    rw [hdup]; field_simp
  generalize Gamma (ν / 2 + 1) = G3 at hd' g3 ⊢
  generalize Gamma ((1 + ν) / 2) = G1 at hd' g1 ⊢
  generalize Gamma (ν + 1) = G2 at hd' g2 ⊢
  generalize (1 / 2 * b / p) ^ ν = Y
  generalize riseProd ((1 + ν) / 2) k = R
  field_simp
  linear_combination (Y * X * R) * hd'

end Azurite.DLMF
