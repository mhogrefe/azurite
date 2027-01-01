/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section74
public import Azurite.Texts.DLMF.Chapter11.Section6
public import Azurite.Texts.DLMF.Chapter11.Section9Series
public import Azurite.Texts.DLMF.Chapter11.Section11

@[expose] public section

/-!
# DLMF §11.13: Methods of computation

§11.13 has no numbered equations. Proved here are error bounds with computable constants which its methods need and which are not in the earlier sections; the
plan for an implementation is in `docs/azfloat_plan.md` ("Planned: the functions of DLMF Chapter 11").

* **(ii) Power series.** The tail of 11.2.1, 11.2.2 after `N` terms is at most `1/(1 − r)` times the first omitted term, `r` the bound of the following ratios
  (`struveH_series_tail`, `struveL_series_tail`, complex `ν`, `z`); for real `ν > −3/2`, `x > 0` the partial sums bracket `𝐇_ν(x)` (`struveHr_series_tail`).
* **(ii) Asymptotic expansions.** For real arguments and `m ≥ ν − ½` the bound by the first neglected term is `dlmf_11_6_1_remainder`. Without restriction on the
  parameters: `lommelS_le`, `|S_{μ,ν}(z)| ≤ lommelBd μ ν z` for `ℜμ < −½`, `|ph z| < π`, and with `n` steps of the recurrence in `μ` the remainders of 11.9.9
  (`lommelS_remainder_le`), 11.6.1 (`struveK_remainder_le`) and 11.11.4 (`angerAc_remainder_le`). For real `z = x > 0`, `lommelBd` is
  `e^{π|ℑμ| + |ν² − ¼|/(2x)}x^{ℜμ}/(−ℜμ − ½)` (`lommelBd_ofReal`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Power series -/

/-- `c_{k+1}(ν) = −c_k(ν)/((k + 3/2)(ν + k + 3/2))`, in the form of a bound. -/
theorem norm_struveC_succ_mul (ν u : ℂ) {N k : ℕ} (hk : N ≤ k) (hN : 0 < ν.re + N + 3 / 2) :
    ‖struveC ν (k + 1) * u ^ (k + 1)‖ ≤ ‖u‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2)) * ‖struveC ν k * u ^ k‖ := by
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hre : ν.re + N + 3 / 2 ≤ ‖ν + k + 3 / 2‖ := by
    refine le_trans ?_ (re_le_norm _)
    have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    rw [add_re, add_re, natCast_re, this]; linarith
  have hk1 : (N : ℝ) + 3 / 2 ≤ ‖(k : ℂ) + 3 / 2‖ := by
    rw [show (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have h0 : (0 : ℝ) < N + 3 / 2 := by positivity
  have n1 : (k : ℂ) + 3 / 2 ≠ 0 := norm_pos_iff.1 (h0.trans_le hk1)
  have n2 : ν + k + 3 / 2 ≠ 0 := norm_pos_iff.1 (hN.trans_le hre)
  have e : struveC ν (k + 1) * u ^ (k + 1) = -(u / (((k : ℂ) + 3 / 2) * (ν + k + 3 / 2))) * (struveC ν k * u ^ k) := by
    have g1 := Complex.Gamma_add_one _ n1
    have g2 := Complex.Gamma_add_one _ n2
    rw [struveC, struveC, show ((k + 1 : ℕ) : ℂ) + 3 / 2 = k + 3 / 2 + 1 by push_cast; ring, show ν + ((k + 1 : ℕ) : ℂ) + 3 / 2 = ν + k + 3 / 2 + 1 by push_cast; ring, g1, g2,
      mul_inv, mul_inv, pow_succ, pow_succ]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [e, norm_mul, norm_neg, norm_div, norm_mul]
  gcongr

theorem struve_tail_aux (ν u : ℂ) {N : ℕ} (hN : 0 < ν.re + N + 3 / 2) (hr : ‖u‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2)) < 1) :
    ‖pseries (struveC ν) u - ∑ k ∈ Finset.range N, struveC ν k * u ^ k‖ ≤ ‖struveC ν N * u ^ N‖ / (1 - ‖u‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2))) :=
  (norm_tsum_sub_sum_le (a := fun k => struveC ν k * u ^ k) (by positivity) hr fun _ hk => norm_struveC_succ_mul ν u hk hN).2

/-- `𝐇_ν(z)`, tail of the power series 11.2.1 after `N` terms. -/
theorem struveH_series_tail (ν z : ℂ) {N : ℕ} (hN : 0 < ν.re + N + 3 / 2) (hr : ‖1 / 4 * z ^ 2‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2)) < 1) :
    ‖struveH ν z - (1 / 2 * z) ^ (ν + 1) * ∑ k ∈ Finset.range N, struveC ν k * (1 / 4 * z ^ 2) ^ k‖ ≤
      ‖(1 / 2 * z) ^ (ν + 1)‖ * (‖struveC ν N * (1 / 4 * z ^ 2) ^ N‖ / (1 - ‖1 / 4 * z ^ 2‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2)))) := by
  rw [struveH_eq, qser, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (struve_tail_aux ν _ hN hr) (norm_nonneg _)

/-- `𝐋_ν(z)`, tail of the power series 11.2.2 after `N` terms. -/
theorem struveL_series_tail (ν z : ℂ) {N : ℕ} (hN : 0 < ν.re + N + 3 / 2) (hr : ‖1 / 4 * z ^ 2‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2)) < 1) :
    ‖struveL ν z - (1 / 2 * z) ^ (ν + 1) * ∑ k ∈ Finset.range N, struveC ν k * (-(1 / 4 * z ^ 2)) ^ k‖ ≤
      ‖(1 / 2 * z) ^ (ν + 1)‖ * (‖struveC ν N * (1 / 4 * z ^ 2) ^ N‖ / (1 - ‖1 / 4 * z ^ 2‖ / ((N + 3 / 2) * (ν.re + N + 3 / 2)))) := by
  have h := struve_tail_aux ν (-(1 / 4 * z ^ 2)) hN (by rwa [norm_neg])
  have e : ‖struveC ν N * (-(1 / 4 * z ^ 2)) ^ N‖ = ‖struveC ν N * (1 / 4 * z ^ 2) ^ N‖ := by rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
  rw [norm_neg, e] at h
  rw [struveL_eq, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- `𝐇_ν(x)`, real `ν > −3/2`, `x > 0`: from the term where `¼x² ≤ (N + 3/2)(ν + N + 3/2)` on, the partial sums of 11.2.1 bracket the value. -/
theorem struveHr_series_tail {ν : ℝ} (hν : -(3 / 2) < ν) {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : x ^ 2 / 4 ≤ (N + 3 / 2) * (ν + N + 3 / 2)) :
    ∃ θ ∈ Icc (0 : ℝ) 1, struveH ν x = (((1 / 2 * x) ^ (ν + 1) *
      (∑ k ∈ Finset.range N, (-1) ^ k * ((x ^ 2 / 4) ^ k / (Real.Gamma (k + 3 / 2) * Real.Gamma (ν + k + 3 / 2))) +
        θ * ((-1) ^ N * ((x ^ 2 / 4) ^ N / (Real.Gamma (N + 3 / 2) * Real.Gamma (ν + N + 3 / 2))))) : ℝ) : ℂ) := by
  set t : ℕ → ℝ := fun k => (x ^ 2 / 4) ^ k / (Real.Gamma (k + 3 / 2) * Real.Gamma (ν + k + 3 / 2)) with ht
  have hG (k : ℕ) : 0 < Real.Gamma (ν + k + 3 / 2) := Real.Gamma_pos_of_pos (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  have hG' (k : ℕ) : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpos (k : ℕ) : 0 < t k := by have := hG k; have := hG' k; positivity
  have hanti : Antitone fun j => t (j + N) := antitone_nat_of_succ_le fun j => by
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    set k := j + N with hk
    have hkr : (k : ℝ) = j + N := by rw [hk]; push_cast; rfl
    have hp : 0 < ν + k + 3 / 2 := by linarith
    have hp' : (0 : ℝ) < k + 3 / 2 := by positivity
    have e : t (k + 1) = x ^ 2 / 4 / ((k + 3 / 2) * (ν + k + 3 / 2)) * t k := by
      have g1 := (hG k).ne'
      have g2 := (hG' k).ne'
      simp only [ht]
      rw [show ν + ((k + 1 : ℕ) : ℝ) + 3 / 2 = (ν + k + 3 / 2) + 1 by push_cast; ring, show ((k + 1 : ℕ) : ℝ) + 3 / 2 = (k + 3 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one hp.ne', Real.Gamma_add_one hp'.ne', pow_succ]
      generalize Real.Gamma (ν + k + 3 / 2) = A at *
      generalize Real.Gamma ((k : ℝ) + 3 / 2) = B at *
      field_simp
    rw [show j + 1 + N = k + 1 by omega, e]
    refine mul_le_of_le_one_left (hpos k).le ?_
    rw [div_le_one (by positivity)]
    refine hN.trans ?_
    have : 0 < ν + N + 3 / 2 := by linarith
    gcongr <;> linarith
  have hc (k : ℕ) : struveC ν k * (1 / 4 * (x : ℂ) ^ 2) ^ k = (((-1) ^ k * t k : ℝ) : ℂ) := by
    rw [struveC, show (ν : ℂ) + k + 3 / 2 = ((ν + k + 3 / 2 : ℝ) : ℂ) by push_cast; rfl, show (k : ℂ) + 3 / 2 = ((k + 3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal]
    simp only [ht]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  set F := pseries (struveC ν) (1 / 4 * (x : ℂ) ^ 2) with hF
  have hs : HasSum (fun k => ((-1) ^ k * t k : ℝ)) F.re := by
    have h2 := Complex.hasSum_re ((struveC_entire ν).summable (1 / 4 * (x : ℂ) ^ 2)).hasSum
    refine h2.congr_fun fun k => ?_
    rw [hc, ofReal_re]
  have him : F = (F.re : ℂ) := by rw [hF, pseries]; simp only [hc]; rw [← ofReal_tsum, ofReal_re]
  have hsq : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  have htail : HasSum (fun j => (-1) ^ j * t (j + N)) ((-1) ^ N * (F.re - ∑ k ∈ Finset.range N, (-1) ^ k * t k)) := by
    refine (((hasSum_nat_add_iff' N).2 hs).mul_left ((-1) ^ N)).congr_fun fun j => ?_
    rw [pow_add]; linear_combination -((-1) ^ j * t (j + N)) * hsq
  obtain ⟨h1, h2⟩ := alternating_tail_mem (fun j => (hpos _).le) hanti htail
  rw [zero_add] at h2
  refine ⟨(-1) ^ N * (F.re - ∑ k ∈ Finset.range N, (-1) ^ k * t k) / t N, ⟨div_nonneg h1 (hpos N).le, (div_le_one (hpos N)).2 h2⟩, ?_⟩
  have hE : ∑ k ∈ Finset.range N, (-1) ^ k * t k + (-1) ^ N * (F.re - ∑ k ∈ Finset.range N, (-1) ^ k * t k) / t N * ((-1) ^ N * t N) = F.re := by
    have := (hpos N).ne'
    field_simp
    linear_combination (F.re - ∑ k ∈ Finset.range N, (-1) ^ k * t k) * hsq
  rw [hE, struveH_eq, qser, ← hF, him, ofReal_mul, ofReal_cpow (by positivity), ofReal_re]
  push_cast; rfl

/-! ### An explicit bound for `S_{μ,ν}` -/

/-- `e^{π|ℑμ| + |ν² − ¼|/(|z| + ℜz)}·((|z| + ℜz)/(2|z|))^{ℜμ−½}·|z|^{ℜμ}/(−ℜμ − ½)`. -/
noncomputable def lommelBd (μ ν z : ℂ) : ℝ :=
  Real.exp (π * |μ.im| + ‖ν ^ 2 - 1 / 4‖ / (‖z‖ + z.re)) * ((‖z‖ + z.re) / (2 * ‖z‖)) ^ (μ.re - 1 / 2) * (‖z‖ ^ μ.re / (-μ.re - 1 / 2))

theorem lommelBd_ofReal (μ ν : ℂ) {x : ℝ} (hx : 0 < x) :
    lommelBd μ ν x = Real.exp (π * |μ.im| + ‖ν ^ 2 - 1 / 4‖ / (2 * x)) * (x ^ μ.re / (-μ.re - 1 / 2)) := by
  rw [lommelBd, norm_real, Real.norm_of_nonneg hx.le, ofReal_re, ← two_mul, div_self (by positivity), Real.one_rpow, mul_one]

/-- `|S_{μ,ν}(z)| ≤ lommelBd μ ν z`, `ℜμ < −½`, `|ph z| < π`, all `ν`. -/
theorem lommelS_le {μ : ℂ} (hμ : μ.re < -1 / 2) (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : ‖lommelS μ ν z‖ ≤ lommelBd μ ν z := by
  have hπ := Real.pi_pos
  have hz0 := slitPlane_ne_zero hz
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre := norm_add_re_pos hz
  set κ := (‖z‖ + z.re) / (2 * ‖z‖) with hκ
  have hκ0 : 0 < κ := by positivity
  set e := μ.re - 1 / 2 with he
  have he1 : e < -1 := by simp only [he]; linarith
  have hint : IntegrableOn (fun s : ℝ => (s + ‖z‖) ^ e) (Ioi 0) := integrableOn_add_rpow_Ioi_of_lt he1 (by linarith)
  have hval : ∫ s in Ioi (0 : ℝ), (s + ‖z‖) ^ e = ‖z‖ ^ (e + 1) / (-e - 1) := by
    rw [integral_Ioi_comp_add_right (fun t : ℝ => t ^ e) 0 ‖z‖, zero_add, integral_Ioi_rpow_of_lt he1 h0, neg_div, ← div_neg]; congr 1; ring
  have hb : ∀ s ∈ Ioi (0 : ℝ), ‖(z + s) ^ μ * cylinderC (-besselY ν z) (besselJ ν z) ν (z + s)‖ ≤ lommelQ μ ν z * κ ^ e * (s + ‖z‖) ^ e := fun s hs => by
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    refine (lommel_integrand_bound μ ν hz hs0).trans ?_
    rw [mul_assoc, ← Real.mul_rpow hκ0.le (by positivity), add_comm s]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (norm_add_ofReal_ge_mul hz hs0) (by linarith)) (lommelQ_nonneg _ _ _)
  have h2 : ‖cylTail μ (-besselY ν z) (besselJ ν z) ν z‖ ≤ lommelQ μ ν z * κ ^ e * (‖z‖ ^ (e + 1) / (-e - 1)) := by
    rw [← hval, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
  have h5 : ‖(π / 2 : ℂ)‖ = π / 2 := by rw [norm_div, norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_two]
  have h6 : π / 2 * ‖z ^ (1 / 2 : ℂ) * (2 / (π * z))‖ * ‖z‖ ^ (e + 1) = ‖z‖ ^ μ.re := by
    have e1 : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by rw [norm_cpow_of_ne_zero hz0]; simp
    have e2 : ‖z‖ ^ μ.re = ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖⁻¹ * ‖z‖ ^ (e + 1) := by rw [← Real.rpow_neg_one, ← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; simp only [he]; ring
    rw [norm_mul, e1, e2, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_two]; field_simp
  rw [lommelS_eq_lommelIn 0 (by push_cast; linarith) ν hz, lommelIn, lommelI, norm_mul, h5]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  have e3 : -e - 1 = -μ.re - 1 / 2 := by simp only [he]; ring
  rw [lommelBd, ← h6, lommelQ, Real.exp_add, e3]; ring

/-- **11.9.9 with an explicit remainder**: all `μ, ν`, `|ph z| < π`, `2n > ℜμ + ½`. -/
theorem lommelS_remainder_le (μ ν : ℂ) {n : ℕ} (hn : μ.re + 1 / 2 < 2 * n) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖lommelS μ ν z - z ^ (μ - 1) * ∑ k ∈ Finset.range n, (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ))‖ ≤ ‖lommelA (-μ) ν n‖ * lommelBd (μ - 2 * n) ν z := by
  have h1 : (μ - 2 * n).re = μ.re - 2 * n := by simp
  have e : lommelS μ ν z - z ^ (μ - 1) * ∑ k ∈ Finset.range n, (-1) ^ k * lommelA (-μ) ν k * z ^ (-(2 * k : ℤ)) = (-1) ^ n * lommelA (-μ) ν n * lommelS (μ - 2 * n) ν z := by
    rw [lommelS_eq_sum μ ν hz n, Finset.mul_sum]; ring
  rw [e, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left (lommelS_le (by rw [h1]; linarith) ν hz) (norm_nonneg _)

/-! ### `𝐊_ν` and `𝐀_ν` -/

/-- The terms of 11.6.1 are those of 11.9.9 for `μ = ν`, up to the factor `2^{1−ν}/(√πΓ(ν + ½))`. -/
theorem struveKTerm_eq_lommel {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ} (hz : z ≠ 0) (k : ℕ) : struveKTerm ν k z =
    2 ^ (1 - ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * (z ^ (ν - 1) * ((-1) ^ k * lommelA (-ν) ν k * z ^ (-(2 * k : ℤ)))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hs2 : ((√π : ℝ) : ℂ) * √π = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hz2 : 1 / 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  induction k with
  | zero =>
    have hh : Gamma (1 / 2 : ℂ) = √π := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    have h2 := two_cpow_mul_half_cpow (ν - 1) z
    have h3 : (2 : ℂ) ^ (1 - ν) * 2 ^ (ν - 1) = 1 := by rw [← cpow_add _ _ two_ne_zero, show 1 - ν + (ν - 1) = 0 by ring, cpow_zero]
    have hG := Complex.Gamma_ne_zero hν
    rw [struveKTerm, Nat.cast_zero, zero_add, hh, mul_zero, sub_zero, sub_zero, lommelA_zero, ← h2]
    simp only [pow_zero, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one]
    generalize Gamma (ν + 1 / 2) = G at *
    generalize (1 / 2 * z) ^ (ν - 1) = Z
    generalize (2 : ℂ) ^ (1 - ν) = A at *
    generalize (2 : ℂ) ^ (ν - 1) = B at *
    field_simp
    linear_combination Z * hs2 - Z * π * h3
  | succ k ih =>
    have hk : ((k : ℂ) + 1 / 2) ≠ 0 := by
      rw [show (k : ℂ) + 1 / 2 = ((k + 1 / 2 : ℝ) : ℂ) by push_cast; ring]; exact ofReal_ne_zero.2 (by positivity)
    have g1 := Complex.Gamma_add_one _ hk
    have g2 := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + 1 / 2 - ((k + 1 : ℕ) : ℂ))
    have hstep : struveKTerm ν (k + 1) z = struveKTerm ν k z * (((k : ℂ) + 1 / 2) * (ν - 1 / 2 - k) * (4 * (z ^ 2)⁻¹)) := by
      rw [struveKTerm, struveKTerm, show ((k + 1 : ℕ) : ℂ) + 1 / 2 = k + 1 / 2 + 1 by push_cast; ring, g1,
        div_eq_mul_inv _ (Gamma (ν + 1 / 2 - ((k + 1 : ℕ) : ℂ))), g2,
        show ν + 1 / 2 - ((k + 1 : ℕ) : ℂ) + 1 = ν + 1 / 2 - k by push_cast; ring,
        show ν - 2 * ((k + 1 : ℕ) : ℂ) - 1 = (ν - 2 * k - 1) - ((2 : ℕ) : ℂ) by push_cast; ring, cpow_sub _ _ hz2, cpow_natCast]
      push_cast
      field_simp; ring
    have hzp : z ^ (-(2 * ((k + 1 : ℕ) : ℤ))) = z ^ (-(2 * (k : ℤ))) * (z ^ 2)⁻¹ := by
      rw [show -(2 * ((k + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ)) + -2 by push_cast; ring, zpow_add₀ hz, zpow_neg z 2]; norm_cast
    rw [hstep, ih, hzp, lommelA_succ, pow_succ]; ring

/-- **11.6.1 with an explicit remainder**, without the restriction `m ≥ ν − ½` of `dlmf_11_6_1_remainder`: complex `ν`, `ν + ½ ≠ 0, −1, …`, `|ph z| < π`, `2m > ℜν + ½`. -/
theorem struveK_remainder_le {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {m : ℕ} (hm : ν.re + 1 / 2 < 2 * m) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖struveK ν z - ∑ k ∈ Finset.range m, struveKTerm ν k z‖ ≤
      ‖2 ^ (1 - ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))‖ * (‖lommelA (-ν) ν m‖ * lommelBd (ν - 2 * m) ν z) := by
  have hz0 := slitPlane_ne_zero hz
  have e : struveK ν z - ∑ k ∈ Finset.range m, struveKTerm ν k z = 2 ^ (1 - ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      (lommelS ν ν z - z ^ (ν - 1) * ∑ k ∈ Finset.range m, (-1) ^ k * lommelA (-ν) ν k * z ^ (-(2 * k : ℤ))) := by
    rw [struveK_eq_lommelS hν, mul_sub, Finset.mul_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => struveKTerm_eq_lommel hν hz0 k)
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left (lommelS_remainder_le ν ν hm hz) (norm_nonneg _)

/-- **11.11.4 with an explicit remainder**: complex `ν`, `|ph z| < π`, `m ≥ 1`. With 11.10.15 and 11.10.16 it gives 11.11.2 and 11.11.3. -/
theorem angerAc_remainder_le (ν : ℂ) {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ slitPlane) : ‖angerAc ν z - angerLargeZ m ν z‖ ≤
    1 / π * (‖angerF m ν‖ * lommelBd (-(2 * m)) ν z + ‖ν‖ * (‖angerG m ν‖ * lommelBd (-(2 * m + 1)) ν z)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hπ : (0 : ℝ) < 1 / π := by positivity
  have hzp : ∀ k : ℕ, z ^ (-(2 * k : ℤ)) = (z ^ (2 * k))⁻¹ := fun k => by rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have e1 : z ^ ((0 : ℂ) - 1) = z⁻¹ := by rw [zero_sub, cpow_neg_one]
  have e2 : z ^ ((-1 : ℂ) - 1) = (z ^ 2)⁻¹ := by rw [show (-1 : ℂ) - 1 = -((2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
  have hs : ‖(-1 : ℂ) ^ m‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
  have c1 := lommelS_remainder_le 0 ν (n := m) (by rw [zero_re]; linarith) hz
  have c2 := lommelS_remainder_le (-1) ν (n := m) (by rw [neg_re, one_re]; linarith) hz
  rw [e1, neg_zero, zero_sub] at c1
  rw [e2, neg_neg, show (-1 : ℂ) - 2 * m = -(2 * m + 1) by ring] at c2
  simp_rw [hzp, ← angerF_eq] at c1
  simp_rw [hzp, ← angerG_eq] at c2
  have f1 : ‖angerF m ν‖ = ‖lommelA 0 ν m‖ := by rw [angerF_eq, norm_mul, hs, one_mul]
  have f2 : ‖angerG m ν‖ = ‖lommelA 1 ν m‖ := by rw [angerG_eq, norm_mul, hs, one_mul]
  have key : angerAc ν z - angerLargeZ m ν z = ((1 / π : ℝ) : ℂ) * ((lommelS 0 ν z - z⁻¹ * ∑ k ∈ Finset.range m, angerF k ν * (z ^ (2 * k))⁻¹) -
      ν * (lommelS (-1) ν z - (z ^ 2)⁻¹ * ∑ k ∈ Finset.range m, angerG k ν * (z ^ (2 * k))⁻¹)) := by
    rw [angerAc, angerLargeZ]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [key, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, f1, f2]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hπ.le
  rw [norm_mul]
  exact add_le_add c1 (mul_le_mul_of_nonneg_left c2 (norm_nonneg _))

end Azurite.DLMF
